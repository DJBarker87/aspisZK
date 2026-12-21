import b3model.Recovery

noncomputable section
namespace V2Model.B3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.Redirect
open V2.Funds.UtxoConservation24 V2.Cost2.Security V2.ZK3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {I V : Type} {h n r k : ℕ} (g : Game d1 I V h n r k)
abbrev Slot (k : ℕ) := SpendEntryB3 ⊕ Fin k

def serialOf (x : Keys h) (v : View I) : Slot k → Key
  | .inl e => e.pub.nullifier
  | .inr i => ((plan g x).submit v i).pay.nullifier

structure Pool where
  deposits : Keys h → View I → List DepositNote
  positions : ∀ x v i (hi : i < (deposits x v).length), depositOK ((deposits x v)[i]'hi)
  distinct : ∀ x v i j (hi : i < (deposits x v).length) (hj : j < (deposits x v).length),
    i ≠ j → let ds := deposits x v
            ((ds[i]'hi).lane,(ds[i]'hi).pairIdx) ≠ ((ds[j]'hj).lane,(ds[j]'hj).pairIdx)
  slots : Keys h → View I → List (Slot k)
  prior : ∀ x v e, .inl e ∈ slots x v → Spend e.pub e.wit
  accepted : ∀ x v i, .inr i ∈ slots x v → g.accept v.1 ((plan g x).submit v i)
  markers : ∀ x v, ((slots x v).map (serialOf g x v)).Nodup

variable (R : Recovery g) (E : SpendsB3 g R) (p : Pool g)
def entry (z : Sample h n r) : Slot k → SpendEntryB3
  | .inl e => e
  | .inr i => E.extractB3 z i

def ledger (z : Sample h n r) : CampaignLedgerB3 :=
  let v := view g R z
  ⟨p.deposits z.1 v,(p.slots z.1 v).map (entry g R E z)⟩

theorem ledgerValid (z : Sample h n r) (ok : R.ok z.1 z.2) :
    LedgerValidB3 d1 (ledger g R E p z) := by
  let v := view g R z
  refine ⟨p.positions z.1 v,p.distinct z.1 v,?_,?_⟩
  · intro j hj
    obtain ⟨s,hs,e⟩ := List.mem_map.mp (List.getElem_mem hj)
    rw [← e]
    cases s with
    | inl a => exact p.prior z.1 v a hs
    | inr i => exact (E.correct z ok i (p.accepted z.1 v i hs)).2
  · have nd : ((ledger g R E p z).spends.map fun e => e.pub.nullifier).Nodup := by
      change (((p.slots z.1 v).map (entry g R E z)).map fun e => e.pub.nullifier).Nodup
      rw [List.map_map]
      have same : (p.slots z.1 v).map ((fun e => e.pub.nullifier) ∘ entry g R E z) =
          (p.slots z.1 v).map (serialOf g z.1 v) := by
        apply List.map_congr_left
        intro s hs
        cases s with
        | inl => rfl
        | inr i => exact (E.correct z ok i (p.accepted z.1 v i hs)).1
      rw [same]; exact p.markers z.1 v
    intro i j hi hj ne eq
    apply ne
    have inj := List.nodup_iff_injective_get.mp nd
    have same := @inj ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ (by simpa using eq)
    exact congrArg Fin.val same

def poolHistory (reg : ∀ z, R.ok z.1 z.2 → ∀ b ∈ targets g z.1 (view g R z),
    backed d1 z.1 (ledger g R E p z) b) : HistoryB3 g R :=
  ⟨ledger g R E p,ledgerValid g R E p,reg⟩

variable (H : HistoryB3 g R)
theorem inclusive (bound : BoundEntries g R E) (x : Keys h) (v : View I) :
    (unsound g R E x v ∨ joint g R H E x v) ↔ joint g R H E x v := by
  refine ⟨Or.rec ?_ id,Or.inr⟩
  intro bad
  right
  rintro ⟨sw,hs,rfl,ok,_⟩
  refine bad ⟨sw,hs,rfl,ok,?_⟩
  intro i a acc
  obtain ⟨hv,eq⟩ := bound (x,sw) ok i acc
  exact ⟨hv,eq,(E.correct (x,sw) ok i acc).2⟩

#print axioms ledgerValid
#print axioms poolHistory
#print axioms inclusive
end V2Model.B3
