import histext.Tree

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

structure PaymentAt where
  e : SpendEntryB3
  valid : Spend e.pub e.wit
  checkpoint : ℕ
  dest : Fin 8

/-- On transfer the change occupies slot one. On withdrawal it occupies
slot zero, including when the change amount is zero. -/
def outputChild (e : SpendEntryB3) : Child :=
  let change := changeCommitmentB3 modelPoseidon24Ops e.pub e.wit
  let recipient := recipientCommitmentB3 modelPoseidon24Ops e.pub e.wit
  match e.pub.kind with
  | .withdrawal => ⟨⟨change,zeroDigest24,false⟩,false,e.wit.changeOwner,
      e.wit.changeValue,e.pub.assetId,e.wit.changeSalt,fun h => h,rfl⟩
  | .privateTransfer => ⟨⟨recipient,change,true⟩,true,e.wit.changeOwner,
      e.wit.changeValue,e.pub.assetId,e.wit.changeSalt,fun _ => rfl,rfl⟩

abbrev Action := DepositNote ⊕ PaymentAt
def dest : Action → Fin 8
  | .inl d => ⟨d.lane,d.laneLt⟩
  | .inr p => p.dest
def child : Action → Child
  | .inl d => fromDeposit d
  | .inr p => outputChild p.e

def forest (xs : List Action) : Forest := fun j =>
  (xs.filter fun a => decide (dest a = j)).map child

theorem append (xs : List Action) (a : Action) (j : Fin 8) :
    forest (xs ++ [a]) j =
      if dest a = j then forest xs j ++ [child a] else forest xs j := by
  by_cases e : dest a = j <;> simp [forest,e]

def snapshot (xs : List Action) (i : ℕ) := forest (xs.take i)
def payments (xs : List Action) := xs.filterMap Sum.getRight?

/-- Check the anchor at the named prefix before appending the new pair.
Index zero denotes the empty forest. -/
def ordered (xs : List Action) :=
  ∀ i (hi : i < xs.length), (snapshot xs i (dest xs[i])).length < 2^20 ∧
    match xs[i] with
    | .inl d => depositOK d ∧ d.pairIdx = (snapshot xs i ⟨d.lane,d.laneLt⟩).length
    | .inr p => p.checkpoint ≤ i ∧
        p.e.pub.anchorRoot = root 23 (leaves (snapshot xs p.checkpoint))

def records (xs : List Action) (L : CampaignLedgerB3) :=
  ordered xs ∧ xs.filterMap Sum.getLeft? = L.deposits ∧
    (payments xs).map PaymentAt.e = L.spends

def sourced (xs : List Action) (p : PaymentAt) :=
  let F := snapshot xs p.checkpoint
  authentic p.e F ∧
  ∃ a ∈ xs.take p.checkpoint, dest a = lane (directions p.e) ∧
    leaves F (directions p.e) = some (child a)

def authenticated (xs : List Action) := ∀ p ∈ payments xs, sourced xs p

theorem source (xs : List Action) (p : PaymentAt)
    (found : authentic p.e (snapshot xs p.checkpoint)) : sourced xs p := by
  refine ⟨found,?_⟩
  obtain ⟨c,hc,_⟩ := found
  have mem := List.mem_of_getElem? hc
  obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
  obtain ⟨prior,eq⟩ := List.mem_filter.mp ha
  exact ⟨a,prior,of_decide_eq_true eq,e.symm ▸ hc⟩

def comparisons (xs : List Action) :=
  (payments xs).map fun p => examine p.e p.valid (snapshot xs p.checkpoint)

def nodes (xs : List Action) := (comparisons xs).find? fun a => decide a.node
def pairs (xs : List Action) :=
  ((comparisons xs).filterMap Comparison.pair).find? fun a => decide (PairLeafCR a)
def zeros (xs : List Action) :=
  ((comparisons xs).map Comparison.current).find? fun a => decide (PairLeafZeroPreimage a)

theorem found {A : Type} {xs : List A} (P : A → Prop) {a : A} (ha : a ∈ xs) (h : P a) :
    ∃ b, (xs.find? fun v => decide (P v)) = some b ∧ P b := by
  have yes : (xs.find? fun v => decide (P v)).isSome :=
    List.find?_isSome.mpr ⟨a,ha,decide_eq_true h⟩
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp yes
  have yes := List.find?_some hb
  exact ⟨b,hb,of_decide_eq_true yes⟩

def breaks (xs : List Action) :=
  success nodes Comparison.node xs ∨ success pairs PairLeafCR xs ∨
    success zeros PairLeafZeroPreimage xs

theorem campaign (xs : List Action) (good : ordered xs) (bad : ¬ authenticated xs) :
    breaks xs := by
  unfold authenticated at bad
  push Not at bad
  obtain ⟨p,hp,miss⟩ := bad
  obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp hp
  have act : a = Sum.inr p := by cases a <;> simp_all only [Sum.getRight?,reduceCtorEq,Option.some.injEq]
  subst a
  obtain ⟨i,hi,atIndex⟩ := List.getElem_of_mem ha
  have ok := (good i hi).2
  rw [atIndex] at ok
  have inList : examine p.e p.valid (snapshot xs p.checkpoint) ∈ comparisons xs :=
    List.mem_map_of_mem hp
  rcases check p.e p.valid _ ok.2 with valid | node | zero | ⟨pair,got,hit⟩
  · exact (miss (source xs p valid)).elim
  · exact .inl (found _ inList node)
  · exact .inr (.inr (found _ (List.mem_map_of_mem inList) zero))
  · exact .inr (.inl (found _ (List.mem_filterMap.mpr ⟨_,inList,got⟩) hit))

#print axioms append
#print axioms source
#print axioms campaign
end V2Model.B3.Hist
