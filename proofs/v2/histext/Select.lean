import histext.Batch

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO.Exchange.Strict.Run
open V2.Cost V2.Cost.CostM V2.ZK3.Campaign.Seeded.Online.Wire V2.Redirect

/-- Compare already serialised public bytes. Charge both byte reads, the
comparison and the lookup of the request index even on an early mismatch. -/
def compareCost : OpCost := ⟨0,0,0,2037,2*2037+1,0⟩
def matchesM (a : Offer) (p : PublicPayment) : CostM Bool :=
  ⟨decide (publicBytes a.pay a.env = publicBytes p.data p.envelope),compareCost⟩

theorem width (a : Offer) (p : PublicPayment) :
    (publicBytes a.pay a.env).length = 2037 ∧
    (publicBytes p.data p.envelope).length = 2037 :=
  ⟨(sizes _ _).2,(sizes _ _).2⟩

attribute [local irreducible] publicBytes Pin3.runBatch

theorem equalBytes (a : Offer) (p : PublicPayment) :
    (matchesM a p).val = true ↔ publicBytes a.pay a.env = publicBytes p.data p.envelope :=
  by simp only [matchesM,decide_eq_true_eq]

variable {I V : Type} {h n r k : ℕ} (g : Redirect3.Game d1 I V h n r k)
    (m : Menu g v2Geometry) (P : ReplayLog I V n r k)
    (valid : ∀ tr a, g.accept tr a → validPublic a.pay)
local notation "B" => batch g P valid
local notation "R" => recovery g B

def selectM (family : I → PublicPayment) (l : List I) (a : Offer)
    (saved : I → Witness M) (candidate : Option (Witness M)) : CostM (Option (Witness M)) := do
  let hit ← findM (fun j => matchesM a (family j)) l
  tickRead 2
  return match hit with
    | some j => some (saved j)
    | none => candidate

theorem selectCost (f : I → PublicPayment) (l : List I) (a : Offer)
    (s : I → Witness M) (c : Option (Witness M)) :
    (selectM f l a s c).cost ≤ l.length • compareCost + OpCost.ofRead 2 := by
  rw [selectM,bind_cost,bind_cost,pure_cost,OpCost.add_zero]
  exact OpCost.add_le_add (findM_cost_le _ _ (fun _ => OpCost.le_refl _)) (OpCost.le_refl _)

/-- The public solver produces the candidates for the routing reduction.
Only the ledger construction has access to the saved menu. -/
def allRows (z : Sample h n r) := do
  let b := plan g z.1
  let v := P.observe b z.2
  let candidates ← Pin3.runBatch (P.trace b z.2) (b.submit v)
  tabM fun i => selectM b.family v.2 (b.submit v i) (m.rows z.1) (candidates i)

theorem charged (z : Sample h n r) {Q : ℕ}
    (len : (P.trace (plan g z.1) z.2).length ≤ Q + 1124*n) :
    let v := P.observe (plan g z.1) z.2
    (allRows g m P z).cost.total ≤ work (Q+1124*n) k + k * (v.2.length * 6112 + 2) := by
  intro v
  let b := plan g z.1
  let c := Pin3.runBatch (P.trace b z.2) (b.submit v)
  have step := OpCost.total_le_of_le (sumFin_le_const (n := k) fun i =>
    selectCost b.family v.2 (b.submit v i) (m.rows z.1) (c.val i))
  rw [OpCost.total_smul,OpCost.total_add,OpCost.total_smul] at step
  unfold allRows
  dsimp only
  rw [bind_cost,tabM_cost,OpCost.total_add]
  exact Nat.add_le_add (cost P b z.2 len) step

theorem chosenRows (z : Sample h n r) (ok : ready g P z.1 z.2) (i : Fin k)
    (acc : g.accept (view g R z).1 (offered g R z i)) :
    ∃ w, (allRows g m P z).val i = some w ∧
      Valid (baseB3 (offered g R z i).pay.toStatement v2Geometry) w := by
  let b := plan g z.1
  let v := P.observe b z.2
  let a := b.submit v i
  let test := fun j => (matchesM a (b.family j)).val
  have pub := valid _ _ acc
  simp only [allRows,bind_val,tabM_val,selectM,findM_val,pure_val]
  cases hit : v.2.find? test with
  | some j =>
    have yes := List.find?_some hit
    have eq := normStmt_eq_of_publicBytes_eq (v₁ := a.env) (v₂ := (g.wallet z.1 j).envelope)
      (u₁ := a.pay) pub (g.wallet z.1 j).valid ((equalBytes a (b.family j)).mp yes)
    have tr := congrArg (fun s => baseB3 s v2Geometry) eq
    rw [equivalent,equivalent] at tr
    refine ⟨m.rows z.1 j,?_,?_⟩
    · rfl
    · change Valid (baseB3 a.pay.toStatement v2Geometry) _
      rw [tr]
      exact m.valid z.1 j
  | none =>
    have fr : Live.fresh b.family v a := by
      intro j hj same
      have some : (v.2.find? test).isSome :=
        List.find?_isSome.mpr ⟨j,hj,(equalBytes a (b.family j)).mpr same⟩
      rw [hit] at some
      contradiction
    obtain ⟨w,eq,air⟩ := (B).fresh z.1 z.2 ok i acc fr
    refine ⟨w,?_,(exactAir _ _ _).mp air⟩
    exact eq

#print axioms width
#print axioms selectCost
#print axioms charged
#print axioms chosenRows
end V2Model.B3.Hist
