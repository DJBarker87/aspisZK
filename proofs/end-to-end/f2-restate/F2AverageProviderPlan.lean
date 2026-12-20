import F2AverageProviderCell
import F2MorningTraceFactor

/-! One invocation per compiled payment, shared by all key slots.
Missing selected output triggers the supplied whole-plan fallback. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Provider
open Classical F2Fac F2Night F2Morning WitnessHardnessN1
open ManySpend.Multi (CompiledPayment)
open PTOP.R2L AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14

structure Record (c : CompiledPayment) where
  a : Sealing
  select : I3.CompileReturn32 c.payment c.compiled → Invocation c.payment c.compiled

def chooseRecord (c : CompiledPayment) (a : Sealing) : Record c :=
  ⟨a,fun h => Classical.choice (invocation_exists _ _ h)⟩

def fault (c : CompiledPayment) (r : Record c) :=
  ¬ WalletBuilt c.payment ∨ ∃ h, ¬ receipt r.a (r.select h)

def row (c : CompiledPayment) (r : Record c) (k : Key) (j : Nat) : RowAttempt :=
  if traceInputKey c.compiled = k then
    if h : I3.CompileReturn32 c.payment c.compiled then
      let z := execute r.a k 0 (r.select h)
      (z.1,z.2.map fun x => (x,some j))
    else ([],none)
  else ([],some (typed c,none))

variable (cs : List CompiledPayment) (hn : 0 < cs.length)
    (rs : ∀ j : Fin cs.length, Record cs[j]) (k : Key) (fb : PreparedWalletPlan)

def forestPlan :=
  let attempts := fun j => row cs[j] (rs j) k j.val
  ((assemblePlan hn attempts).map (fun p => PreparedWalletPlan.mk (traceMaskSalts cs) p)).getD fb

theorem row_eq (j : Fin cs.length)
    (hc : I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hg : traceInputKey cs[j].compiled = k → ¬ fault cs[j] (rs j)) :
    (row cs[j] (rs j) k j.val).2 = some ((mask cs hn (traceMaskIndex cs k)).row j) := by
  unfold row
  by_cases he : traceInputKey cs[j].compiled = k
  · have hw : WalletBuilt cs[j].payment := Classical.byContradiction fun h => hg he (.inl h)
    have hr : receipt (rs j).a ((rs j).select hc) :=
      Classical.byContradiction fun h => hg he (.inr ⟨hc,h⟩)
    have hm := (masked _ _ hw hr j.val).2
    rw [he] at hm
    simp only [he,ite_true,dite_eq_left hc,hm,Option.map_some,mask,traceMaskIndex]
    rfl
  · simp only [ite_eq_right he,mask,traceMaskIndex]
    rfl

theorem forest_eq (hc : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hg : ∀ j, traceInputKey cs[j].compiled = k → ¬ fault cs[j] (rs j)) :
    forestPlan cs hn rs k fb = ⟨traceMaskSalts cs,mask cs hn (traceMaskIndex cs k)⟩ := by
  let attempts := fun j => row cs[j] (rs j) k j.val
  have he (j : Fin cs.length) : (attempts j).2 = some ((mask cs hn (traceMaskIndex cs k)).row j) :=
    row_eq cs hn rs k j (hc j) (hg j)
  have hall : ∀ j, (attempts j).2.isSome := fun j => by rw [he]; rfl
  have ha : assemblePlan hn attempts = some (mask cs hn (traceMaskIndex cs k)) := by
    unfold assemblePlan
    rw [dite_eq_left hall]
    exact congrArg (fun f => some (Plan.mk cs.length hn f))
      (funext (fun j => Option.get_of_eq_some (hall j) (he j)))
  unfold forestPlan
  dsimp only
  rw [ha]
  rfl

theorem forest_mismatch (hc : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hm : Routing.mismatch cs hn (forestPlan cs hn rs k fb) k) :
    ∃ j, traceInputKey cs[j].compiled = k ∧ fault cs[j] (rs j) := by
  by_contra! hg
  rw [forest_eq cs hn rs k fb hc hg] at hm
  apply (Routing.mismatch_iff _ _ _ _).mp hm
  exact congrArg answer (render_mask cs hn _ _ _ (traceMask_matches cs k hc)).symm

#print axioms row_eq
#print axioms forest_eq
#print axioms forest_mismatch
end AspisE2E.F2Average.Provider
