import F2AverageRouteLaw
import F2MorningWalletBuilderLaw

/-! Pointwise public-oracle transport only at the requested row.
A failed preparation retains the fallback and is not silently discarded. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical F2Fac F2Night F2Morning WitnessHardnessN1
open ManySpend.Multi (CompiledPayment)
open ManySpend.RrFix (fixedEntry)
open Aeneas.Std

variable (cs : List CompiledPayment) (hn : 0 < cs.length)
    (rows : Fin cs.length → ScheduleRecipe) (H : List U8 → DeliveryDigest)
    (k : Key) (salts : List Key) (fallback : PreparedWalletPlan)

def prepared :=
  (prepareWalletPlan hn rows R0P.poseidonPermutation H (R0P.ownerKey k) salts).2

def render (p : PreparedWalletPlan) (k : Key) :=
  p.plan.render (p.salts.map (R0P.nullifierHash k))

def validAt (n : Nat) :=
  let i := fixedEntry cs.length hn n
  RecipeAgrees H (R0P.ownerKey k) k salts cs[i] (rows i)

theorem prepared_row (n : Nat) (p : PreparedWalletPlan)
    (hs : prepared cs hn rows H k salts = some p)
    (ha : validAt cs hn rows H k salts n) :
    render p k n = routed cs hn n := by
  let i := fixedEntry cs.length hn n
  obtain ⟨he,hm⟩ := recipe_build H (R0P.ownerKey k) k salts (rows i) cs[i] ha
  let attempts := fun j => (rows j).build R0P.poseidonPermutation H (R0P.ownerKey k)
  change (assemblePlan hn attempts).map (fun plan => ⟨salts,plan⟩) = some p at hs
  unfold assemblePlan at hs
  split at hs
  · rename_i hall
    simp only [Option.map_some,Option.some.injEq] at hs
    subst p
    have hrow : ((attempts i).2.get (hall i)) = (F2Fac.erase (typed cs[i]) (rows i).index,(rows i).index) :=
      Option.get_of_eq_some (hall i) he
    change PTOP.R2L.Compile.sourcePublic
      (fill (salts.map (R0P.nullifierHash k)) ((attempts i).2.get (hall i)).1
        ((attempts i).2.get (hall i)).2) = _
    rw [hrow]
    exact congrArg PTOP.R2L.Compile.sourcePublic (fill_erase _ _ _ _ hm)
  · contradiction

def failedAt (q : Query) :=
  let z := prepared cs hn rows H k salts
  (z = none ∨ ¬ validAt cs hn rows H k salts q.2.note) ∧
    (hit (routed cs hn) q = true ∨ hit (render (z.getD fallback) k) q = true)

theorem failed_of_diff (q : Query)
    (hd : answer (routed cs hn) q ≠
      answer (render ((prepared cs hn rows H k salts).getD fallback) k) q) :
    failedAt cs hn rows H k salts fallback q := by
  constructor
  · cases hs : prepared cs hn rows H k salts with
    | none => exact Or.inl rfl
    | some p =>
      refine Or.inr (fun ha => hd ?_)
      rw [hs,Option.getD_some,answer_iff]
      simp only [hit,prepared_row cs hn rows H k salts _ p hs ha]
  · by_contra! h
    exact hd ((answer_iff _ _ _).mpr ((Bool.eq_false_iff.mpr h.1).trans (Bool.eq_false_iff.mpr h.2).symm))

#print axioms prepared_row
#print axioms failed_of_diff
end AspisE2E.F2Average.Routing
