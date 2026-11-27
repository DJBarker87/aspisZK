import I3MorePolynomialOperations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def ScaledSuffix (original : Slice aspis_core.field.QM31) (p : Nat → Polynomial QM31Exact)
    (factor : Polynomial QM31Exact) (x : QM31Exact) (n : Nat) (s : Slice aspis_core.field.QM31) : Prop :=
  s.val.length=original.val.length ∧ ∀ j, n ≤ j → j < original.val.length →
    CanonQM31 s.val[j]! ∧ absQM31 s.val[j]! =(factor*p j).eval x

theorem scaled_suffix_step original p factor x s i value
    (hi : i < original.val.length) (hs : ScaledSuffix original p factor x (i+1) s)
    (cv : CanonQM31 value) (ev : absQM31 value=(factor*p i).eval x) :
    ScaledSuffix original p factor x i (s.setAtNat i value) := by
  obtain ⟨len,suffix⟩ := hs
  refine ⟨by simpa [Slice.setAtNat] using len,?_⟩
  intro j hj hb
  by_cases he : j=i
  · subst j
    have ib : i < s.val.length := by omega
    simpa [Slice.setAtNat,List.getElem!_eq_getElem?_getD,ib] using And.intro cv ev
  · have old := suffix j (by omega) hb
    simpa [Slice.setAtNat,List.getElem!_eq_getElem?_getD,List.getElem?_set_ne (by omega : i ≠ j)] using old

#print axioms scaled_suffix_step
end I3
