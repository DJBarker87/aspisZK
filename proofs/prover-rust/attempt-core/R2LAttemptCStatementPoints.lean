import R2LAttemptCStatementSuccessor

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def statementPointValue {F : Type*} [CommRing F] (point : Nat → F) (kind i : Nat) : F :=
  if kind=0 then point i else if kind=1 then successorCoordinate point i
  else if i=6 ∨ i=7 then 1-point i else point i

/-- Both source xor12 writes, in their original order, have the indicated
coordinate effect. This is a data equation, with no guard outcome premise. -/
theorem statement_xor_decode (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha) :
    let out := (alpha.set 7#usize (nativeComplement alpha.val[7]!)).set
      6#usize (nativeComplement alpha.val[6]!)
    ValuePointCanonical out ∧ ∀ i, i < 10 → absQM31 out.val[i]! =
      if i=6 ∨ i=7 then 1-absQM31 alpha.val[i]! else absQM31 alpha.val[i]! := by
  have c7 := (native_complement_canonical platform _ (ca 7 (by decide))).2
  have c6 := (native_complement_canonical platform _ (ca 6 (by decide))).2
  refine ⟨value_point_set _ 6#usize _
    (value_point_set alpha 7#usize _ ca (by decide) c7) (by decide) c6,?_⟩
  intro i hi
  by_cases h6 : i=6
  · subst i
    have read := set_at (alpha.set 7#usize (nativeComplement alpha.val[7]!))
      6#usize (nativeComplement alpha.val[6]!) (by simp)
    simp only [show (6#usize).val=6 from rfl] at read
    rw [read]
    simp only [native_complement_decode platform _ (ca 6 hi),true_or,ite_true]
    rfl
  · have ne6 : i≠(6#usize).val := h6
    rw [set_ne _ 6#usize i _ ne6]
    by_cases h7 : i=7
    · subst i
      have read := set_at alpha 7#usize (nativeComplement alpha.val[7]!) (by simp)
      simp only [show (7#usize).val=7 from rfl] at read
      rw [read]
      simp only [native_complement_decode platform _ (ca 7 hi),or_true,ite_true]
      rfl
    · have ne7 : i≠(7#usize).val := h7
      rw [set_ne _ 7#usize i _ ne7]
      simp only [h6,h7,false_or,ite_false]

/-- The source statement-point call returns canonical alpha, the carry
successor, and xor12, with every coordinate identified over the field. -/
theorem statement_points_decoded (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha) :
    ∃ points, aspis_core.state_only_prefix.r0.statement_points alpha=ok points ∧
      (∀ k, k < 3 → ValuePointCanonical points.val[k]!) ∧
      ∀ (k : Fin 3) (i : Fin 10), absQM31 points.val[k.val]!.val[i.val]! =
        statementPointValue (fun j => absQM31 alpha.val[j]!) k.val i.val := by
  obtain ⟨successor,hsucc,csucc,dsucc⟩ := statement_successor_decoded platform alpha ca
  let absorption := alpha.set 7#usize (nativeComplement alpha.val[7]!)
  let final := absorption.set 6#usize (nativeComplement alpha.val[6]!)
  have read6 : absorption.val[6]! = alpha.val[6]! :=
    set_ne alpha 7#usize 6 _ (by decide)
  have h7 := index_bang alpha 7#usize (by simp)
  have h6 := index_bang absorption 6#usize (by simp)
  simp only [show (7#usize).val=7 from rfl] at h7
  simp only [show (6#usize).val=6 from rfl,read6] at h6
  have hcomp7 := (native_complement_canonical platform _ (ca 7 (by decide))).1
  have hcomp6 := (native_complement_canonical platform _ (ca 6 (by decide))).1
  have hu7 := array_update alpha 7#usize (nativeComplement alpha.val[7]!) (by simp)
  have hu6 := array_update absorption 6#usize (nativeComplement alpha.val[6]!) (by simp)
  dsimp only [absorption] at h6 hu6
  have hfinal := statement_xor_decode platform alpha ca
  change ValuePointCanonical final ∧ _ at hfinal
  let points := Array.make 3#usize [alpha,successor,final]
  have hsize : Slice.len (Array.to_slice alpha)=10#usize := by
    apply UScalar.eq_of_val_eq
    simp
  refine ⟨points,?_,?_,?_⟩
  · simp only [aspis_core.state_only_prefix.r0.statement_points,
      aspis_core.state_only_prefix.state_only_statement_points,lift,bind_ok,hsize,
      hsucc,h7,hcomp7,hu7,h6,hcomp6,hu6]
    rfl
  · intro k hk
    have cases : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases cases with h | h | h <;> subst k
    · change ValuePointCanonical alpha; exact ca
    · change ValuePointCanonical successor; exact csucc
    · change ValuePointCanonical final; exact hfinal.1
  · intro k i
    fin_cases k
    · change absQM31 alpha.val[i.val]! = _
      rfl
    · change absQM31 successor.val[i.val]! = _
      exact dsucc i.val i.isLt
    · change absQM31 final.val[i.val]! = _
      exact hfinal.2 i.val i.isLt

#print axioms statement_xor_decode
#print axioms statement_points_decoded
end PTOP.R2L.C
end
