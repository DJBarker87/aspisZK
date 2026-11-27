import I3StdMapLimbs
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem limbProjection_nat_mul (l : Fin 4) (n : Nat) (x : QM31Exact) :
    limbProjection l ((n : QM31Exact)*x)=(n : M31Exact)*limbProjection l x := by
  simpa only [nsmul_eq_mul] using map_nsmul (limbProjection l) n x

theorem limbProjection_matrix (l : Fin 4) (output : Nat) (a b c d : QM31Exact) :
    limbProjection l (externalMatrixRow output a b c d)=
      externalMatrixRow output (limbProjection l a) (limbProjection l b) (limbProjection l c) (limbProjection l d) := by
  have two : ∀ x : QM31Exact, limbProjection l (2*x)=2*limbProjection l x := by
    intro x
    simpa only [Nat.cast_ofNat] using limbProjection_nat_mul l 2 x
  have three : ∀ x : QM31Exact, limbProjection l (3*x)=3*limbProjection l x := by
    intro x
    simpa only [Nat.cast_ofNat] using limbProjection_nat_mul l 3 x
  unfold externalMatrixRow
  split <;> simp only [map_add,two,three]

theorem mapped_matrix_row_readback (platform : I1.PlatformWord64)
    (mapRow : StdArrayMapExtensionLimbs19) (row : FourQ) (input : FourLimbs)
    (output : Usize) (out : aspis_core.field.QM31) (ho : output.val<4)
    (mapped : core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324 row
      aspis_statement.state_only_poseidon.extension_limbs=ok input)
    (success : aspis_statement.state_only_poseidon.external_linear_lazy_row input output=ok out) :
    CanonQM31 out ∧ absQM31 out=externalMatrixRow output.val (absQM31 row[0]!) (absQM31 row[1]!)
      (absQM31 row[2]!) (absQM31 row[3]!) := by
  obtain ⟨co,eo⟩ := external_matrix_row_readback platform input output out ho success
  have cols : ∀ l : Fin 4, limbProjection l (absQM31 out)=
      limbProjection l (externalMatrixRow output.val (absQM31 row[0]!) (absQM31 row[1]!)
        (absQM31 row[2]!) (absQM31 row[3]!)) := by
    intro l
    rw [eo l,limbProjection_matrix]
    have m0 := mapRow row input mapped (0 : Fin 4) l
    have m1 := mapRow row input mapped (1 : Fin 4) l
    have m2 := mapRow row input mapped (2 : Fin 4) l
    have m3 := mapRow row input mapped (3 : Fin 4) l
    change (input[0]!)[l.val]! =limbWord row[0]! l.val at m0
    change (input[1]!)[l.val]! =limbWord row[1]! l.val at m1
    change (input[2]!)[l.val]! =limbWord row[2]! l.val at m2
    change (input[3]!)[l.val]! =limbWord row[3]! l.val at m3
    rw [m0,m1,m2,m3]
    simp only [limbProjection_native]
  refine ⟨co,?_⟩
  apply QuadraticAlgebra.ext
  · apply QuadraticAlgebra.ext
    · exact cols 0
    · exact cols 1
  · apply QuadraticAlgebra.ext
    · exact cols 2
    · exact cols 3

#print axioms limbProjection_nat_mul
#print axioms limbProjection_matrix
#print axioms mapped_matrix_row_readback
end I3
