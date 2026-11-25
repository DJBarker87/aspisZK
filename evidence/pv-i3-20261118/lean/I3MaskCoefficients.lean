import I3MaskWriterLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def maskCoefficients {F : Type*} [Zero F] [Mul F]
    (basis : Nat → F) (c1 mask : Nat → F) : Nat → F :=
  writerStage (writerStage (fun _ => 0) (fun i => c1 i*basis (i%4))
    (maskExponent false) 16) (fun i => mask i*basis (i%4)) (maskExponent true) 10

theorem native_mask_coefficients
    (c1 : Array aspis_core.field.QM31 16#usize) (mask : Array aspis_core.field.QM31 10#usize)
    (b1 b2 : Array aspis_core.field.QM31 27#usize)
    (hc : ∀ y ∈ c1.val, CanonQM31 y) (hm : ∀ y ∈ mask.val, CanonQM31 y)
    (h1 : aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
      {start:=0#usize,«end»:=16#usize} c1 (Array.repeat 27#usize aspis_core.field.QM31.ZERO)=ok b1)
    (h2 : aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
      {start:=0#usize,«end»:=10#usize} mask b1=ok b2) :
    (∀ y ∈ b2.val, CanonQM31 y) ∧ ∀ j, j<27 → absQM31 b2[j]! =
      maskCoefficients towerBasis (fun i => absQM31 c1[i]!) (fun i => absQM31 mask[i]!) j := by
  change loop (fun s => maskWriterBody c1 aspis_core.state_only_hiding.FACTOR_EXPONENTS s.1 s.2)
    ({start:=0#usize,«end»:=16#usize},Array.repeat 27#usize aspis_core.field.QM31.ZERO)=ok b1 at h1
  change loop (fun s => maskWriterBody mask aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS s.1 s.2)
    ({start:=0#usize,«end»:=10#usize},b1)=ok b2 at h2
  obtain ⟨cb1,eb1⟩ := mask_writer_loop c1 aspis_core.state_only_hiding.FACTOR_EXPONENTS _ b1
    (by decide) hc (I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon) h1
  obtain ⟨cb2,eb2⟩ := mask_writer_loop mask aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS b1 b2
    (by decide) hm cb1 h2
  refine ⟨cb2,?_⟩
  intro j hj
  rw [eb2 j hj]
  have zeroRead : ∀ j, j<27 → absQM31 (Array.repeat 27#usize aspis_core.field.QM31.ZERO)[j]! =0 := by
    intro j hj
    rw [Array.getElem!_Nat_eq]
    have hzero := list_get_preserves (fun y => y=aspis_core.field.QM31.ZERO)
      (Array.repeat 27#usize aspis_core.field.QM31.ZERO).val
      (I1.array_repeat_preserves _ _ _ rfl) j (by rw [Array.property]; exact hj)
    rw [hzero,absQM31_zero]
  have stage_congr : ∀ k j, j<27 →
      writerStage (fun j => absQM31 b1[j]!)
        (fun i => absQM31 mask[i]!*towerBasis (i%4))
        (fun i => (aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS[i]!).val) k j =
      writerStage (writerStage (fun _ => 0) (fun i => absQM31 c1[i]!*towerBasis (i%4))
        (maskExponent false) 16) (fun i => absQM31 mask[i]!*towerBasis (i%4))
        (maskExponent true) k j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [writerStage,eb1 j hj]
      have aux : ∀ k j, j<27 →
          writerStage (fun j => absQM31 (Array.repeat 27#usize aspis_core.field.QM31.ZERO)[j]!)
            (fun i => absQM31 c1[i]!*towerBasis (i%4)) (maskExponent false) k j =
          writerStage (fun _ => 0) (fun i => absQM31 c1[i]!*towerBasis (i%4)) (maskExponent false) k j := by
        intro k
        induction k with
        | zero => exact zeroRead
        | succ k ih => intro j hj; simp only [writerStage]; split_ifs <;> first | rfl | exact ih j hj
      exact aux 16 j hj
    | succ k ih =>
      intro j hj
      change (if j=maskExponent true k then _ else _)=(if j=maskExponent true k then _ else _)
      split_ifs <;> first | rfl | exact ih j hj
  exact stage_congr 10 j hj

#print axioms native_mask_coefficients
end I3
