import AspisWeightsFactorState
import AspisWeightsCircleShape

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation AspisCircleTensorBinding
attribute [local irreducible] absQM31
noncomputable section

theorem weights_double_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, weights.double x = .ok z ∧ CanonQM31 z ∧ absQM31 z = doubledFactor (absQM31 x) 1 := by
  obtain ⟨s,hs,cs,es⟩ := qm31_mul_refines x x hx hx
  obtain ⟨d,hd,cd,ed⟩ := qm31_add_refines s s cs cs
  obtain ⟨z,hz,cz,ez⟩ := qm31_sub_refines d aspis_core.field.QM31.ONE cd qm31_one_canon
  refine ⟨z,by simp [weights.double,hs,hd,hz,Bind.bind],cz,?_⟩
  rw [ez,ed,es,absQM31_one]
  simp only [doubledFactor]
  ring

theorem weights_double_twice (x : QM31Exact) :
    doubledFactor (doubledFactor x 1) 1 = doubledFactor x 2 := rfl

/-- Four line factors stay symbolic under repeated doubling. -/
def weightsLineFill (k : Fin 5) : Nat → Nat → QM31Exact → WeightsFactorModel → WeightsFactorModel
  | 0,_,_,f => f
  | n+1,i,x,f => if h : i < 5 then weightsLineFill k n (i+1) (doubledFactor x 2)
      (Function.update f k (Function.update (f k) ⟨i,h⟩ (AspisWeightsFactors.lineFactor x)))
    else f

theorem weights_circle_row_index (k : Usize) (hk : k.val < 2) :
    (Usize.wrapping_add 3#usize k).val = 3+k.val := by
  have hs : 1024 < UScalar.size .Usize := by
    simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  rw [Usize.wrapping_add_val_eq]
  simp only [show (3#usize).val = 3 from by scalar_tac]
  exact Nat.mod_eq_of_lt (by omega)

/-- Source circle-row line recurrence, including both doubles per iteration. -/
theorem weights_new_line_loop_refines
    (k : Usize) (hk : k.val < 2) (n : Nat) (i : Usize) (hi : i.val+n = 5)
    (f : WeightsFactorArray) (hf : weightsFactorCanon f)
    (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ out, weights.Weights.new_loop1_loop0 {start := i, «end» := 5#usize} f k x = .ok out ∧
      weightsFactorCanon out ∧ weightsFactorAbs out =
        weightsLineFill ⟨3+k.val,by omega⟩ n i.val (absQM31 x) (weightsFactorAbs f) := by
  induction n generalizing i f x with
  | zero =>
    refine ⟨f,?_,hf,rfl⟩
    have hn := usize_range_next_ge i 5#usize (by scalar_tac)
    unfold weights.Weights.new_loop1_loop0
    rw [loop]
    simp [weights.Weights.new_loop1_loop0.body,hn,uncurry]
  | succ n ih =>
    have hil : i.val < 5 := by omega
    let row := Usize.wrapping_add 3#usize k
    have hr : row.val = 3+k.val := weights_circle_row_index k hk
    have hrow : row.val < 5 := by omega
    obtain ⟨y,hy,cy,ey⟩ := weights_double_refines x hx
    obtain ⟨q,hq,cq,eq⟩ := qm31_mul_refines x y hx cy
    obtain ⟨x1,hx1,cx1,ex1⟩ := weights_double_refines y cy
    have ex1' : absQM31 x1 = doubledFactor (absQM31 x) 2 := by rw [ex1,ey,weights_double_twice]
    let v := Array.make 4#usize [aspis_core.field.QM31.ONE,x,y,q]
    have cv : ∀ m, CanonQM31 (arrayAt v m) := by
      intro m
      fin_cases m <;> simp [v,arrayAt,qm31_one_canon,hx,cy,cq]
    have ev : (fun m => absQM31 (arrayAt v m)) = AspisWeightsFactors.lineFactor (absQM31 x) := by
      funext m
      fin_cases m <;> simp [v,arrayAt,AspisWeightsFactors.lineFactor,absQM31_one,eq,ey]
    let f1 := weightsSetFactor f row i hrow v
    have cf1 := weights_set_factor_canon f hf row i hrow v cv
    obtain ⟨out,hout,cout,eout⟩ := ih (Usize.wrapping_add i 1#usize)
      (by have := small_increment i (by omega); omega) f1 cf1 x1 cx1
    refine ⟨out,?_,cout,?_⟩
    · have hn := small_range_next i 5#usize (by scalar_tac) (by scalar_tac)
      have body : weights.Weights.new_loop1_loop0.body k {start := i, «end» := 5#usize} f x =
          .ok (.cont ({start := Usize.wrapping_add i 1#usize, «end» := 5#usize},f1,x1)) := by
        simp only [weights.Weights.new_loop1_loop0.body,hn,bind_ok,uncurry,hy,hq,bind_lift,hx1]
        change (do
          let (a,back) ← Array.index_mut_usize f row
          let a1 ← Array.update a i v
          .ok (ControlFlow.cont (β := WeightsFactorArray)
            (({start := Usize.wrapping_add i 1#usize, «end» := 5#usize} : core.ops.range.Range Usize),back a1,x1))) = _
        simp [Bind.bind,array_mut_at f row (by scalar_tac),bind_ok,
          weights_array_update (arrayAt f ⟨row.val,hrow⟩) i hil v]
        rfl
      unfold weights.Weights.new_loop1_loop0 at hout ⊢
      rw [loop]
      simpa only [body,bind_ok] using hout
    · rw [eout,ex1']
      simp only [weightsLineFill,dite_eq_left hil,small_increment i (by omega)]
      congr 1
      rw [weights_set_factor_abs f row i hrow hil v]
      have hfin : (⟨row.val,hrow⟩ : Fin 5) = ⟨3+k.val,by omega⟩ := Fin.ext hr
      rw [hfin]
      apply congrArg (Function.update (weightsFactorAbs f) ⟨3+k.val,by omega⟩)
      apply congrArg (Function.update (weightsFactorAbs f ⟨3+k.val,by omega⟩) ⟨i.val,hil⟩)
      exact ev

#print axioms weights_double_refines
#print axioms weights_double_twice
#print axioms weights_circle_row_index
#print axioms weights_new_line_loop_refines
end
end AspisRefine
