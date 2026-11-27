import AspisWeightsMaskColumns
import AspisWeightsQuarterScale

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] AspisR1.RoundPairing.quarter
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
open scoped BigOperators
attribute [local irreducible] absE absQM31
noncomputable section

def weightsInactiveRow (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (m : Fin 16 → QM31Exact) (b : Fin 4) : WideExact :=
  absE (weightsPermWide ap1 b) * ∑ a : Fin 4,
    absE (weightsPermWide ap0 a) * algebraMap QM31Exact WideExact (m ⟨4*b.val+a.val,by omega⟩)

attribute [local irreducible] weightsInactiveRow

theorem weights_four_mul (i : Usize) (hi : i.val < 4) :
    (Usize.wrapping_mul 4#usize i).val = 4*i.val := by
  have hs : 1024 < UScalar.size .Usize := by
    simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  rw [Usize.wrapping_mul_val_eq]
  simp only [show (4#usize).val = 4 from by scalar_tac]
  exact Nat.mod_eq_of_lt (by omega)

theorem weights_sum_tail_ofFn (f : Nat → WideExact) (n i : Nat) :
    sumTail f n i = (List.ofFn (fun j : Fin n => f (i+j.val))).sum := by
  induction n generalizing i with
  | zero => simp [sumTail]
  | succ n ih => simp [sumTail,List.ofFn_succ,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- The four source row contractions, including terminal quarter-squared scaling. -/
theorem weights_inactive_contraction_refines
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (h0 : ∀ j, CanonE (arrayAt ap0 j)) (h1 : ∀ j, CanonE (arrayAt ap1 j))
    (m : Array aspis_core.field.QM31 16#usize) (hm : ∀ s, CanonQM31 (arrayAt m s))
    (n : Nat) (i : Usize) (hi : i.val+n = 4)
    (total : aspis_core.field.wide_exact.WideExact) (ht : CanonE total) :
    ∃ z, weights.Weights.inactive_tensor_loop1 {start := i, «end» := 4#usize}
        ap0 ap1 m total = .ok (.Ok z) ∧ CanonE z ∧
      absE z = (AspisR1.RoundPairing.quarter : WideExact)^2 *
        (absE total + sumTail (fun b => if h : b < 4 then
          weightsInactiveRow ap0 ap1 (fun s => absQM31 (arrayAt m s)) ⟨b,h⟩ else 0) n i.val) := by
  induction n generalizing i total with
  | zero =>
    obtain ⟨z,hz,cz,ez⟩ := weights_quarter_squared_refines total ht
    refine ⟨z,?_,cz,by simpa only [sumTail,add_zero] using ez⟩
    have hn := usize_range_next_ge i 4#usize (by scalar_tac)
    obtain ⟨q,hq,_,_⟩ := m31_mul_refines weights.QUARTER weights.QUARTER
      weights_quarter_canon weights_quarter_canon
    have hz1 : aspis_core.field.wide_exact.WideExact.mul_m31 total q = .ok z := by
      simpa [hq,Bind.bind] using hz
    unfold weights.Weights.inactive_tensor_loop1
    rw [loop]
    simp [weights.Weights.inactive_tensor_loop1.body,hn,hq,hz1,uncurry]
  | succ n ih =>
    have hil : i.val < 4 := by omega
    have hn := weights_range_next i 4#usize (by scalar_tac) (by scalar_tac)
    have hin := pairing_count_increment i (by omega)
    have hbase := weights_four_mul i hil
    obtain ⟨p,hp,cp,ep⟩ := weights_perm_dot_refines ap0 m (Usize.wrapping_mul 4#usize i)
      (by rw [hbase]; omega) h0 hm
    let b : Fin 4 := ⟨i.val,hil⟩
    obtain ⟨v,hv,cv,ev⟩ := wide_mul_refines (weightsPermWide ap1 b) p (h1 _) cp
    obtain ⟨t,hat,ct,et⟩ := wide_add_refines total v ht cv
    obtain ⟨z,hz,cz,ez⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) t ct
    refine ⟨z,?_,cz,?_⟩
    · have body : weights.Weights.inactive_tensor_loop1.body ap0 ap1 m
          {start := i, «end» := 4#usize} total =
          .ok (.cont ({start := Usize.wrapping_add i 1#usize, «end» := 4#usize},t)) := by
        simp only [weights.Weights.inactive_tensor_loop1.body,hn,bind_ok,uncurry,bind_lift,hp,
          core.result.Result.Insts.CoreOpsTry.branch,
          array_index_at weights.PERM i hil,
          array_index_at ap1 (arrayAt weights.PERM ⟨i.val,hil⟩) (weights_perm_bound _)]
        change (do
          let v ← aspis_core.field.wide_exact.WideExact.mul (weightsPermWide ap1 b) p
          let t ← aspis_core.field.wide_exact.WideExact.add total v
          .ok (ControlFlow.cont (β := core.result.Result aspis_core.field.wide_exact.WideExact verifier.Error)
            (({start := Usize.wrapping_add i 1#usize, «end» := 4#usize} : core.ops.range.Range Usize),t))) = _
        simp [Bind.bind,hv,hat]
      unfold weights.Weights.inactive_tensor_loop1 at hz ⊢
      rw [loop]
      simpa only [body,bind_ok] using hz
    · rw [ez,et,ev,ep,hin,sumTail]
      simp only [dif_pos hil]
      unfold weightsInactiveRow
      have he : ∑ a : Fin 4, absE (weightsPermWide ap0 a) *
          algebraMap QM31Exact WideExact (absQM31 (arrayAt m ⟨(Usize.wrapping_mul 4#usize i).val+a.val,by scalar_tac⟩)) =
          ∑ a : Fin 4, absE (weightsPermWide ap0 a) *
          algebraMap QM31Exact WideExact (absQM31 (arrayAt m ⟨4*b.val+a.val,by scalar_tac⟩)) := by
        apply Finset.sum_congr rfl
        intro a _
        have hidx : (⟨(Usize.wrapping_mul 4#usize i).val+a.val,by scalar_tac⟩ : Fin (16#usize).val) =
            ⟨4*b.val+a.val,by scalar_tac⟩ := by
          apply Fin.ext
          change (Usize.wrapping_mul 4#usize i).val+a.val = 4*b.val+a.val
          rw [hbase]
        exact congrArg (fun s => absE (weightsPermWide ap0 a) *
          algebraMap QM31Exact WideExact (absQM31 (arrayAt m s))) hidx
      rw [he]
      ring

def weightsInactiveValue (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (groups : Array aspis_core.field.QM31 12#usize) : WideExact :=
  AspisR1.RoundPairing.quarter^2 * ∑ b : Fin 4,
    weightsInactiveRow ap0 ap1
      (AspisWeightsInactive.maskColumn (fun g => absQM31 (arrayAt groups g))) b

/-- All source mask construction, checked dots and final scaling are discharged. -/
theorem weights_inactive_tensor_refines
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (h0 : ∀ j, CanonE (arrayAt ap0 j)) (h1 : ∀ j, CanonE (arrayAt ap1 j))
    (groups : Array aspis_core.field.QM31 12#usize) (hg : ∀ g, CanonQM31 (arrayAt groups g)) :
    ∃ z, weights.Weights.inactive_tensor ap0 ap1 groups = .ok (.Ok z) ∧ CanonE z ∧
      absE z = weightsInactiveValue ap0 ap1 groups := by
  obtain ⟨m,hm,cm,em⟩ := weights_mask_columns_refines groups hg
  obtain ⟨z,hz,cz,ez⟩ := weights_inactive_contraction_refines ap0 ap1 h0 h1 m cm
    4 0#usize (by scalar_tac) aspis_core.field.wide_exact.WideExact.ZERO e_zero_canon
  refine ⟨z,?_,cz,?_⟩
  · simpa only [weights.Weights.inactive_tensor,hm,bind_ok] using hz
  · rw [ez,absE_zero,zero_add,weights_sum_tail_ofFn,List.sum_ofFn]
    simp only [show (0#usize).val = 0 from by scalar_tac,Nat.zero_add,Fin.isLt,dif_pos,Fin.eta]
    have he : (fun s : Fin 16 => absQM31 (arrayAt m s)) =
        AspisWeightsInactive.maskColumn (fun g => absQM31 (arrayAt groups g)) := funext em
    unfold weightsInactiveValue
    rw [he]

#print axioms weights_four_mul
#print axioms weights_sum_tail_ofFn
#print axioms weights_inactive_contraction_refines
#print axioms weights_inactive_tensor_refines
end
end AspisRefine
