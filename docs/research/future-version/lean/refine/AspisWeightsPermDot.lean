import AspisFastPairingRefine
import AspisPreparedSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase fast_pairing AspisRefine.Relation
open scoped BigOperators
noncomputable section

theorem weights_perm_bound (j : Fin 4) : (arrayAt weights.PERM j).val < (4#usize).val := by
  fin_cases j <;> simp [arrayAt,weights.PERM]

def weightsPermWide (ap : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (j : Fin 4) : aspis_core.field.wide_exact.WideExact :=
  arrayAt ap ⟨(arrayAt weights.PERM j).val,weights_perm_bound j⟩

theorem weights_perm_add (i base : Usize) (hi : i.val < 4) (hb : base.val ≤ 12) :
    (Usize.wrapping_add i base).val = base.val+i.val := by
  have hs : 1024 < UScalar.size .Usize := by
    simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by omega)]
  omega

def weightsPermPairs (ap : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (m : Array aspis_core.field.QM31 16#usize) (base : Usize) (hb : base.val ≤ 12)
    : Nat → Nat → List EPair
  | 0,_ => []
  | n+1,i => (if h : i < 4 then (weightsPermWide ap ⟨i,h⟩,arrayAt m ⟨base.val+i,by scalar_tac⟩)
      else (aspis_core.field.wide_exact.WideExact.ZERO,aspis_core.field.QM31.ZERO)) ::
      weightsPermPairs ap m base hb n (i+1)

theorem weightsPermPairs_ofFn (ap : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (m : Array aspis_core.field.QM31 16#usize) (base : Usize) (hb : base.val ≤ 12)
    (n i : Nat) : weightsPermPairs ap m base hb n i =
    List.ofFn (fun j : Fin n => if h : i+j.val < 4 then
      (weightsPermWide ap ⟨i+j.val,h⟩,arrayAt m ⟨base.val+(i+j.val),by scalar_tac⟩)
      else (aspis_core.field.wide_exact.WideExact.ZERO,aspis_core.field.QM31.ZERO)) := by
  induction n generalizing i with
  | zero => simp [weightsPermPairs]
  | succ n ih => simp [weightsPermPairs,List.ofFn_succ,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Control-flow join only; the public refinement below discharges run success. -/
theorem weights_perm_loop_of_run
    (ap : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (m : Array aspis_core.field.QM31 16#usize) (base : Usize) (hb : base.val ≤ 12)
    (n : Nat) (i : Usize) (hi : i.val+n = 4) (dot final : EbyKDot)
    (hrun : eDotRun dot (weightsPermPairs ap m base hb n i.val) = .ok final) :
    weights.perm_dot_loop {start := i, «end» := 4#usize} ap m base dot =
      (do let z ← EbyKDot.finish final; .ok (.Ok z)) := by
  induction n generalizing i dot with
  | zero =>
    have hd : dot = final := by simpa [weightsPermPairs,eDotRun] using hrun
    subst dot
    have hn := usize_range_next_ge i 4#usize (by scalar_tac)
    unfold weights.perm_dot_loop
    rw [loop]
    simp [weights.perm_dot_loop.body,hn,Bind.bind,uncurry]
  | succ n ih =>
    have hil : i.val < 4 := by scalar_tac
    have hin := small_increment i (by scalar_tac)
    have hn := small_range_next i 4#usize (by scalar_tac) (by scalar_tac)
    simp only [weightsPermPairs,dif_pos hil,eDotRun] at hrun
    have hpush : ∃ dot1,
        EbyKDot.push dot (weightsPermWide ap ⟨i.val,hil⟩) (arrayAt m ⟨base.val+i.val,by scalar_tac⟩) = .ok (.Ok (),dot1) ∧
        eDotRun dot1 (weightsPermPairs ap m base hb n (i.val+1)) = .ok final := by
      cases h : EbyKDot.push dot (weightsPermWide ap ⟨i.val,hil⟩) (arrayAt m ⟨base.val+i.val,by scalar_tac⟩) using Result.cases with
      | ret p =>
        rcases p with ⟨r,dot1⟩
        cases r with
        | Err e => simp [h,Bind.bind,uncurry] at hrun
        | Ok u => cases u; exact ⟨dot1,rfl,by simpa [h,weightsPermPairs,Bind.bind,uncurry,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hrun⟩
      | vis e k => simp [h,Bind.bind,uncurry] at hrun
      | div => simp [h,Bind.bind,uncurry] at hrun
    obtain ⟨dot1,hpush,hrun1⟩ := hpush
    have hv := weights_perm_add i base hil hb
    have ht := ih (Usize.wrapping_add i 1#usize) (by scalar_tac) dot1 (by simpa only [hin] using hrun1)
    unfold weights.perm_dot_loop at ht ⊢
    rw [loop]
    simp only [weights.perm_dot_loop.body,hn,Bind.bind,bind_ok,uncurry,
      array_index_at weights.PERM i hil,
      array_index_at ap (arrayAt weights.PERM ⟨i.val,hil⟩) (weights_perm_bound _),
      bind_lift,array_index_at m (Usize.wrapping_add i base) (by rw [hv]; scalar_tac)]
    simp only [weightsPermWide] at hpush
    simp only [hv,hpush]
    simpa only [weights.perm_dot_loop.body,bind_lift,bind_ok,uncurry] using ht

/-- Four canonical pairs discharge both accumulator capacity and checked operands. -/
theorem weights_perm_dot_refines (ap : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (m : Array aspis_core.field.QM31 16#usize) (base : Usize) (hb : base.val ≤ 12)
    (hd : ∀ j, CanonE (arrayAt ap j)) (hf : ∀ j, CanonQM31 (arrayAt m j)) :
    ∃ z, weights.perm_dot ap m base = .ok (.Ok z) ∧ CanonE z ∧
      absE z = ∑ j : Fin 4, absE (weightsPermWide ap j) * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (arrayAt m ⟨base.val+j.val,by scalar_tac⟩)) := by
  obtain ⟨s,z,hrun,hfinish,_,cz,ez⟩ := pairing_edot_fin_refines (n := 4)
    (weightsPermWide ap) (fun j => arrayAt m ⟨base.val+j.val,by scalar_tac⟩)
    (fun j => hd _) (fun j => hf _) (by scalar_tac)
  have hr : eDotRun ⟨⟨Array.repeat 4#usize 0#u64⟩,⟨Array.repeat 4#usize 0#u64⟩,0#usize⟩
      (weightsPermPairs ap m base hb 4 0) = .ok s := by
    rw [weightsPermPairs_ofFn]
    simpa only [EbyKDot.new,canonical.Dot.new,bind_ok,Nat.zero_add,
      Fin.isLt,dif_pos,Fin.eta] using hrun
  have ht := weights_perm_loop_of_run ap m base hb 4 0#usize (by scalar_tac) _ s hr
  refine ⟨z,?_,cz,ez⟩
  simpa [weights.perm_dot,EbyKDot.new,canonical.Dot.new,hfinish] using ht

#print axioms weights_perm_bound
#print axioms weights_perm_add
#print axioms weightsPermPairs_ofFn
#print axioms weights_perm_loop_of_run
#print axioms weights_perm_dot_refines
end
end AspisRefine
