import AspisFastPairingRefine
import AspisPreparedSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase fast_pairing AspisRefine.Relation
open scoped BigOperators
noncomputable section

def weightsLibraPairs (libra : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (eq : Array aspis_core.field.QM31 64#usize)
    : Nat → Nat → List EPair
  | 0,_ => []
  | n+1,i => (if h : i < 4 then (arrayAt libra ⟨i,h⟩,arrayAt eq ⟨i,by scalar_tac⟩)
      else (aspis_core.field.wide_exact.WideExact.ZERO,aspis_core.field.QM31.ZERO)) ::
      weightsLibraPairs libra eq n (i+1)

theorem weightsLibraPairs_ofFn (libra : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (eq : Array aspis_core.field.QM31 64#usize)
    (n i : Nat) : weightsLibraPairs libra eq n i =
    List.ofFn (fun j : Fin n => if h : i+j.val < 4 then
      (arrayAt libra ⟨i+j.val,h⟩,arrayAt eq ⟨i+j.val,by scalar_tac⟩)
      else (aspis_core.field.wide_exact.WideExact.ZERO,aspis_core.field.QM31.ZERO)) := by
  induction n generalizing i with
  | zero => simp [weightsLibraPairs]
  | succ n ih => simp [weightsLibraPairs,List.ofFn_succ,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Raw checked sequencing preserves Parse and program failures on noncanonical inputs. -/
def weightsLibraSteps (libra : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (eq : Array aspis_core.field.QM31 64#usize) :
    Nat → Nat → EbyKDot → Result (core.result.Result aspis_core.field.wide_exact.WideExact verifier.Error)
  | 0,_,dot => do let z ← EbyKDot.finish dot; .ok (.Ok z)
  | n+1,i,dot => if h : i < 4 then do
      let (r,dot1) ← EbyKDot.push dot (arrayAt libra ⟨i,h⟩) (arrayAt eq ⟨i,by scalar_tac⟩)
      match r with
      | .Err _ => .ok (.Err verifier.Error.Parse)
      | .Ok _ => weightsLibraSteps libra eq n (i+1) dot1
    else .fail .panic

theorem weights_libra_loop_exact (libra : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (eq : Array aspis_core.field.QM31 64#usize)
    (n : Nat) (i : Usize) (hi : i.val+n = 4) (dot : EbyKDot) :
    weights.libra_at_loop {start := i, «end» := 4#usize} libra eq dot =
      weightsLibraSteps libra eq n i.val dot := by
  induction n generalizing i dot with
  | zero =>
    have hn := usize_range_next_ge i 4#usize (by scalar_tac)
    unfold weights.libra_at_loop
    rw [loop]
    simp [weights.libra_at_loop.body,hn,weightsLibraSteps,uncurry]
  | succ n ih =>
    have hil : i.val < 4 := by scalar_tac
    have hin := small_increment i (by scalar_tac)
    have hn := small_range_next i 4#usize (by scalar_tac) (by scalar_tac)
    unfold weights.libra_at_loop
    rw [loop]
    simp only [weights.libra_at_loop.body,hn,bind_ok,uncurry,
      array_index_at libra i hil,array_index_at eq i (by scalar_tac),weightsLibraSteps,dif_pos hil]
    classical
    have htotal : ∃ r, EbyKDot.push dot (arrayAt libra ⟨i.val,hil⟩)
        (arrayAt eq ⟨i.val,by scalar_tac⟩) = .ok r := by
      by_cases h : 4096 ≤ dot.count.val ∨ ¬ CanonQM31 (arrayAt eq ⟨i.val,by scalar_tac⟩)
      · exact ⟨_,pairing_edot_rejects _ _ _ h⟩
      · push Not at h
        obtain ⟨t,ht⟩ := pairing_edot_push_success dot (arrayAt libra ⟨i.val,hil⟩)
          (arrayAt eq ⟨i.val,by scalar_tac⟩) (by scalar_tac) h.2
        exact ⟨_,ht⟩
    obtain ⟨⟨r,dot1⟩,hp⟩ := htotal
    cases r with
    | Err _ => simp [hp,uncurry]
    | Ok _ =>
      have ht := ih (Usize.wrapping_add i 1#usize) (by scalar_tac) dot1
      simpa only [hp,bind_ok,uncurry,weights.libra_at_loop,weights.libra_at_loop.body,hin] using ht

theorem weights_libra_at_exact (libra : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (eq : Array aspis_core.field.QM31 64#usize) :
    weights.libra_at libra eq =
      (do let dot ← EbyKDot.new; weightsLibraSteps libra eq 4 0 dot) := by
  unfold weights.libra_at
  simp only [EbyKDot.new,canonical.Dot.new,bind_ok]
  exact weights_libra_loop_exact libra eq 4 0#usize (by scalar_tac) _

/-- Control-flow join only; the public refinement below discharges run success. -/
theorem weights_libra_loop_of_run
    (libra : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (eq : Array aspis_core.field.QM31 64#usize)
    (n : Nat) (i : Usize) (hi : i.val+n = 4) (dot final : EbyKDot)
    (hrun : eDotRun dot (weightsLibraPairs libra eq n i.val) = .ok final) :
    weights.libra_at_loop {start := i, «end» := 4#usize} libra eq dot =
      (do let z ← EbyKDot.finish final; .ok (.Ok z)) := by
  induction n generalizing i dot with
  | zero =>
    have hd : dot = final := by simpa [weightsLibraPairs,eDotRun] using hrun
    subst dot
    have hn := usize_range_next_ge i 4#usize (by scalar_tac)
    unfold weights.libra_at_loop
    rw [loop]
    simp [weights.libra_at_loop.body,hn,Bind.bind,uncurry]
  | succ n ih =>
    have hil : i.val < 4 := by scalar_tac
    have hin := small_increment i (by scalar_tac)
    have hn := small_range_next i 4#usize (by scalar_tac) (by scalar_tac)
    simp only [weightsLibraPairs,dif_pos hil,eDotRun] at hrun
    have hpush : ∃ dot1,
        EbyKDot.push dot (arrayAt libra ⟨i.val,hil⟩) (arrayAt eq ⟨i.val,by scalar_tac⟩) = .ok (.Ok (),dot1) ∧
        eDotRun dot1 (weightsLibraPairs libra eq n (i.val+1)) = .ok final := by
      cases h : EbyKDot.push dot (arrayAt libra ⟨i.val,hil⟩) (arrayAt eq ⟨i.val,by scalar_tac⟩) using Result.cases with
      | ret p =>
        rcases p with ⟨r,dot1⟩
        cases r with
        | Err e => simp [h,Bind.bind,uncurry] at hrun
        | Ok u => cases u; exact ⟨dot1,rfl,by simpa [h,weightsLibraPairs,Bind.bind,uncurry,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hrun⟩
      | vis e k => simp [h,Bind.bind,uncurry] at hrun
      | div => simp [h,Bind.bind,uncurry] at hrun
    obtain ⟨dot1,hpush,hrun1⟩ := hpush
    have ht := ih (Usize.wrapping_add i 1#usize) (by scalar_tac) dot1 (by simpa only [hin] using hrun1)
    unfold weights.libra_at_loop at ht ⊢
    rw [loop]
    simp only [weights.libra_at_loop.body,hn,Bind.bind,bind_ok,uncurry,
      array_index_at libra i hil,array_index_at eq i (by scalar_tac),hpush]
    exact ht

/-- Four canonical pairs discharge both accumulator capacity and checked operands. -/
theorem weights_libra_at_refines (libra : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (eq : Array aspis_core.field.QM31 64#usize)
    (hd : ∀ j, CanonE (arrayAt libra j)) (hf : ∀ j, CanonQM31 (arrayAt eq j)) :
    ∃ z, weights.libra_at libra eq = .ok (.Ok z) ∧ CanonE z ∧
      absE z = ∑ j : Fin 4, absE (arrayAt libra j) * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (arrayAt eq ⟨j.val,by scalar_tac⟩)) := by
  obtain ⟨s,z,hrun,hfinish,_,cz,ez⟩ := pairing_edot_fin_refines (n := 4)
    (fun j => arrayAt libra j) (fun j => arrayAt eq ⟨j.val,by scalar_tac⟩) hd (fun j => hf _) (by scalar_tac)
  have hr : eDotRun ⟨⟨Array.repeat 4#usize 0#u64⟩,⟨Array.repeat 4#usize 0#u64⟩,0#usize⟩
      (weightsLibraPairs libra eq 4 0) = .ok s := by
    rw [weightsLibraPairs_ofFn]
    simpa only [EbyKDot.new,canonical.Dot.new,bind_ok,Nat.zero_add,
      Fin.isLt,dif_pos,Fin.eta] using hrun
  have ht := weights_libra_loop_of_run libra eq 4 0#usize (by scalar_tac) _ s hr
  refine ⟨z,?_,cz,ez⟩
  simpa [weights.libra_at,EbyKDot.new,canonical.Dot.new,hfinish] using ht

#print axioms weightsLibraPairs_ofFn
#print axioms weights_libra_loop_exact
#print axioms weights_libra_at_exact
#print axioms weights_libra_loop_of_run
#print axioms weights_libra_at_refines
end
end AspisRefine
