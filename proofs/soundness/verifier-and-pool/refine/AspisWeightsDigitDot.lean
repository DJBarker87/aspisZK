import AspisFastPairingRefine
import AspisPreparedSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase fast_pairing AspisRefine.Relation
open scoped BigOperators
noncomputable section

def weightsKPairs (digits factors : Array aspis_core.field.QM31 4#usize)
    : Nat → Nat → List KPair
  | 0,_ => []
  | n+1,i => (if h : i < 4 then (arrayAt digits ⟨i,h⟩,arrayAt factors ⟨i,h⟩)
      else (aspis_core.field.QM31.ZERO,aspis_core.field.QM31.ZERO)) ::
      weightsKPairs digits factors n (i+1)

theorem weightsKPairs_ofFn (digits factors : Array aspis_core.field.QM31 4#usize)
    (n i : Nat) : weightsKPairs digits factors n i =
    List.ofFn (fun j : Fin n => if h : i+j.val < 4 then
      (arrayAt digits ⟨i+j.val,h⟩,arrayAt factors ⟨i+j.val,h⟩)
      else (aspis_core.field.QM31.ZERO,aspis_core.field.QM31.ZERO)) := by
  induction n generalizing i with
  | zero => simp [weightsKPairs]
  | succ n ih => simp [weightsKPairs,List.ofFn_succ,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Raw checked sequencing preserves Parse and program failures on noncanonical inputs. -/
def weightsDigitSteps (digits factors : Array aspis_core.field.QM31 4#usize) :
    Nat → Nat → KbyKDot → Result (core.result.Result aspis_core.field.QM31 verifier.Error)
  | 0,_,dot => do let z ← KbyKDot.finish dot; .ok (.Ok z)
  | n+1,i,dot => if h : i < 4 then do
      let (r,dot1) ← KbyKDot.push dot (arrayAt digits ⟨i,h⟩) (arrayAt factors ⟨i,h⟩)
      match r with
      | .Err _ => .ok (.Err verifier.Error.Parse)
      | .Ok _ => weightsDigitSteps digits factors n (i+1) dot1
    else .fail .panic

theorem weights_digit_loop_exact (digits factors : Array aspis_core.field.QM31 4#usize)
    (n : Nat) (i : Usize) (hi : i.val+n = 4) (dot : KbyKDot) :
    weights.digit_dot_loop {start := i, «end» := 4#usize} digits factors dot =
      weightsDigitSteps digits factors n i.val dot := by
  induction n generalizing i dot with
  | zero =>
    have hn := usize_range_next_ge i 4#usize (by scalar_tac)
    unfold weights.digit_dot_loop
    rw [loop]
    simp [weights.digit_dot_loop.body,hn,weightsDigitSteps,uncurry]
  | succ n ih =>
    have hil : i.val < 4 := by omega
    have hin := small_increment i (by omega)
    have hn := small_range_next i 4#usize (by scalar_tac) (by scalar_tac)
    unfold weights.digit_dot_loop
    rw [loop]
    simp only [weights.digit_dot_loop.body,hn,bind_ok,uncurry,
      array_index_at digits i hil,array_index_at factors i hil,weightsDigitSteps,dif_pos hil]
    classical
    have htotal : ∃ r, KbyKDot.push dot (arrayAt digits ⟨i.val,hil⟩)
        (arrayAt factors ⟨i.val,hil⟩) = .ok r := by
      by_cases h : 4096 ≤ dot.count.val ∨ ¬ CanonQM31 (arrayAt digits ⟨i.val,hil⟩) ∨
          ¬ CanonQM31 (arrayAt factors ⟨i.val,hil⟩)
      · exact ⟨_,pairing_kdot_rejects _ _ _ h⟩
      · push Not at h
        obtain ⟨t,ht⟩ := pairing_kdot_push_success dot (arrayAt digits ⟨i.val,hil⟩)
          (arrayAt factors ⟨i.val,hil⟩) (by omega) h.2.1 h.2.2
        exact ⟨_,ht⟩
    obtain ⟨⟨r,dot1⟩,hp⟩ := htotal
    cases r with
    | Err _ => simp [hp,uncurry]
    | Ok _ =>
      have ht := ih (Usize.wrapping_add i 1#usize) (by omega) dot1
      simpa only [hp,bind_ok,uncurry,weights.digit_dot_loop,weights.digit_dot_loop.body,hin] using ht

theorem weights_digit_dot_exact (digits factors : Array aspis_core.field.QM31 4#usize) :
    weights.digit_dot digits factors =
      (do let dot ← KbyKDot.new; weightsDigitSteps digits factors 4 0 dot) := by
  unfold weights.digit_dot
  simp only [KbyKDot.new,canonical.Dot.new,bind_ok]
  exact weights_digit_loop_exact digits factors 4 0#usize (by scalar_tac) _

/-- Control-flow join only; the public refinement below discharges run success. -/
theorem weights_digit_loop_of_run
    (digits factors : Array aspis_core.field.QM31 4#usize)
    (n : Nat) (i : Usize) (hi : i.val+n = 4) (dot final : KbyKDot)
    (hrun : kDotRun dot (weightsKPairs digits factors n i.val) = .ok final) :
    weights.digit_dot_loop {start := i, «end» := 4#usize} digits factors dot =
      (do let z ← KbyKDot.finish final; .ok (.Ok z)) := by
  induction n generalizing i dot with
  | zero =>
    have hd : dot = final := by simpa [weightsKPairs,kDotRun] using hrun
    subst dot
    have hn := usize_range_next_ge i 4#usize (by scalar_tac)
    unfold weights.digit_dot_loop
    rw [loop]
    simp [weights.digit_dot_loop.body,hn,Bind.bind,uncurry]
  | succ n ih =>
    have hil : i.val < 4 := by omega
    have hin := small_increment i (by omega)
    have hn := small_range_next i 4#usize (by scalar_tac) (by scalar_tac)
    simp only [weightsKPairs,dif_pos hil,kDotRun] at hrun
    have hpush : ∃ dot1,
        KbyKDot.push dot (arrayAt digits ⟨i.val,hil⟩) (arrayAt factors ⟨i.val,hil⟩) = .ok (.Ok (),dot1) ∧
        kDotRun dot1 (weightsKPairs digits factors n (i.val+1)) = .ok final := by
      cases h : KbyKDot.push dot (arrayAt digits ⟨i.val,hil⟩) (arrayAt factors ⟨i.val,hil⟩) using Result.cases with
      | ret p =>
        rcases p with ⟨r,dot1⟩
        cases r with
        | Err e => simp [h,Bind.bind,uncurry] at hrun
        | Ok u => cases u; exact ⟨dot1,rfl,by simpa [h,weightsKPairs,Bind.bind,uncurry,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hrun⟩
      | vis e k => simp [h,Bind.bind,uncurry] at hrun
      | div => simp [h,Bind.bind,uncurry] at hrun
    obtain ⟨dot1,hpush,hrun1⟩ := hpush
    have ht := ih (Usize.wrapping_add i 1#usize) (by omega) dot1 (by simpa only [hin] using hrun1)
    unfold weights.digit_dot_loop at ht ⊢
    rw [loop]
    simp only [weights.digit_dot_loop.body,hn,Bind.bind,bind_ok,uncurry,
      array_index_at digits i hil,array_index_at factors i hil,hpush]
    exact ht

/-- Four canonical pairs discharge both accumulator capacity and checked operands. -/
theorem weights_digit_dot_refines (digits factors : Array aspis_core.field.QM31 4#usize)
    (hd : ∀ j, CanonQM31 (arrayAt digits j)) (hf : ∀ j, CanonQM31 (arrayAt factors j)) :
    ∃ z, weights.digit_dot digits factors = .ok (.Ok z) ∧ CanonQM31 z ∧
      absQM31 z = ∑ j : Fin 4, absQM31 (arrayAt digits j) * absQM31 (arrayAt factors j) := by
  obtain ⟨s,z,hrun,hfinish,_,cz,ez⟩ := pairing_kdot_fin_refines (n := 4)
    (fun j => arrayAt digits j) (fun j => arrayAt factors j) hd hf (by omega)
  have hr : kDotRun ⟨⟨Array.repeat 4#usize 0#u64⟩,0#usize⟩
      (weightsKPairs digits factors 4 0) = .ok s := by
    rw [weightsKPairs_ofFn]
    simpa only [KbyKDot.new,canonical.Dot.new,bind_ok,Nat.zero_add,
      Fin.isLt,dif_pos,Fin.eta] using hrun
  have ht := weights_digit_loop_of_run digits factors 4 0#usize (by scalar_tac) _ s hr
  refine ⟨z,?_,cz,ez⟩
  simpa [weights.digit_dot,KbyKDot.new,canonical.Dot.new,hfinish] using ht

#print axioms weightsKPairs_ofFn
#print axioms weights_digit_loop_exact
#print axioms weights_digit_dot_exact
#print axioms weights_digit_loop_of_run
#print axioms weights_digit_dot_refines
end
end AspisRefine
