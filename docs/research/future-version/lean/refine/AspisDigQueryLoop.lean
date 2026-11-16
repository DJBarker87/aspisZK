import AspisDigQueryScan

set_option autoImplicit false
namespace AspisRefine.QueryScan
open Aeneas Aeneas.Std AspisX1
open AspisV8R19

theorem abs_accepted_length (s : S) (h : Invariant s) :
    (absScan s).accepted.length = s.accepted_len.val := by
  simp only [absScan, List.length_map, accepted_length s h]

/-- The pinned scanner loop has exactly the existing model's stop flag,
accepted-word order and draw count. Its private-state bounds are preserved. -/
theorem loop_refines (n : Nat) (ws : SamplerDivision.Words) (s : S) (i : Usize)
    (hi : i.val+n=8) (h : Invariant s) :
    ∃ (stop : Bool) (out : S),
      aspis_core.r0_transcript.QueryScan.scan_loop s ws i = .ok (stop,out) ∧
      Invariant out ∧
      (absScan out,stop) = Q22WordScan.scan (absScan s) ((ws.val.drop i.val).map UScalar.val) := by
  induction n generalizing s i with
  | zero =>
    have hi8 : i.val=8 := by omega
    have hn : ¬i <8#usize := by change ¬i.val<8; omega
    refine ⟨false,s,?_,h,?_⟩
    · rw [aspis_core.r0_transcript.QueryScan.scan_loop, loop]
      simp only [aspis_core.r0_transcript.QueryScan.scan_loop.body, if_neg hn, bind_ok]
    · have he : ws.val.drop 8=[] := List.drop_of_length_le (by simp)
      rw [hi8, he, List.map_nil, Q22WordScan.scan]
  | succ n ih =>
    have h8 : i.val<8 := by omega
    have hl : i.val<ws.val.length := by simpa using h8
    have hs := SamplerBounds.small_increment i (by omega)
    have hdrop := List.drop_eq_getElem_cons hl
    by_cases hstop : s.accepted_len.val=22 ∨ s.draws.val=64
    · have hsrc : s.accepted_len=22#usize ∨ s.draws=64#usize := by
        rcases hstop with hc|hd
        · exact Or.inl (UScalar.val_eq_imp _ _ hc)
        · exact Or.inr (UScalar.val_eq_imp _ _ hd)
      have hm : (absScan s).accepted.length=22 ∨ (absScan s).draws=64 := by
        rw [abs_accepted_length s h]
        exact hstop
      refine ⟨true,s,?_,h,?_⟩
      · rw [aspis_core.r0_transcript.QueryScan.scan_loop, loop]
        dsimp only
        rw [body_stop s ws i h8 hsrc]
        simp only [bind_ok]
      · rw [hdrop, List.map_cons, Q22WordScan.scan, if_pos hm]
    · have hc : s.accepted_len.val≠22 := fun he => hstop (Or.inl he)
      have hd : s.draws.val≠64 := fun he => hstop (Or.inr he)
      have hm : ¬ ((absScan s).accepted.length=22 ∨ (absScan s).draws=64) := by
        rw [abs_accepted_length s h]
        exact hstop
      let w := SamplerDecode.limb ws ⟨i.val,h8⟩
      obtain ⟨stop,out,he,hout,hmodel⟩ := ih (nextScan s w)
        (Usize.wrapping_add i 1#usize) (by rw [hs]; omega)
        (next_invariant s w h hc hd)
      refine ⟨stop,out,?_,hout,?_⟩
      · rw [aspis_core.r0_transcript.QueryScan.scan_loop, loop]
        dsimp only
        rw [body_next s ws i h8 h hc hd]
        simp only [bind_ok]
        exact he
      · rw [hdrop, List.map_cons, Q22WordScan.scan, if_neg hm]
        rw [next_abs s w h hc hd] at hmodel
        simpa only [hs, w, SamplerDecode.limb] using hmodel

def initial : S := ⟨Array.repeat 22#usize 0#u32, 0#usize, 0#usize⟩

theorem initial_invariant : Invariant initial := by
  constructor <;> decide

theorem initial_abs : absScan initial = ⟨[],0⟩ := rfl

theorem default_initial : aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default =
    .ok initial := by
  simp only [aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, core.default.DefaultU32, bind_ok]
  simp only [bind_tc_eq, bind_ok]
  rfl

/-- From the actual Default state, all scanner-loop state premises are discharged. -/
theorem initial_loop_refines (ws : SamplerDivision.Words) :
    ∃ (stop : Bool) (out : S),
      aspis_core.r0_transcript.QueryScan.scan_loop initial ws 0#usize = .ok (stop,out) ∧
      Invariant out ∧
      (absScan out,stop) = Q22WordScan.scan ⟨[],0⟩ (ws.val.map UScalar.val) := by
  obtain ⟨stop,out,he,hi,hm⟩ := loop_refines 8 ws initial 0#usize (by simp) initial_invariant
  refine ⟨stop,out,he,hi,?_⟩
  simpa only [initial_abs, show (0#usize).val=0 from rfl, List.drop_zero] using hm

def finishValue : core.result.Result (Array U32 22#usize) aspis_core.transcript.QuerySampleError →
    Option (Except Nat (List Nat))
  | .Ok a => some (.ok (a.val.map UScalar.val))
  | .Err (.DrawLimitExhausted count _) => some (.error count.val)
  | .Err _ => none

/-- Clean exhaustion and successful output, with exact accepted-word order. -/
theorem finish_refines (s : S) (h : Invariant s) :
    (do let r ← aspis_core.r0_transcript.QueryScan.finish s
        Result.ok (finishValue r)) = .ok (some (Q22WordScan.finish (absScan s))) := by
  have hl := abs_accepted_length s h
  by_cases hc : s.accepted_len=22#usize
  · have hv : s.accepted_len.val=22 := congrArg UScalar.val hc
    simp only [aspis_core.r0_transcript.QueryScan.finish, aspis_core.r0_transcript.QUERY_COUNT,
      if_pos hc, bind_tc_eq, bind_ok, finishValue, Q22WordScan.finish, hl, hv, ite_true]
    congr 2
    have ht : s.accepted.val.take 22=s.accepted.val := List.take_of_length_le (by simp)
    simp only [absScan, accepted, hv, ht]
  · have hv : s.accepted_len.val≠22 := fun he => hc (UScalar.val_eq_imp _ _ he)
    simp only [aspis_core.r0_transcript.QueryScan.finish, aspis_core.r0_transcript.QUERY_COUNT,
      if_neg hc, bind_tc_eq, bind_ok, finishValue, Q22WordScan.finish, hl, if_neg hv]

#print axioms initial_invariant
#print axioms initial_abs
#print axioms default_initial
#print axioms initial_loop_refines
#print axioms finish_refines

#print axioms abs_accepted_length
#print axioms loop_refines
end AspisRefine.QueryScan
