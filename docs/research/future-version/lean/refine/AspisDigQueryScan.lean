import AspisDigWords
import AspisV8R19.Q22WordScan

set_option autoImplicit false
namespace AspisRefine.QueryScan
open Aeneas Aeneas.Std AspisX1
abbrev S := aspis_core.r0_transcript.QueryScan

def accepted (s : S) : List U32 := s.accepted.val.take s.accepted_len.val

def absScan (s : S) : AspisV8R19.Q22WordScan.ScanState :=
  ⟨(accepted s).map UScalar.val, s.draws.val⟩

def Invariant (s : S) : Prop := s.accepted_len.val ≤ 22 ∧ s.draws.val ≤ 64

theorem contains (xs : List U32) (x : U32) :
    List.anyM (core.cmp.PartialEqU32.eq x) xs = .ok (decide (x ∈ xs)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases he : x=y
    all_goals simp [List.anyM, he, ih] <;> rfl

theorem slice_contains (s : Slice U32) (x : U32) :
    core.slice.Slice.contains core.cmp.PartialEqU32 s x = .ok (decide (x ∈ s.val)) :=
  contains s.val x

theorem accepted_length (s : S) (h : Invariant s) : (accepted s).length=s.accepted_len.val := by
  simp only [accepted, List.length_take, Array.property]
  exact Nat.min_eq_left h.1

theorem accepted_prefix (s : S) (h : Invariant s) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) s.accepted
      { «end» := s.accepted_len } =
    .ok (Slice.from (accepted s) (by
      rw [accepted_length s h]
      have hh := s.accepted_len.hBounds
      scalar_tac)) := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  have hg : s.accepted_len ≤ s.accepted.to_slice.length := by
    simpa only [Slice.length, Array.to_slice, Slice.from_val, Array.property, show (22#usize).val=22 from rfl] using h.1
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index, if_pos hg]
  congr 1
  apply Slice.ext
  simp [accepted, Array.to_slice, List.slice]

theorem val_mem (xs : List U32) (x : U32) : x.val ∈ xs.map UScalar.val ↔ x ∈ xs := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have heq : y=x := UScalar.val_eq_imp _ _ he
    exact heq ▸ hy
  · exact fun h => List.mem_map.mpr ⟨x,h,rfl⟩

theorem take_set_push (xs : List U32) (i : Nat) (hi : i<xs.length) (w : U32) :
    (xs.set i w).take (i+1) = xs.take i ++ [w] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi)]
  rw [List.getElem_set_self]
  rw [List.take_set, List.set_eq_of_length_le (by simp)]

def nextScan (s : S) (w : U32) : S :=
  if w ∈ accepted s then
    {s with draws := Usize.wrapping_add s.draws 1#usize}
  else
    {accepted := Array.from (s.accepted.val.set s.accepted_len.val w) (by simp),
      accepted_len := Usize.wrapping_add s.accepted_len 1#usize,
      draws := Usize.wrapping_add s.draws 1#usize}

theorem next_invariant (s : S) (w : U32) (h : Invariant s)
    (hc : s.accepted_len.val ≠ 22) (hd : s.draws.val ≠ 64) : Invariant (nextScan s w) := by
  have hlen := h.1
  have hdraw := h.2
  have hc' := SamplerBounds.small_increment s.accepted_len (by omega)
  have hd' := SamplerBounds.small_increment s.draws (by omega)
  unfold nextScan Invariant
  split <;> simp only [hc',hd'] <;> omega

theorem next_abs (s : S) (w : U32) (h : Invariant s)
    (hc : s.accepted_len.val ≠ 22) (hd : s.draws.val ≠ 64) :
    absScan (nextScan s w) =
      ⟨AspisV8R19.Q22WordScan.keep (absScan s).accepted w.val, (absScan s).draws+1⟩ := by
  have hlen := h.1
  have hdraw := h.2
  have hc' := SamplerBounds.small_increment s.accepted_len (by omega)
  have hd' := SamplerBounds.small_increment s.draws (by omega)
  by_cases hw : w ∈ accepted s
  · have hm : w.val ∈ (accepted s).map UScalar.val := (val_mem _ _).mpr hw
    rw [nextScan, if_pos hw]
    simp only [absScan]
    rw [AspisV8R19.Q22WordScan.keep, if_pos hm]
    simp only [accepted, hd']
  · have hm : w.val ∉ (accepted s).map UScalar.val := fun h => hw ((val_mem _ _).mp h)
    rw [nextScan, if_neg hw]
    simp only [absScan]
    rw [AspisV8R19.Q22WordScan.keep, if_neg hm]
    simp only [accepted, Array.from_val, hc',hd']
    have hi : s.accepted_len.val < s.accepted.val.length := by
      have hl := s.accepted.property
      change s.accepted.val.length=22 at hl
      omega
    rw [take_set_push _ _ hi, List.map_append, List.map_cons, List.map_nil]

theorem body_next (s : S) (ws : SamplerDivision.Words) (i : Usize) (hi : i.val<8)
    (h : Invariant s) (hc : s.accepted_len.val ≠22) (hd : s.draws.val ≠64) :
    aspis_core.r0_transcript.QueryScan.scan_loop.body ws s i =
      .ok (.cont (nextScan s (SamplerDecode.limb ws ⟨i.val,hi⟩), Usize.wrapping_add i 1#usize)) := by
  have hg : i < 8#usize := hi
  have hc' : s.accepted_len ≠22#usize := fun he => hc (congrArg UScalar.val he)
  have hd' : s.draws ≠64#usize := fun he => hd (congrArg UScalar.val he)
  have hlen := h.1
  have hdraw := h.2
  have hl : s.accepted_len.val < s.accepted.val.length := by
    have hh := s.accepted.property
    change s.accepted.val.length=22 at hh
    omega
  simp only [aspis_core.r0_transcript.QueryScan.scan_loop.body, if_pos hg,
    SamplerDecode.index8 ws i hi, bind_ok, aspis_core.r0_transcript.QUERY_COUNT,
    aspis_core.r0_transcript.QUERY_MAX_DRAWS, if_neg hc', if_neg hd',lift,
    accepted_prefix s h, slice_contains, Slice.from_val]
  by_cases hw : SamplerDecode.limb ws ⟨i.val,hi⟩ ∈ accepted s
  · simp only [hw, decide_true, ite_true, bind_ok, nextScan, if_pos hw]
    rfl
  · simp only [hw, decide_false, Bool.false_eq_true, ite_false, bind_ok,
      Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
      nextScan, if_neg hw, lift]
    rfl

theorem body_stop (s : S) (ws : SamplerDivision.Words) (i : Usize) (hi : i.val<8)
    (hstop : s.accepted_len=22#usize ∨ s.draws=64#usize) :
    aspis_core.r0_transcript.QueryScan.scan_loop.body ws s i = .ok (.done (true,s)) := by
  have hg : i <8#usize := hi
  simp only [aspis_core.r0_transcript.QueryScan.scan_loop.body, if_pos hg,
    SamplerDecode.index8 ws i hi, bind_ok, aspis_core.r0_transcript.QUERY_COUNT,
    aspis_core.r0_transcript.QUERY_MAX_DRAWS]
  rcases hstop with h|h
  · rw [if_pos h]
  · by_cases hc : s.accepted_len=22#usize
    · rw [if_pos hc]
    · rw [if_neg hc, if_pos h]

#print axioms body_next
#print axioms body_stop

#print axioms val_mem
#print axioms take_set_push
#print axioms next_invariant
#print axioms next_abs

#print axioms contains
#print axioms slice_contains
#print axioms accepted_length
#print axioms accepted_prefix
end AspisRefine.QueryScan
