import GeometryCells

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

theorem slice_to_32 (sem : Slice U8) (len : 32 ≤ sem.val.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      sem { «end» := 32#usize } = Result.ok s ∧
      bytes s.val = slice (bytes sem.val) 0 32 := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, List.slice,
    len, bytes, slice]

theorem unwrap_32 {s : Slice U8} {arr : core.result.Result Block core.array.TryFromSliceError}
    {root : Block} (len : s.val.length = 32)
    (copy : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s = Result.ok arr)
    (un : core.result.Result.unwrap core.fmt.DebugTryFromSliceError arr = Result.ok root) :
    bytes root.val = bytes s.val := by
  simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, len] at copy
  subst arr
  simp [core.result.Result.unwrap] at un
  rw [← un]
  simp

theorem prep_roots {H : Bytes → Block} (h : SHA H)
    {pub : PairForestTerminalStatement24} {slices : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {g g' : BatchValues} {p : PreparedF5W24} {ks : List Bytes}
    (len : b.val.length = 65372)
    (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub slices b s g)
      (.Ok p, g') ks) :
    bytes (rootAt p 0).val = slice (bytes b.val) 16 32 ∧
    bytes (rootAt p 1).val = slice (bytes b.val) 73 32 := by
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [Observed.PreparedF5W24_from_proof_with_slices, semantic_start, size,
    ood_start, inactive_start, round0_start, folded_start, final_start, openings_start,
    Aeneas.Std.lift, returns_ok, semantic_end] at run
  obtain ⟨sem, es, run⟩ := (returns_local h).mp run
  obtain ⟨state, _, er, run, _⟩ := (returns_bind h).mp run
  rcases state with ⟨a, vals, last⟩ | err
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨v, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok, row27_start] at run
  obtain ⟨tail, _, run⟩ := (returns_local h).mp run
  obtain ⟨o, _, _, run, _⟩ := (returns_bind h).mp run
  rcases o with _ | ⟨z, seed⟩
  · simp [returns_pure] at run
  obtain ⟨s0, es0, run⟩ := (returns_local h).mp run
  obtain ⟨r1, er1, run⟩ := (returns_local h).mp run
  obtain ⟨a0, ea0, run⟩ := (returns_local h).mp run
  obtain ⟨s1, es1, run⟩ := (returns_local h).mp run
  obtain ⟨r2, er2, run⟩ := (returns_local h).mp run
  obtain ⟨a1, ea1, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨inactive, _, run⟩ := (returns_local h).mp run
  rcases inactive with _ | d
  · simp [returns_pure] at run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨q, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  cases q with
  | Err err =>
    simp only [returns_ok] at run
    obtain ⟨val, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok indices =>
    simp only [returns_ok] at run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨eq, _⟩ := returns_pure.mp run
    cases eq
    obtain ⟨sem', es', semLen, semEq⟩ := region b 16#usize 8040#usize 8024 (by decide) (by simp [len])
    rw [es, Result.ok.injEq] at es'
    subst sem'
    obtain ⟨s0', es0', bs0⟩ := slice_to_32 sem (by omega)
    rw [es0, Result.ok.injEq] at es0'
    subst s0'
    obtain ⟨s1', es1', bs1⟩ := leaf_slice sem 57#usize 89#usize (by decide) (by simp [semLen])
    rw [es1, Result.ok.injEq] at es1'
    subst s1'
    have l0 : s0.val.length = 32 := by
      have hlen := congrArg List.length bs0
      simp only [bytes_length, slice, List.length_take, List.length_drop, semLen] at hlen
      exact hlen
    have l1 : s1.val.length = 32 := by
      have hlen := congrArg List.length bs1
      simp only [bytes_length, slice, List.length_take, List.length_drop, semLen,
        UScalar.ofNatCore_val_eq] at hlen
      exact hlen
    have h0 := (unwrap_32 l0 er1 ea0).trans bs0
    have h1 := (unwrap_32 l1 er2 ea1).trans bs1
    rw [semEq] at h0 h1
    constructor
    · change bytes a0.val = slice (bytes b.val) 16 32
      rw [h0]
      simp [slice, List.drop_take, List.take_take]
    · change bytes a1.val = slice (bytes b.val) 73 32
      rw [h1]
      simp [slice, List.drop_take, List.drop_drop, List.take_take]

theorem wire_roots {H : Bytes → Block} (h : SHA H)
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    (src : Source H pub o b s ks r) : WireRoots b r := by
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨_, _, _, prep, _, _⟩ := src.phases
  obtain ⟨r0, r1⟩ := prep_roots h len prep
  exact ⟨r0, r1, folded_root src⟩

#print axioms slice_to_32
#print axioms unwrap_32
#print axioms prep_roots
#print axioms wire_roots
end
end V2.Refine.OnlineProof
