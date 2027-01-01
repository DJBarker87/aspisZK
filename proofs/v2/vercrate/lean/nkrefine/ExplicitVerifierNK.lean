import nkrefine.VerifierCopyNK
import nkrefine.Pin9VerifierScan
import nkrefine.FoldpinVerifyHelpers
import fwd8.TopForward8
import nkmodel.BookNK

/-!
# V2-PIN-8 Wire Relabelling (`Pin8Wire`) and Explicit Verifier Model (`ExplicitVerifierNK`)

Defines:
1. **`Pin8Wire`**: exact involutive header bijection swapping the 74-byte V2-PIN-8 initial
   header (`"v2-f5h-a2t-gaff-b21-q21-nk1"`) with the 74-byte V2-PIN-5/7 model header
   (`"v2-f5h-a2t-gaff-b21-q21-fg5"`) on 2,143-byte initial transcript keys, leaving every
   non-initial transcript, reseed, Merkle leaf, and Merkle branch key unchanged.
2. **`ExplicitNK` / `ObservedNK`**: explicit `Program` and `Plan` models for the 4 top-level
   functions of `AspisV2Pin8` (`read_state_f5_with_slices`, `PreparedF5W24.from_proof_with_slices`,
   `final_sumcheck_checks_f5`, `verify_unobserved_with_slices`), reusing every unchanged
   sub-program verbatim from `V2.Refine.Explicit` via `VerifierLeafNK`.
3. **Exact erasure (`back_verify_unobserved_with_slices_nk`)** and operational equivalence
   (`verifier_execution_nk`) directly on `AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices`.
-/

namespace V2.NKRefine.Pin8Wire

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open Aeneas Aeneas.Std V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8 V2.NKRefine.VerifierBlocks
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

/-- The 42-byte fixed wire prefix `"UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2"`. -/
def wirePrefixBytes : Bytes :=
  [85, 78, 80, 82, 79, 86, 69, 68, 58, 82, 49, 58, 80, 82, 73, 86, 65, 84, 69, 45, 83,
   65, 76, 84, 69, 68, 58, 83, 69, 77, 65, 78, 84, 73, 67, 58, 70, 69, 69, 58, 86, 50]

/-- The 5-byte fixed wire suffix `[0, 245, 7, 0, 0]` (`0u8 || 2037u32.to_le_bytes()`). -/
def wireSuffixBytes : Bytes := [0, 245, 7, 0, 0]

/-- The 74-byte V2-PIN-8 initial transcript header (`"...-b21-q21-nk1"`). -/
def pin8Header : Bytes := wirePrefixBytes ++ pin8DomainTagBytes ++ wireSuffixBytes

theorem pin8Header_length : pin8Header.length = 74 := by decide
theorem header_length_74 : header.length = 74 := Pin3Wire.header_length

theorem pin8Header_ne_header : pin8Header ≠ header := by
  intro h
  have h66 := congrArg (fun l => l[66]?) h
  have h1 : pin8Header[66]? = some 110 := by decide
  have h2 : header[66]? = some 102 := by
    change ("UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg5".toUTF8.data.toList ++ [0, 245, 7, 0, 0])[66]? = some 102
    decide
  rw [h1, h2] at h66; cases h66

/-- Exact involutive bijection on `Bytes` swapping the 74-byte V2-PIN-8 initial header
with `P5.Grammar.header` on 2,143-byte initial transcript keys (`74 + 2037 + 32 = 2143`),
and acting as the identity on all other byte strings. -/
def swapHeader8 (k : Bytes) : Bytes :=
  if k.length = 2143 ∧ k.take 74 = pin8Header then header ++ k.drop 74
  else if k.length = 2143 ∧ k.take 74 = header then pin8Header ++ k.drop 74
  else k

theorem swapHeader8_length (k : Bytes) : (swapHeader8 k).length = k.length := by
  unfold swapHeader8
  split_ifs with h1 h2
  · simp [List.length_append, header_length_74, List.length_drop, h1.1]
  · simp [List.length_append, pin8Header_length, List.length_drop, h2.1]
  · rfl

theorem swapHeader8_involutive (k : Bytes) : swapHeader8 (swapHeader8 k) = k := by
  by_cases h1 : k.length = 2143 ∧ k.take 74 = pin8Header
  · have hs1 : swapHeader8 k = header ++ k.drop 74 := by unfold swapHeader8; rw [ite_eq_left h1]
    rw [hs1]; unfold swapHeader8
    have hlen : (header ++ k.drop 74).length = 2143 := by
      simp [List.length_append, header_length_74, List.length_drop, h1.1]
    have htake : (header ++ k.drop 74).take 74 = header := by
      rw [List.take_append_of_le_length (by rw [header_length_74]),
        List.take_of_length_le (by rw [header_length_74])]
    have hdrop : (header ++ k.drop 74).drop 74 = k.drop 74 := by
      rw [List.drop_append_of_le_length (by rw [header_length_74]),
        List.drop_of_length_le (by rw [header_length_74]), List.nil_append]
    rw [ite_eq_right (fun h => pin8Header_ne_header (htake.symm.trans h.2).symm),
      ite_eq_left ⟨hlen, htake⟩, hdrop, ← h1.2, List.take_append_drop]
  · by_cases h2 : k.length = 2143 ∧ k.take 74 = header
    · have hs1 : swapHeader8 k = pin8Header ++ k.drop 74 := by
        unfold swapHeader8; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hs1]; unfold swapHeader8
      have hlen : (pin8Header ++ k.drop 74).length = 2143 := by
        simp [List.length_append, pin8Header_length, List.length_drop, h2.1]
      have htake : (pin8Header ++ k.drop 74).take 74 = pin8Header := by
        rw [List.take_append_of_le_length (by rw [pin8Header_length]),
          List.take_of_length_le (by rw [pin8Header_length])]
      have hdrop : (pin8Header ++ k.drop 74).drop 74 = k.drop 74 := by
        rw [List.drop_append_of_le_length (by rw [pin8Header_length]),
          List.drop_of_length_le (by rw [pin8Header_length]), List.nil_append]
      rw [ite_eq_left ⟨hlen, htake⟩, hdrop, ← h2.2, List.take_append_drop]
    · have hs1 : swapHeader8 k = k := by unfold swapHeader8; rw [ite_eq_right h1, ite_eq_right h2]
      rw [hs1, hs1]

theorem swapHeader8_injective : Function.Injective swapHeader8 :=
  Function.Involutive.injective swapHeader8_involutive

theorem swapHeader8_of_len_ne {k : Bytes} (hlen : k.length ≠ 2143) : swapHeader8 k = k := by
  unfold swapHeader8
  simp [hlen]

theorem swapHeader8_pin8Initial (pub root : Bytes) (hp : pub.length = 2037) (hr : root.length = 32) :
    swapHeader8 (pin8Header ++ pub ++ root) = header ++ pub ++ root := by
  unfold swapHeader8
  have hlen : (pin8Header ++ pub ++ root).length = 2143 := by
    simp [List.length_append, pin8Header_length, hp, hr]
  have htake : (pin8Header ++ pub ++ root).take 74 = pin8Header := by
    rw [List.append_assoc, List.take_append_of_le_length (by rw [pin8Header_length]),
      List.take_of_length_le (by rw [pin8Header_length])]
  have hdrop : (pin8Header ++ pub ++ root).drop 74 = pub ++ root := by
    rw [List.append_assoc, List.drop_append_of_le_length (by rw [pin8Header_length]),
      List.drop_of_length_le (by rw [pin8Header_length]), List.nil_append]
  rw [ite_eq_left ⟨hlen, htake⟩, hdrop, ← List.append_assoc]

/-- Relabelled byte-oracle trace under `swapHeader8`. -/
def mapTrace8 (t : Exchange.Trace) : Exchange.Trace :=
  t.map fun p => (swapHeader8 p.1, p.2)

/-- Relabelled oracle `H ∘ swapHeader8`. -/
def pin8H (H : Bytes → Block) : Bytes → Block :=
  fun k => H (swapHeader8 k)

/-- Relabelled request key list `ks.map swapHeader8`. -/
def pin8Ks (ks : List Bytes) : List Bytes :=
  ks.map swapHeader8

/-- Relabelled adaptive user `u'` matching `mapTrace8` on `Exchange.byteRun`. -/
def swapUser8 (u : Exchange.User) : Exchange.User :=
  fun n t => swapHeader8 (u n (mapTrace8 t))

theorem mapTrace8_involutive (t : Exchange.Trace) : mapTrace8 (mapTrace8 t) = t := by
  unfold mapTrace8
  rw [List.map_map]
  conv_rhs => rw [← List.map_id t]
  apply List.map_congr_left
  intro p _
  simp [Function.comp, swapHeader8_involutive]

theorem mapTrace8_length (t : Exchange.Trace) : (mapTrace8 t).length = t.length :=
  List.length_map _

theorem mapTrace8_lookup (t : Exchange.Trace) (k : Bytes) :
    (mapTrace8 t).lookup (swapHeader8 k) = t.lookup k := by
  induction t with
  | nil => rfl
  | cons p tl ih =>
    unfold mapTrace8 at ih ⊢
    simp only [List.map_cons, List.lookup]
    by_cases he : p.1 = k
    · subst he; simp
    · have hne : swapHeader8 p.1 ≠ swapHeader8 k := fun h => he (swapHeader8_injective h)
      have hb1 : (swapHeader8 k == swapHeader8 p.1) = false := beq_eq_false_iff_ne.mpr hne.symm
      have hb2 : (k == p.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
      rw [hb1, hb2]; exact ih

theorem mapTrace8_byteRun (u : Exchange.User) (n : ℕ) (t : Exchange.Trace) (y : Exchange.Words n) :
    mapTrace8 (Exchange.byteRun u n t y) = Exchange.byteRun (swapUser8 u) n (mapTrace8 t) y := by
  induction n generalizing t with
  | zero => rfl
  | succ m ih =>
    simp only [Exchange.byteRun]
    rw [ih]
    congr 1
    simp only [swapUser8]
    rw [mapTrace8_involutive, mapTrace8_lookup]
    rfl

theorem traceContains_mapTrace8 {t : Exchange.Trace} {H : Bytes → Block} {ks : List Bytes}
    (h : TraceContains t (value ∘ H) ks) :
    TraceContains (mapTrace8 t) (value ∘ pin8H H) (pin8Ks ks) := by
  intro k hk
  obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
  exact List.mem_map.mpr ⟨(k0, value (H k0)), h k0 hk0, by
    simp [Function.comp, pin8H, swapHeader8_involutive]⟩

theorem mapTrace8_history (H : Bytes → Block) (ks : List Bytes) :
    mapTrace8 (Refine.history H ks) = Refine.history (pin8H H) (pin8Ks ks) := by
  have h1 : ∀ l : List Bytes,
      (l.map (Refine.event H)).map (fun p => (swapHeader8 p.1, p.2)) =
      (l.map swapHeader8).map (Refine.event (pin8H H)) := by
    intro l
    induction l with
    | nil => rfl
    | cons k tl ih =>
      simp only [List.map_cons, Refine.event, pin8H, swapHeader8_involutive, ih]
  unfold mapTrace8 Refine.history pin8Ks
  conv_rhs => rw [← List.map_reverse]
  exact h1 ks.reverse

theorem pin8H_of_len_ne (H : Bytes → Block) {k : Bytes} (hlen : k.length ≠ 2143) :
    pin8H H k = H k := by
  simp [pin8H, swapHeader8_of_len_ne hlen]

theorem pin8H_suffix (H : Bytes → Block) (d : Block) (tag : UInt8) :
    pin8H H (suffix d tag) = H (suffix d tag) :=
  pin8H_of_len_ne H (by
    unfold suffix
    have hd : (octets (value d)).length = 32 := List.length_ofFn
    simp [List.length_append, hd])

theorem pin8H_ordinaryCoin (H : Bytes → Block) (d : Block) :
    ordinaryCoin (pin8H H) d = ordinaryCoin H d := by
  unfold ordinaryCoin; rw [pin8H_suffix]

theorem pin8H_drawKey (H : Bytes → Block) (d : Block) (n : UInt8) :
    pin8H H (drawKey d n) = H (drawKey d n) :=
  pin8H_of_len_ne H (by
    unfold drawKey
    have hd : (octets (value d)).length = 32 := List.length_ofFn
    simp [List.length_append, hd])

theorem pin8H_parameter (H : Bytes → Block) (d : Block) (k : U8) (j : ℕ) :
    parameter (pin8H H) d k j = parameter H d k j := by
  unfold parameter
  have hne : (attemptKey d k j).length ≠ 2143 := by
    unfold attemptKey
    have hd : (octets (value d)).length = 32 := List.length_ofFn
    simp [List.length_append, hd]
  rw [pin8H_of_len_ne H hne]

theorem pin8H_first {H : Bytes → Block} {d : Block} {k : U8} {start : ℕ} {c : U8}
    {u : AspisV2.aspis_core.field.quintic.QuinticCirclePoint} (h : First H d k start c u) :
    First (pin8H H) d k start c u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro j hj1 hj2; simpa only [pin8H_parameter] using h3 j hj1 hj2
  · simpa only [pin8H_parameter] using h4
  · simpa only [pin8H_parameter] using h5

theorem pin8H_affineKey (H : Bytes → Block) (d : Block) (i : ℕ) (b : UInt8) :
    pin8H H (affineKey d i b) = H (affineKey d i b) :=
  pin8H_of_len_ne H (by
    unfold affineKey
    have hd : (octets (value d)).length = 32 := List.length_ofFn
    simp [List.length_append, hd])

theorem pin8H_weight (H : Bytes → Block) (d : Block) (i : ℕ) :
    Refine.weight (pin8H H) d i = Refine.weight H d i := by
  unfold Refine.weight
  simp only [pin8H_affineKey]

theorem pin8H_batchPrefix {H : Bytes → Block} {d : Block} {out : Batch} {n : ℕ}
    (h : BatchPrefix H d out n) : BatchPrefix (pin8H H) d out n := by
  intro j hj
  simpa only [pin8H_weight] using h j hj

end
end V2.NKRefine.Pin8Wire

namespace V2.NKRefine.ObservedNK

open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error
open V2.Refine V2.Refine.Observed
open V2.NKRefine.VerifierLeaf
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-! ## Section 1: Observed `Plan` models for the 4 top-level `AspisV2Pin8` verifier functions -/

def plan_read_state_nk
  
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
  (sem_prefix : Slice Std.U8) (hash : SolanaDigest) :
  Plan (core.result.Result ((Array aspis_core.field.quintic.Quintic 10#usize)
    × (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
    32#usize)) aspis_r1_cost_probe.verifier.Error)
  := do
  let i := Slice.len sem_prefix
  let i1 ← aspis_r1_cost_probe.f5w24_format.SEMANTIC_PREFIX_BYTES
  if i != i1
  then pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Semantic)
  else
    let root ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) sem_prefix
        { «end» := 32#usize }
    match slices with
    | none =>
      let r ←
        aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes
          «public»
      let r1 ←
        core.result.Result.map_err
          (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
          sha) r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
        let i2 := alloc.vec.Vec.len val
        let i3 ← lift (UScalar.cast .U32 i2)
        let a ← lift (core.num.U32.to_le_bytes i3)
        let s1 ← lift (Array.to_slice a)
        let s2 := alloc.vec.Vec.deref val
        let s3 ←
          lift (Array.to_slice
            (Array.make 6#usize [
              aspis_r1_cost_probe.r1_wire.DOMAIN,
              AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG, s, s1, s2, root
              ]))
        let state ← askDigest hash s3
        let wide := Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO
        let alpha :=
          Array.repeat 10#usize aspis_core.field.quintic.Quintic.ZERO
        let (r2, wide1, alpha1) ←
          Observed.read_rows
             sem_prefix hash state wide alpha
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let («at», state1, running) := val1
          let tail ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
              sem_prefix { start := «at» }
          let r3 ←
            aspis_r1_cost_probe.f5w24_format.parse_record_f5 27#u8 tail
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let i4 ←
              lift (Std.Usize.wrapping_mul 4#usize
                aspis_r1_cost_probe.f5w24_format.COLS)
            let r4 ← aspis_r1_cost_probe.f5w24_verify.decode_f_slice val2 i4
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let i5 ←
                lift (Std.Usize.wrapping_mul 3#usize
                  aspis_r1_cost_probe.f5w24_format.COLS)
              let s4 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice
                  aspis_core.field.quintic.Quintic) val3 { «end» := i5 }
              let (s5, _) ← core.slice.Slice.as_chunks 30#usize s4
              let r5 ← core.array.TryFromSharedArraySlice.try_from 3#usize s5
              let r6 ←
                core.result.Result.map_err
                  (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                  sha) r5 ()
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r7 ←
                  AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24
                    «public» val4 alpha1 wide1
                let r8 ←
                  core.result.Result.map_err
                    (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError
                    sha) r7 ()
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let i6 ←
                    lift (Std.Usize.wrapping_mul 3#usize
                      aspis_r1_cost_probe.f5w24_format.COLS)
                  let i7 ← lift (Std.Usize.wrapping_add i6 29#usize)
                  let mask ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      aspis_core.field.quintic.Quintic) val3 i7
                  let q ← Array.index_usize wide1 11#usize
                  let q1 ← aspis_core.field.quintic.Quintic.mul q val5
                  let q2 ← aspis_core.field.quintic.Quintic.add mask q1
                  let b ←
                    core.cmp.PartialEq.ne.trait_default
                      aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
                      running q2
                  if b
                  then
                    pure (core.result.Result.Err
                      aspis_r1_cost_probe.verifier.Error.Semantic)
                  else pure (core.result.Result.Ok (alpha1, val3, state1))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                    (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                    Std.U8 32#usize)) (core.convert.FromSame
                    aspis_r1_cost_probe.verifier.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                  (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                  Std.U8 32#usize)) (core.convert.FromSame
                  aspis_r1_cost_probe.verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                Std.U8 32#usize)) (core.convert.FromSame
                aspis_r1_cost_probe.verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((Array aspis_core.field.quintic.Quintic 10#usize) ×
              (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
              32#usize)) (core.convert.FromSame
              aspis_r1_cost_probe.verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ((Array aspis_core.field.quintic.Quintic 10#usize) ×
            (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
            32#usize)) (core.convert.FromSame
            aspis_r1_cost_probe.verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ((Array aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec
          aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize))
          (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
    | some cps =>
      let i2 := Slice.len cps.pay_bytes
      let i3 ← lift (Std.Usize.wrapping_add 8#usize i2)
      let i4 ← lift (Std.Usize.wrapping_add i3 1#usize)
      let i5 ← lift (Std.Usize.wrapping_add i4 8#usize)
      let i6 ← lift (Std.Usize.wrapping_add i5 8#usize)
      let i7 := Slice.len cps.live_tree_bytes
      let i8 ← lift (Std.Usize.wrapping_add i6 i7)
      let i9 := Slice.len cps.afterstate_bytes
      let i10 ← lift (Std.Usize.wrapping_add i8 i9)
      let total_len ← lift (UScalar.cast .U32 i10)
      let hdr := Array.repeat 96#usize 0#u8
      let i11 := Slice.len aspis_r1_cost_probe.r1_wire.DOMAIN
      let i12 ← lift (Std.Usize.wrapping_add 0#usize i11)
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr
          { start := 0#usize, «end» := i12 }
      let s1 ←
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s
          aspis_r1_cost_probe.r1_wire.DOMAIN
      let i13 := Slice.len aspis_r1_cost_probe.r1_wire.DOMAIN
      let hlen ← lift (Std.Usize.wrapping_add 0#usize i13)
      let hdr1 := index_mut_back s1
      let i14 := Slice.len AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG
      let i15 ← lift (Std.Usize.wrapping_add hlen i14)
      let (s2, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr1
          { start := hlen, «end» := i15 }
      let s3 ←
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s2
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG
      let i16 := Slice.len AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG
      let hlen1 ← lift (Std.Usize.wrapping_add hlen i16)
      let hdr2 := index_mut_back1 s3
      let hdr3 ← Array.update hdr2 hlen1 0#u8
      let hlen2 ← lift (Std.Usize.wrapping_add hlen1 1#usize)
      let i17 ← lift (Std.Usize.wrapping_add hlen2 4#usize)
      let (s4, index_mut_back2) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr3
          { start := hlen2, «end» := i17 }
      let a ← lift (core.num.U32.to_le_bytes total_len)
      let s5 ← lift (Array.to_slice a)
      let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
      let hlen3 ← lift (Std.Usize.wrapping_add hlen2 4#usize)
      let hdr4 := index_mut_back2 s6
      let i18 ← lift (Std.Usize.wrapping_add hlen3 8#usize)
      let (s7, index_mut_back3) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr4
          { start := hlen3, «end» := i18 }
      let s8 ←
        lift (Array.to_slice
          (Array.make 8#usize [
            65#u8, 83#u8, 70#u8, 50#u8, 52#u8, 86#u8, 48#u8, 49#u8
            ]))
      let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
      let hlen4 ← lift (Std.Usize.wrapping_add hlen3 8#usize)
      let «meta» := Array.repeat 17#usize 0#u8
      let meta1 ←
        Array.update «meta» 0#usize «public».transition.output_lane
      let (s10, index_mut_back4) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) meta1
          { start := 1#usize, «end» := 9#usize }
      let a1 ←
        lift (core.num.U64.to_le_bytes
          «public».transition.checkpoint_sequence)
      let s11 ← lift (Array.to_slice a1)
      let s12 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s10 s11
      let meta2 := index_mut_back4 s12
      let (s13, index_mut_back5) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) meta2
          { start := 9#usize, «end» := 17#usize }
      let a2 ←
        lift (core.num.U64.to_le_bytes
          «public».transition.live_snapshot.sequence)
      let s14 ← lift (Array.to_slice a2)
      let s15 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s13 s14
      let hdr5 := index_mut_back3 s9
      let s16 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hdr5
          { «end» := hlen4 }
      let meta3 := index_mut_back5 s15
      let s17 ← lift (Array.to_slice meta3)
      let s18 ←
        lift (Array.to_slice
          (Array.make 6#usize [
            s16, cps.pay_bytes, s17, cps.live_tree_bytes, cps.afterstate_bytes,
            root
            ]))
      let state ← askDigest hash s18
      let wide := Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO
      let alpha := Array.repeat 10#usize aspis_core.field.quintic.Quintic.ZERO
      let (r, wide1, alpha1) ←
        Observed.read_rows 
          sem_prefix hash state wide alpha
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let («at», state1, running) := val
        let tail ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sem_prefix
            { start := «at» }
        let r1 ← aspis_r1_cost_probe.f5w24_format.parse_record_f5 27#u8 tail
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i19 ←
            lift (Std.Usize.wrapping_mul 4#usize
              aspis_r1_cost_probe.f5w24_format.COLS)
          let r2 ← aspis_r1_cost_probe.f5w24_verify.decode_f_slice val1 i19
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let i20 ←
              lift (Std.Usize.wrapping_mul 3#usize
                aspis_r1_cost_probe.f5w24_format.COLS)
            let s19 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                aspis_core.field.quintic.Quintic) val2 { «end» := i20 }
            let (s20, _) ← core.slice.Slice.as_chunks 30#usize s19
            let r3 ← core.array.TryFromSharedArraySlice.try_from 3#usize s20
            let r4 ←
              core.result.Result.map_err
                (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                sha) r3 ()
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r5 ←
                AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24
                  «public» val3 alpha1 wide1
              let r6 ←
                core.result.Result.map_err
                  (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError
                  sha) r5 ()
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let i21 ←
                  lift (Std.Usize.wrapping_mul 3#usize
                    aspis_r1_cost_probe.f5w24_format.COLS)
                let i22 ← lift (Std.Usize.wrapping_add i21 29#usize)
                let mask ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    aspis_core.field.quintic.Quintic) val2 i22
                let q ← Array.index_usize wide1 11#usize
                let q1 ← aspis_core.field.quintic.Quintic.mul q val4
                let q2 ← aspis_core.field.quintic.Quintic.add mask q1
                let b ←
                  core.cmp.PartialEq.ne.trait_default
                    aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
                    running q2
                if b
                then
                  pure (core.result.Result.Err
                    aspis_r1_cost_probe.verifier.Error.Semantic)
                else pure (core.result.Result.Ok (alpha1, val2, state1))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                  (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                  Std.U8 32#usize)) (core.convert.FromSame
                  aspis_r1_cost_probe.verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                Std.U8 32#usize)) (core.convert.FromSame
                aspis_r1_cost_probe.verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((Array aspis_core.field.quintic.Quintic 10#usize) ×
              (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
              32#usize)) (core.convert.FromSame
              aspis_r1_cost_probe.verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ((Array aspis_core.field.quintic.Quintic 10#usize) ×
            (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
            32#usize)) (core.convert.FromSame
            aspis_r1_cost_probe.verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ((Array aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec
          aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize))
          (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual


def plan_final_nk
  
  (p : aspis_r1_cost_probe.f5w24_verify.PreparedF5W24)
  (final_message : Slice Std.U8) (claim : aspis_core.field.decic.Decic)
  (rhs2 : aspis_core.field.decic.Decic)
  (geo : aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
  (certificate : Slice Std.U8) (hash : SolanaDigest)
  (powers : Array aspis_core.field.quintic.Quintic 21#usize) :
  Plan (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  let t ←
    Observed.TranscriptF5_resume
       hash p.state
  let a ← aspis_r1_cost_probe.f5w24_one_tx.claims_bytes_g claim rhs2
  let s ← lift (Array.to_slice a)
  let (lambda, t1) ←
    Observed.TranscriptF5_scalar_f
       t
      aspis_r1_cost_probe.f5w24_one_tx.ROW_CLAIMS s false
  let d ← aspis_core.field.decic.Decic.mul_f rhs2 lambda
  let d1 ← aspis_core.field.decic.Decic.add claim d
  let (r, _) ←
    Observed.final_rounds_g
       t1 certificate d1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (current, r1) := val
    let r2 ← aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 r1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (eq_buf, digits) := val1
      let s1 ← alloc.vec.Vec.as_slice alloc.alloc.Global eq_buf
      let r3 ← core.array.TryFromSharedArraySlice.try_from 64#usize s1
      let r4 ←
        core.result.Result.map_err
          (aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
          sha) r3 ()
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let f_at ←
          aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g final_message
            val2
        let r5 ←
          aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new p.point_alpha
            p.z
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let w_at ←
            AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g val3
              p.alpha p.kappa r1 val2 digits
          let q_at ←
            aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5 geo r1
              digits powers
          let q ← aspis_core.field.quintic.Quintic.mul q_at lambda
          let combined ← aspis_core.field.decic.Decic.add_f w_at q
          let d2 ← aspis_core.field.decic.Decic.mul f_at combined
          let b ←
            core.cmp.PartialEq.ne.trait_default
              aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic d2
              current
          if b
          then
            pure (core.result.Result.Err
              aspis_r1_cost_probe.verifier.Error.Relation)
          else pure (core.result.Result.Ok ())
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual


def plan_prep_nk
  
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
  (proof : Slice Std.U8) (hash : SolanaDigest)
  (g : Array aspis_core.field.decic.Decic 30#usize) :
  Plan ((core.result.Result aspis_r1_cost_probe.f5w24_verify.PreparedF5W24
    aspis_r1_cost_probe.verifier.Error) × (Array aspis_core.field.decic.Decic
    30#usize))
  := do
  let i ← aspis_r1_cost_probe.f5w24_format.OFF_SEMANTIC
  let i1 ← aspis_r1_cost_probe.f5w24_format.SEMANTIC_PREFIX_BYTES
  let i2 ← lift (Std.Usize.wrapping_add i i1)
  let sem_prefix ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) proof { start := i, «end» := i2 }
  let r ←
    plan_read_state_nk
       «public» slices sem_prefix hash
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (point, values, state) := val
    let i3 ←
      lift (Std.Usize.wrapping_mul 4#usize
        aspis_r1_cost_probe.f5w24_format.COLS)
    let i4 ←
      lift (Std.Usize.wrapping_mul i3 aspis_r1_cost_probe.f5w24_format.F_BYTES)
    let r27_len ← lift (Std.Usize.wrapping_add 5#usize i4)
    let i5 ← lift (Std.Usize.wrapping_sub i1 r27_len)
    let r27 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sem_prefix
        { start := i5 }
    let o ←
      Observed.sample_ood_f_simul
         state r27 hash
    match o with
    | none =>
      pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Semantic,
        g)
    | some v =>
      let (z, state1) := v
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) sem_prefix
          { «end» := 32#usize }
      let r1 ←
        core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s
      let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r1
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) sem_prefix
          { start := 57#usize, «end» := 89#usize }
      let r2 ←
        core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8
          s1
      let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r2
      let i6 ← aspis_r1_cost_probe.f5w24_format.OFF_OOD
      let i7 ← aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE
      let ood_bytes ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
          { start := i6, «end» := i7 }
      let i8 ← aspis_r1_cost_probe.f5w24_format.OFF_ROUND0
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
          { start := i7, «end» := i8 }
      let o1 ← aspis_core.field.decic.Decic.from_le_bytes s2
      match o1 with
      | none =>
        pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse, g)
      | some v1 =>
        let i9 ← aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT
        let round0 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
            { start := i8, «end» := i9 }
        let i10 ← aspis_r1_cost_probe.f5w24_format.OFF_FINAL
        let folded_and_r1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
            { start := i9, «end» := i10 }
        let i11 ← aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS
        let final_message ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
            { start := i10, «end» := i11 }
        let t ←
          Observed.TranscriptF5_new
             hash state1
            aspis_r1_cost_probe.transport.Variant.S2
        let (g1, t1) ←
          Observed.TranscriptF5_sample_affine_g
             t 30#u8 ood_bytes
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
            { start := i7, «end» := i8 }
        let (kappa, t2) ←
          Observed.TranscriptF5_scalar_f
             t1 31#u8 s3 false
        let (alpha0, t3) ←
          Observed.TranscriptF5_scalar_g
             t2 32#u8 round0 false
        let (alpha1, t4) ←
          Observed.TranscriptF5_scalar_g
             t3 33#u8 folded_and_r1 false
        let (r3, t5) ←
          Observed.TranscriptF5_queries
             t4 34#u8 final_message
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let (rho, t6) ←
            Observed.TranscriptF5_scalar_f
               t5 35#u8 s4 false
          let s5 := alloc.vec.Vec.deref values
          let claim ←
            aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted
              g1 s5 ood_bytes v1 kappa
          pure (core.result.Result.Ok
            {
              roots := (Array.make 2#usize [ a, a1 ]),
              kappa,
              alpha := (Array.make 2#usize [ alpha0, alpha1 ]),
              rho,
              queries := val1,
              point_alpha := point,
              z,
              claim,
              state := t6.state
            }, g1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_r1_cost_probe.f5w24_verify.PreparedF5W24
              (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
              residual
          pure (r4, g1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        aspis_r1_cost_probe.f5w24_verify.PreparedF5W24 (core.convert.FromSame
        aspis_r1_cost_probe.verifier.Error) residual
    pure (r1, g)


def plan_verify_nk
  
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
  (proof : Slice Std.U8) (hash : SolanaDigest) :
  Plan (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  let r ← aspis_r1_cost_probe.f5w24_format.parse_shape_f5 proof
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 proof
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let g := Array.repeat 30#usize aspis_core.field.decic.Decic.ZERO
      let (r2, g1) ←
        plan_prep_nk
           «public» slices proof hash g
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) proof
            { start := i }
        let r3 ←
          aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5 val.queries s
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let w ← aspis_r1_cost_probe.f5w24_weights.powers_f 21#usize val.rho
          let i1 ← aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS
          let i2 ← aspis_r1_cost_probe.f5w24_format.OFF_NODES
          let openings ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
              { start := i1, «end» := i2 }
          let r4 ← aspis_r1_cost_probe.f5w24_one_tx.projected_f5 w val1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r5 ←
              aspis_r1_cost_probe.f5w24_one_tx.joint_base_g openings g1
                val2.circle
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let s1 := alloc.vec.Vec.deref val2.line
              let (lhs1, rhs1, rhs2) ←
                aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings
                  val.queries val1 w s1 val.alpha val3
              let b ←
                core.cmp.PartialEq.ne.trait_default
                  aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic lhs1
                  rhs1
              if b
              then
                pure (core.result.Result.Err
                  aspis_r1_cost_probe.verifier.Error.Query)
              else
                let i3 ← aspis_r1_cost_probe.f5w24_format.OFF_ROUND0
                let i4 ← aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT
                let s2 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
                    { start := i3, «end» := i4 }
                let d ← Array.index_usize val.alpha 0#usize
                let r6 ←
                  aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g s2 d
                    val.claim
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let i5 ← aspis_r1_cost_probe.f5w24_format.OFF_ROUND1
                  let i6 ← aspis_r1_cost_probe.f5w24_format.OFF_FINAL
                  let s3 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
                      { start := i5, «end» := i6 }
                  let d1 ← Array.index_usize val.alpha 1#usize
                  let r7 ←
                    aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g s3
                      d1 val4
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val5 =>
                    let s4 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        proof { start := i6, «end» := i1 }
                    let i7 ← aspis_r1_cost_probe.f5w24_format.OFF_CERTIFICATE
                    let i8 ←
                      aspis_r1_cost_probe.f5w24_format.CERTIFICATE_BYTES
                    let i9 ← lift (Std.Usize.wrapping_add i7 i8)
                    let s5 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        proof { start := i7, «end» := i9 }
                    let r8 ←
                      plan_final_nk
                         val s4 val5 rhs2 val1 s5
                        hash w
                    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let s6 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                          proof { start := i4, «end» := i5 }
                      let r9 ←
                        core.array.TryFromArrayCopySlice.try_from 32#usize
                          core.marker.CopyU8 s6
                      let folded_root ←
                        core.result.Result.unwrap
                          core.fmt.DebugTryFromSliceError r9
                      Observed.merged_merkle_f5
                         proof val folded_root hash
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Unit (core.convert.FromSame
                        aspis_r1_cost_probe.verifier.Error) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame
                      aspis_r1_cost_probe.verifier.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame
                    aspis_r1_cost_probe.verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual


/-- Concrete hash request list issued by `AspisV2Pin8.verify_unobserved_with_slices` under oracle `H`. -/
def RequestsNK (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (H : V2.Sound.RO.Exchange.Bytes → Block) :
    List V2.Sound.RO.Exchange.Bytes :=
  callsOf (plan_verify_nk pub o b s) H

/-! ## Section 2: Exact erasure (`Plan.erase = AspisV2Pin8`) -/

private theorem result_bind_ok_inv_ev {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (hxy : (x >>= f) = Result.ok y) : ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases hx : x with
  | vis _ _ => rw [hx, Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
  | div => rw [hx, Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
  | ret a => rw [hx, Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩

private theorem bind_congr_mem_obs {α β : Type} (m : Result α) {k₁ k₂ : α → Result β}
    (h : ∀ x, m = Result.ok x → k₁ x = k₂ x) : (m >>= k₁) = (m >>= k₂) := by
  cases hm : m with
  | vis e k =>
    simp only [Bind.bind, Aeneas.Std.bind_vis]
    exact congrArg (Result.vis e) (funext fun r => PEmpty.elim r)
  | div => simp only [Bind.bind, Aeneas.Std.bind_div]
  | ret x => simp only [Bind.bind, Aeneas.Std.bind_ok]; exact h x hm

private theorem wordsCanon_of_parent_range {proof s0 sub : Slice Std.U8} {i0 i1 a b : Usize}
    (hs0 : V2.NKRefine.FoldpinVerifyCanon.WordsCanon s0)
    (h0 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
      { start := i0, «end» := i1 } = Result.ok s0)
    (hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
      { start := a, «end» := b } = Result.ok sub)
    (hle1 : i0.val ≤ a.val) (hle2 : b.val ≤ i1.val) (hmod : (a.val - i0.val) % 4 = 0) :
    V2.NKRefine.FoldpinVerifyCanon.WordsCanon sub := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.subslice] at h0 hsub
  split_ifs at h0 with hc0
  · simp only [Result.ok.injEq] at h0
    have hs0v : s0.val = (proof.val.drop i0.val).take (i1.val - i0.val) := by
      rw [← h0, Slice.from_val]; simp [List.slice]
    have hc0' : i0.val ≤ i1.val ∧ i1.val ≤ proof.val.length := by
      simpa [Slice.len] using hc0
    split_ifs at hsub with hcs
    · simp only [Result.ok.injEq] at hsub
      have hsubv : sub.val = (proof.val.drop a.val).take (b.val - a.val) := by
        rw [← hsub, Slice.from_val]; simp [List.slice]
      have hcs' : a.val ≤ b.val ∧ b.val ≤ proof.val.length := by
        simpa [Slice.len] using hcs
      have hsub_len : sub.val.length = b.val - a.val := by
        rw [hsubv, List.length_take, List.length_drop]; omega
      have hs0_len : s0.val.length = i1.val - i0.val := by
        rw [hs0v, List.length_take, List.length_drop]; omega
      intro j hj b0 b1 b2 b3 hb0 hb1 hb2 hb3
      let k := (a.val - i0.val) / 4 + j
      have h4k : 4 * k = (a.val - i0.val) + 4 * j := by omega
      have hget : ∀ r < 4, s0.val[4 * k + r]? = sub.val[4 * j + r]? := by
        intro r hr
        have hlt_sub : 4 * j + r < b.val - a.val := by omega
        have hlt_s0 : 4 * k + r < i1.val - i0.val := by omega
        rw [hs0v, hsubv, List.getElem?_take_of_lt hlt_s0, List.getElem?_take_of_lt hlt_sub,
          List.getElem?_drop, List.getElem?_drop]
        congr 1; omega
      exact hs0 k (by omega) b0 b1 b2 b3
        ((hget 0 (by omega)).trans hb0)
        ((hget 1 (by omega)).trans hb1)
        ((hget 2 (by omega)).trans hb2)
        ((hget 3 (by omega)).trans hb3)
    · exact absurd hsub (Ne.symm Aeneas.Std.ok_not_vis)
  · exact absurd h0 (Ne.symm Aeneas.Std.ok_not_vis)

private theorem canonical_scan_f5_words_ex (proof : Slice Std.U8)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 proof =
      Result.ok (core.result.Result.Ok ())) :
    (∃ i0 i1 s0,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OOD = Result.ok i0 ∧
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT = Result.ok i1 ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i0, «end» := i1 } = Result.ok s0 ∧
      V2.NKRefine.FoldpinVerifyCanon.WordsCanon s0) ∧
    (∃ i2 i3 s1,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND1 = Result.ok i2 ∧
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS = Result.ok i3 ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i2, «end» := i3 } = Result.ok s1 ∧
      V2.NKRefine.FoldpinVerifyCanon.WordsCanon s1) := by
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 at hscan
  rcases result_bind_ok_inv_ev hscan with ⟨i0, hi0, hscan⟩
  rcases result_bind_ok_inv_ev hscan with ⟨i1, hi1, hscan⟩
  rcases result_bind_ok_inv_ev hscan with ⟨s0, hs0, hscan⟩
  rcases result_bind_ok_inv_ev hscan with ⟨b0, hb0, hscan⟩
  split_ifs at hscan with hb0t
  · subst hb0t
    rcases result_bind_ok_inv_ev hscan with ⟨i2, hi2, hscan⟩
    rcases result_bind_ok_inv_ev hscan with ⟨i3, hi3, hscan⟩
    rcases result_bind_ok_inv_ev hscan with ⟨s1, hs1, hscan⟩
    rcases result_bind_ok_inv_ev hscan with ⟨b1, hb1, hscan⟩
    split_ifs at hscan with hb1t
    · subst hb1t
      exact ⟨⟨i0, i1, s0, hi0, hi1, hs0, V2.NKRefine.FoldpinVerifyCanon.scan_words_canonical_ok s0 hb0⟩,
        ⟨i2, i3, s1, hi2, hi3, hs1, V2.NKRefine.FoldpinVerifyCanon.scan_words_canonical_ok s1 hb1⟩⟩
    · simp at hscan
  · simp at hscan

private theorem usize_add_ok_val {a b c : Usize} (h : a + b = Result.ok c) :
    c.val = a.val + b.val := by
  simp only [HAdd.hAdd, Add.add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt] at h
  split_ifs at h with hle
  · simp only [ofOption, Result.ok.injEq] at h; subst h
    simp [UScalar.ofNatCore_val_eq]
  · simp [ofOption] at h

private theorem usize_mul_ok_val {a b c : Usize} (h : a * b = Result.ok c) :
    c.val = a.val * b.val := by
  simp only [HMul.hMul, Mul.mul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt] at h
  split_ifs at h with hle
  · simp only [ofOption, Result.ok.injEq] at h; subst h
    simp [UScalar.ofNatCore_val_eq]
  · simp [ofOption] at h

private theorem off_folded_chain {i0 i1 : Usize}
    (h0 : AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OOD = Result.ok i0)
    (h1 : AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT = Result.ok i1) :
    (∀ ia, AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE = Result.ok ia →
      ia.val = i0.val + 1800 ∧ ia.val ≤ i1.val) ∧
    (∀ ir0, AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND0 = Result.ok ir0 →
      ir0.val = i0.val + 1840 ∧ ir0.val ≤ i1.val) := by
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT at h1
  rcases result_bind_ok_inv_ev h1 with ⟨r0, hr0, h1⟩
  rcases result_bind_ok_inv_ev h1 with ⟨rb, hrb, h1⟩
  have hrbv : rb.val = 240 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.ROUND_BYTES
      AspisV2.aspis_r1_cost_probe.f5w24_format.FOLD_ROUND_COEFFS
      AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES at hrb
    have := usize_mul_ok_val hrb
    simp only [UScalar.ofNatCore_val_eq] at this; exact this
  have h1v : i1.val = r0.val + 240 := by have := usize_add_ok_val h1; omega
  have hr0' := hr0
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND0 at hr0'
  rcases result_bind_ok_inv_ev hr0' with ⟨ia0, hia0, hr0'⟩
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.INACTIVE_BYTES at hr0'
  have hr0v : r0.val = ia0.val + 40 := by
    have := usize_add_ok_val hr0'
    simp only [UScalar.ofNatCore_val_eq] at this; exact this
  have hia0' := hia0
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE at hia0'
  rcases result_bind_ok_inv_ev hia0' with ⟨o0, ho0, hia0'⟩
  rcases result_bind_ok_inv_ev hia0' with ⟨ob, hob, hia0'⟩
  rw [h0, Result.ok.injEq] at ho0; subst ho0
  have hobv : ob.val = 1800 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_ENDPOINTS_BYTES
      AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_POINTS
      AspisV2.aspis_r1_cost_probe.f5w24_format.COLS
      AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES at hob
    rcases result_bind_ok_inv_ev hob with ⟨m1, hm1, hob⟩
    have hm1v := usize_mul_ok_val hm1
    have hobv' := usize_mul_ok_val hob
    simp only [UScalar.ofNatCore_val_eq] at hm1v hobv'; omega
  have hia0v : ia0.val = i0.val + 1800 := by have := usize_add_ok_val hia0'; omega
  refine ⟨fun ia hia => ?_, fun ir0 hir0 => ?_⟩
  · rw [hia0, Result.ok.injEq] at hia; subst hia; omega
  · rw [hr0, Result.ok.injEq] at hir0; subst hir0; omega

private theorem off_openings_chain {i2 i3 : Usize}
    (h2 : AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND1 = Result.ok i2)
    (h3 : AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS = Result.ok i3) :
    ∀ ifin, AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FINAL = Result.ok ifin →
      ifin.val = i2.val + 240 ∧ ifin.val ≤ i3.val := by
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS at h3
  rcases result_bind_ok_inv_ev h3 with ⟨f0, hf0, h3⟩
  rcases result_bind_ok_inv_ev h3 with ⟨fb, hfb, h3⟩
  have hfbv : fb.val = 2560 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.FINAL_BYTES
      AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES at hfb
    have := usize_mul_ok_val hfb
    simp only [UScalar.ofNatCore_val_eq] at this; exact this
  have h3v : i3.val = f0.val + 2560 := by have := usize_add_ok_val h3; omega
  have hf0' := hf0
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FINAL at hf0'
  rcases result_bind_ok_inv_ev hf0' with ⟨r1, hr1, hf0'⟩
  rcases result_bind_ok_inv_ev hf0' with ⟨rb, hrb, hf0'⟩
  rw [h2, Result.ok.injEq] at hr1; subst hr1
  have hrbv : rb.val = 240 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.ROUND_BYTES
      AspisV2.aspis_r1_cost_probe.f5w24_format.FOLD_ROUND_COEFFS
      AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES at hrb
    have := usize_mul_ok_val hrb
    simp only [UScalar.ofNatCore_val_eq] at this; exact this
  have hf0v : f0.val = i2.val + 240 := by have := usize_add_ok_val hf0'; omega
  intro ifin hifin
  rw [hf0, Result.ok.injEq] at hifin; subst hifin
  omega

private theorem try_from_slice_allP {T : Type} {P : T → Prop} {N : Usize}
    {v : alloc.vec.Vec T} {s : Slice T} {a : Array T N}
    (hv : V2.NKRefine.FoldpinWeights.AllP P v.val)
    (hs : alloc.vec.Vec.as_slice alloc.alloc.Global v = Result.ok s)
    (ha : core.array.TryFromSharedArraySlice.try_from N s = Result.ok (core.result.Result.Ok a)) :
    V2.NKRefine.FoldpinWeights.AllP P a.val := by
  unfold alloc.vec.Vec.as_slice at hs
  simp only [Result.ok.injEq] at hs; subst hs
  unfold core.array.TryFromSharedArraySlice.try_from at ha
  split_ifs at ha with hlen
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at ha
    subst ha
    simpa [Array.from_val, Slice.from_val, alloc.vec.Vec.deref] using hv
  · simp at ha

private theorem map_err_ok_inv {T E1 E2 F : Type} {inst : core.ops.function.FnOnce F E1 E2}
    {r : core.result.Result T E1} {f : F} {val : T}
    (h : core.result.Result.map_err inst r f = Result.ok (core.result.Result.Ok val)) :
    r = core.result.Result.Ok val := by
  cases r with
  | Ok x =>
    simp [core.result.Result.map_err] at h; subst h; rfl
  | Err e =>
    unfold core.result.Result.map_err at h
    rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
    simp at h

private theorem read_state_tail_canon
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (sem_prefix : Slice Std.U8) (hash : SolanaDigest) (state : Array Std.U8 32#usize)
    (alpha1 : Array aspis_core.field.quintic.Quintic 10#usize)
    (val2 : alloc.vec.Vec aspis_core.field.quintic.Quintic)
    (state1 : Array Std.U8 32#usize)
    (h : (do
      let wide := Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO
      let alpha := Array.repeat 10#usize aspis_core.field.quintic.Quintic.ZERO
      let (r, wide1, alpha1') ← AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows sha sem_prefix hash state wide alpha
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let («at», state1', running) := val
        let tail ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sem_prefix { start := «at» }
        let r1 ← aspis_r1_cost_probe.f5w24_format.parse_record_f5 27#u8 tail
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i19 ← lift (Std.Usize.wrapping_mul 4#usize aspis_r1_cost_probe.f5w24_format.COLS)
          let r2 ← aspis_r1_cost_probe.f5w24_verify.decode_f_slice val1 i19
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2' =>
            let i20 ← lift (Std.Usize.wrapping_mul 3#usize aspis_r1_cost_probe.f5w24_format.COLS)
            let s19 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.quintic.Quintic) val2' { «end» := i20 }
            let (s20, _) ← core.slice.Slice.as_chunks 30#usize s19
            let r3 ← core.array.TryFromSharedArraySlice.try_from 3#usize s20
            let r4 ← core.result.Result.map_err (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError sha) r3 ()
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r5 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub val3 alpha1' wide1
              let r6 ← core.result.Result.map_err (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError sha) r5 ()
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let i21 ← lift (Std.Usize.wrapping_mul 3#usize aspis_r1_cost_probe.f5w24_format.COLS)
                let i22 ← lift (Std.Usize.wrapping_add i21 29#usize)
                let mask ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.quintic.Quintic) val2' i22
                let q ← Array.index_usize wide1 11#usize
                let q1 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul q val4
                let q2 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.add mask q1
                let b ← core.cmp.PartialEq.ne.trait_default aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic running q2
                if b then Result.ok (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Semantic)
                else Result.ok (core.result.Result.Ok (alpha1', val2', state1'))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual)
      = Result.ok (core.result.Result.Ok (alpha1, val2, state1))) :
    V2.NKRefine.FoldpinWeights.CanonArrF alpha1 ∧ V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.Pin9VerifierArith.CanonF val2.val := by
  have hrr := V2.NKRefine.FoldpinVerifyRows.read_rows_eq_canon sha sem_prefix hash state
    (Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO)
    (Array.repeat 10#usize aspis_core.field.quintic.Quintic.ZERO)
    (V2.NKRefine.FoldpinWeights.array_repeat_allP _ V2.NKRefine.FoldpinWeights.Quintic_ZERO_canon)
    (V2.NKRefine.FoldpinWeights.array_repeat_allP _ V2.NKRefine.FoldpinWeights.Quintic_ZERO_canon)
  dsimp only at h
  rcases result_bind_ok_inv_ev h with ⟨⟨r, wide1, alpha1'⟩, h1, h⟩
  have halpha1' := (hrr.2 r wide1 alpha1' (by rw [← hrr.1]; exact h1)).2.1
  rcases result_bind_ok_inv_ev h with ⟨cf, hcf, h⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok x => cases x
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
  | Continue val =>
    dsimp only at h
    rcases val with ⟨atp, st1, run⟩
    rcases result_bind_ok_inv_ev h with ⟨tail, _, h⟩
    rcases result_bind_ok_inv_ev h with ⟨r1, _, h⟩
    rcases result_bind_ok_inv_ev h with ⟨cf1, _, h⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok x => cases x
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
    | Continue val1 =>
      dsimp only at h
      rcases result_bind_ok_inv_ev h with ⟨i19, hi19, h⟩
      rcases result_bind_ok_inv_ev h with ⟨r2, hr2, h⟩
      rcases result_bind_ok_inv_ev h with ⟨cf2, hcf2, h⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok x => cases x
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
      | Continue val2' =>
        dsimp only at h
        have hr2ok : r2 = core.result.Result.Ok val2' := by
          cases r2 with
          | Ok x => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2; rfl
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
        rw [hr2ok] at hr2
        have hi19v : i19.val = 120 := by
          unfold aspis_r1_cost_probe.f5w24_format.COLS at hi19
          simp only [Aeneas.Std.lift, Result.ok.injEq] at hi19; subst hi19
          rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]
          have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
            have hnb := System.Platform.numBits_eq
            change 4294967296 ≤ 2 ^ System.Platform.numBits
            rcases hnb with hnb | hnb <;> rw [hnb] <;> decide
          simp only [UScalar.ofNatCore_val_eq]
          exact Nat.mod_eq_of_lt (by omega)
        have hval2' := V2.NKRefine.FoldpinVerifyCanon.decode_f_slice_ok_canon val1 i19
          (by have := V2.NKRefine.FoldpinWeights.usize_max_ge_32; omega) val2' hr2
        rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨⟨_, _⟩, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨cf3, _, h⟩
        cases cf3 with
        | Break residual =>
          cases residual with
          | Ok x => cases x
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
        | Continue _ =>
          dsimp only at h
          rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
          rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
          rcases result_bind_ok_inv_ev h with ⟨cf4, _, h⟩
          cases cf4 with
          | Break residual =>
            cases residual with
            | Ok x => cases x
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
          | Continue _ =>
            dsimp only at h
            rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_ev h with ⟨b, _, h⟩
            split_ifs at h
            · simp at h
            · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨halpha1', hval2'⟩

private theorem vec_index_allP_ev {v : alloc.vec.Vec aspis_core.field.quintic.Quintic}
    (hv : V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.Pin9VerifierArith.CanonF v.val)
    (i : Usize) (q : aspis_core.field.quintic.Quintic)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.quintic.Quintic) v i = Result.ok q) :
    V2.NKRefine.Pin9VerifierArith.CanonF q := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice, Slice.index_usize] at h
  cases hg : v.val[i.val]? with
  | none =>
    have hg' : v.slice[i]? = none := hg
    rw [hg'] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  | some x =>
    have hg' : v.slice[i]? = some x := hg
    rw [hg', Result.ok.injEq] at h; subst h
    exact (V2.NKRefine.FoldpinWeights.allP_iff_getElem?.mp hv) i.val x hg

theorem back_read_state_f5_with_slices_nk : ∀ pub slices sem_prefix hash,
    (plan_read_state_nk pub slices sem_prefix hash).erase =
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices sha pub slices sem_prefix hash := by
  intro pub slices sem_prefix hash
  unfold plan_read_state_nk
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices
  simp only [
    eq_aspis_r1_cost_probe_f5w24_format_SEMANTIC_PREFIX_BYTES,
    V2.NKRefine.FoldpinVerifyHelpers.eq_PairForestTerminalStatement24_encode_public_bytes,
    eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError,
    eq_aspis_r1_cost_probe_r1_wire_DOMAIN,
    eq_aspis_core_field_quintic_Quintic_ZERO,
    eq_aspis_r1_cost_probe_f5w24_format_parse_record_f5,
    eq_aspis_r1_cost_probe_f5w24_format_COLS,
    eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice,
    eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError,
    eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError,
    eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic]
  expandBranches
  simp only [erase_seq, erase_local, erase_pure, erase_loop, erase_if, erase_into, erase_ask,
    Aeneas.Std.uncurry, Observed.back_read_rows, erase_uncurry, erase_tuple, erase_option,
    erase_result, erase_branch, branch_bind, Aeneas.Std.bind_assoc]
  apply bind_congr_mem_obs; intro _ _
  split_ifs
  · rfl
  · apply bind_congr_mem_obs; intro _ _
    cases slices with
    | none =>
      apply bind_congr_mem_obs; intro _ _
      apply bind_congr_mem_obs; intro r1 _
      cases r1 with
      | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        repeat (apply bind_congr_mem_obs; intro p _; try (have _ : _ × _ := p; rcases p with ⟨_, _⟩))
        have hrr := V2.NKRefine.FoldpinVerifyRows.read_rows_eq_canon sha sem_prefix hash p
          (Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO)
          (Array.repeat 10#usize aspis_core.field.quintic.Quintic.ZERO)
          (V2.NKRefine.FoldpinWeights.array_repeat_allP _ V2.NKRefine.FoldpinWeights.Quintic_ZERO_canon)
          (V2.NKRefine.FoldpinWeights.array_repeat_allP _ V2.NKRefine.FoldpinWeights.Quintic_ZERO_canon)
        rw [hrr.1]
        apply bind_congr_mem_obs; intro tup htup; rcases tup with ⟨r_rr, wide1, alpha1⟩
        have hwide1 := (hrr.2 r_rr wide1 alpha1 htup).1
        cases r_rr with
        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        | Ok val_rr =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
          rcases val_rr with ⟨atp, state1, running⟩
          apply bind_congr_mem_obs; intro tail _; apply bind_congr_mem_obs; intro r_p _
          cases r_p with
          | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
          | Ok val1 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
            apply bind_congr_mem_obs; intro i19 hi19; apply bind_congr_mem_obs; intro r2 hr2
            cases r2 with
            | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
            | Ok val2 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
              have hi19v : i19.val = 120 := by
                unfold aspis_r1_cost_probe.f5w24_format.COLS at hi19
                simp only [Aeneas.Std.lift, Result.ok.injEq] at hi19; subst hi19
                rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]
                have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
                  have hnb := System.Platform.numBits_eq
                  change 4294967296 ≤ 2 ^ System.Platform.numBits
                  rcases hnb with hnb | hnb <;> rw [hnb] <;> decide
                simp only [UScalar.ofNatCore_val_eq]
                exact Nat.mod_eq_of_lt (by omega)
              have hval2_can := V2.NKRefine.FoldpinVerifyCanon.decode_f_slice_ok_canon val1 i19
                (by have := V2.NKRefine.FoldpinWeights.usize_max_ge_32; omega) val2 hr2
              apply bind_congr_mem_obs; intro i20 _; apply bind_congr_mem_obs; intro s19 _
              apply bind_congr_mem_obs; intro p20 _; rcases p20 with ⟨s20, _⟩
              apply bind_congr_mem_obs; intro r3 _; apply bind_congr_mem_obs; intro r4 _
              cases r4 with
              | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
              | Ok val3 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                apply bind_congr_mem_obs; intro r5 hr5; apply bind_congr_mem_obs; intro r6 hr6
                cases r6 with
                | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                | Ok val4 =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                  have hr5ok := map_err_ok_inv hr6; rw [hr5ok] at hr5
                  have hval4_can := V2.NKRefine.FoldpinVerifyCanon.terminal_f5w24_ok_canon pub val3 alpha1 wide1 val4 hr5
                  apply bind_congr_mem_obs; intro i21 _; apply bind_congr_mem_obs; intro i22 _
                  apply bind_congr_mem_obs; intro mask hmask; apply bind_congr_mem_obs; intro q hq
                  have hmask_can := vec_index_allP_ev hval2_can i22 mask hmask
                  have hq_can := V2.NKRefine.FoldpinWeights.array_index_allP hwide1 11#usize q hq
                  have hmul := V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon q val4 hq_can hval4_can
                  rw [hmul.1]
                  apply bind_congr_mem_obs; intro q1 hq1
                  have hq1_can := hmul.2 q1 (by rw [hmul.1]; exact hq1)
                  rw [(V2.NKRefine.FoldpinWeights.Quintic_add_eq_canon mask q1 hmask_can hq1_can).1]
    | some _ =>
      repeat (apply bind_congr_mem_obs; intro p _; try (have _ : _ × _ := p; rcases p with ⟨_, _⟩))
      have hrr := V2.NKRefine.FoldpinVerifyRows.read_rows_eq_canon sha sem_prefix hash p
        (Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO)
        (Array.repeat 10#usize aspis_core.field.quintic.Quintic.ZERO)
        (V2.NKRefine.FoldpinWeights.array_repeat_allP _ V2.NKRefine.FoldpinWeights.Quintic_ZERO_canon)
        (V2.NKRefine.FoldpinWeights.array_repeat_allP _ V2.NKRefine.FoldpinWeights.Quintic_ZERO_canon)
      rw [hrr.1]
      apply bind_congr_mem_obs; intro tup htup; rcases tup with ⟨r_rr, wide1, alpha1⟩
      have hwide1 := (hrr.2 r_rr wide1 alpha1 htup).1
      cases r_rr with
      | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
      | Ok val_rr =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        rcases val_rr with ⟨atp, state1, running⟩
        apply bind_congr_mem_obs; intro tail _; apply bind_congr_mem_obs; intro r_p _
        cases r_p with
        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        | Ok val1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
          apply bind_congr_mem_obs; intro i19 hi19; apply bind_congr_mem_obs; intro r2 hr2
          cases r2 with
          | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
          | Ok val2 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
            have hi19v : i19.val = 120 := by
              unfold aspis_r1_cost_probe.f5w24_format.COLS at hi19
              simp only [Aeneas.Std.lift, Result.ok.injEq] at hi19; subst hi19
              rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]
              have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
                have hnb := System.Platform.numBits_eq
                change 4294967296 ≤ 2 ^ System.Platform.numBits
                rcases hnb with hnb | hnb <;> rw [hnb] <;> decide
              simp only [UScalar.ofNatCore_val_eq]
              exact Nat.mod_eq_of_lt (by omega)
            have hval2_can := V2.NKRefine.FoldpinVerifyCanon.decode_f_slice_ok_canon val1 i19
              (by have := V2.NKRefine.FoldpinWeights.usize_max_ge_32; omega) val2 hr2
            apply bind_congr_mem_obs; intro i20 _; apply bind_congr_mem_obs; intro s19 _
            apply bind_congr_mem_obs; intro p20 _; rcases p20 with ⟨s20, _⟩
            apply bind_congr_mem_obs; intro r3 _; apply bind_congr_mem_obs; intro r4 _
            cases r4 with
            | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
            | Ok val3 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
              apply bind_congr_mem_obs; intro r5 hr5; apply bind_congr_mem_obs; intro r6 hr6
              cases r6 with
              | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
              | Ok val4 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                have hr5ok := map_err_ok_inv hr6; rw [hr5ok] at hr5
                have hval4_can := V2.NKRefine.FoldpinVerifyCanon.terminal_f5w24_ok_canon pub val3 alpha1 wide1 val4 hr5
                apply bind_congr_mem_obs; intro i21 _; apply bind_congr_mem_obs; intro i22 _
                apply bind_congr_mem_obs; intro mask hmask; apply bind_congr_mem_obs; intro q hq
                have hmask_can := vec_index_allP_ev hval2_can i22 mask hmask
                have hq_can := V2.NKRefine.FoldpinWeights.array_index_allP hwide1 11#usize q hq
                have hmul := V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon q val4 hq_can hval4_can
                rw [hmul.1]
                apply bind_congr_mem_obs; intro q1 hq1
                have hq1_can := hmul.2 q1 (by rw [hmul.1]; exact hq1)
                rw [(V2.NKRefine.FoldpinWeights.Quintic_add_eq_canon mask q1 hmask_can hq1_can).1]

private theorem read_state_f5_with_slices_canon
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
    (sem_prefix : Slice Std.U8) (hash : SolanaDigest)
    (alpha1 : Array aspis_core.field.quintic.Quintic 10#usize)
    (values : alloc.vec.Vec aspis_core.field.quintic.Quintic)
    (state1 : Array Std.U8 32#usize)
    (h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices sha pub slices sem_prefix hash =
      Result.ok (core.result.Result.Ok (alpha1, values, state1))) :
    V2.NKRefine.FoldpinWeights.CanonArrF alpha1 ∧
    V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.Pin9VerifierArith.CanonF values.val := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices at h
  simp only [
    eq_aspis_r1_cost_probe_f5w24_format_SEMANTIC_PREFIX_BYTES,
    V2.NKRefine.FoldpinVerifyHelpers.eq_PairForestTerminalStatement24_encode_public_bytes,
    eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError,
    eq_aspis_r1_cost_probe_r1_wire_DOMAIN,
    eq_aspis_core_field_quintic_Quintic_ZERO,
    eq_aspis_r1_cost_probe_f5w24_format_parse_record_f5,
    eq_aspis_r1_cost_probe_f5w24_format_COLS,
    eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice,
    eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError,
    eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError,
    eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic] at h
  rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
  split_ifs at h
  · simp at h
  · rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
    cases slices with
    | none =>
      dsimp only at h
      rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨cf, _, h⟩
      cases cf with
      | Break residual =>
        cases residual with
        | Ok x => cases x
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
      | Continue _ =>
        dsimp only at h
        repeat (first
          | exact read_state_tail_canon pub sem_prefix hash _ alpha1 values state1 h
          | (rcases result_bind_ok_inv_ev h with ⟨p, _, h⟩; try (have _ : _ × _ := p; rcases p with ⟨_, _⟩)))
    | some _ =>
      dsimp only at h
      repeat (first
        | exact read_state_tail_canon pub sem_prefix hash _ alpha1 values state1 h
        | (rcases result_bind_ok_inv_ev h with ⟨p, _, h⟩; try (have _ : _ × _ := p; rcases p with ⟨_, _⟩)))

theorem back_final_sumcheck_checks_f5_nk : ∀ p msg claim rhs2 geo cert hash powers,
    V2.NKRefine.Pin9VerifierArith.CanonF p.kappa →
    V2.NKRefine.FoldpinWeights.CanonArrG p.alpha →
    V2.NKRefine.FoldpinWeights.CanonArrF p.point_alpha →
    V2.NKRefine.FoldpinVerifyRows.CanonArrQCP p.z →
    V2.NKRefine.FoldpinVerifyCanon.WordsCanon msg →
    V2.NKRefine.Pin9VerifierArith.CanonG claim →
    V2.NKRefine.Pin9VerifierArith.CanonG rhs2 →
    V2.NKRefine.FoldpinWeights.CanonArrF powers →
    (plan_final_nk p msg claim rhs2 geo cert hash powers).erase =
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5 sha p msg claim rhs2 geo cert hash powers := by
  intro p msg claim rhs2 geo cert hash powers hkap halpha hpt hz hmsg hclaim hrhs2 hpow
  unfold plan_final_nk
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5
  simp only [
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_resume,
    eq_aspis_r1_cost_probe_f5w24_one_tx_claims_bytes_g,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_f,
    eq_aspis_r1_cost_probe_f5w24_one_tx_ROW_CLAIMS,
    eq_aspis_r1_cost_probe_f5w24_one_tx_final_sumcheck_checks_f5_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError,
    eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic]
  expandBranches
  simp only [erase_seq, erase_local, erase_pure, erase_loop, erase_if, erase_into, erase_ask,
    Aeneas.Std.uncurry, Observed.back_TranscriptF5_resume, Observed.back_TranscriptF5_scalar_f,
    Observed.back_final_rounds_g, erase_uncurry, erase_tuple, erase_option, erase_result,
    erase_branch, branch_bind, Aeneas.Std.bind_assoc]
  apply bind_congr_mem_obs; intro t _
  apply bind_congr_mem_obs; intro a _
  apply bind_congr_mem_obs; intro s _
  apply bind_congr_mem_obs; intro lt hlt
  rcases lt with ⟨lambda, t1⟩
  have hlam : V2.NKRefine.Pin9VerifierArith.CanonF lambda :=
    V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_f_canon sha t _ s false (lambda, t1) hlt
  have hdm := V2.NKRefine.FoldpinWeights.Decic_mul_f_eq_canon rhs2 lambda hrhs2 hlam
  rw [hdm.1]
  apply bind_congr_mem_obs; intro d hd
  have hd_can := hdm.2 d (by rw [hdm.1]; exact hd)
  have hda := V2.NKRefine.FoldpinWeights.Decic_add_eq_canon claim d hclaim hd_can
  rw [hda.1]
  apply bind_congr_mem_obs; intro d1 hd1
  have hd1_can := hda.2 d1 (by rw [hda.1]; exact hd1)
  have hfr := V2.NKRefine.FoldpinVerifyHelpers.final_rounds_g_eq_canon sha t1 cert d1 hd1_can
  rw [hfr.1]
  apply bind_congr_mem_obs; intro rt hrt
  rcases rt with ⟨r, _⟩
  cases r with
  | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    rcases val with ⟨current, r1⟩
    have ⟨_, hr1_can⟩ := hfr.2 current r1 _ hrt
    have heqt := V2.NKRefine.FoldpinVerifyHelpers.equality_tables_f5_eq_canon r1 hr1_can
    rw [heqt.1]
    apply bind_congr_mem_obs; intro r2 hr2
    cases r2 with
    | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
      rcases val1 with ⟨eq_buf, digits⟩
      have ⟨heqbuf_can, _⟩ := heqt.2 eq_buf digits hr2
      apply bind_congr_mem_obs; intro s1 hs1
      apply bind_congr_mem_obs; intro r3 hr3
      apply bind_congr_mem_obs; intro r4 hr4
      cases r4 with
      | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
      | Ok val2 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        have hr3ok := map_err_ok_inv hr4
        subst hr3ok
        have hval2_can : V2.NKRefine.FoldpinWeights.CanonArrF val2 :=
          try_from_slice_allP heqbuf_can hs1 hr3
        have hfm := V2.NKRefine.FoldpinVerifyHelpers.final_message_at_g_eq_canon msg val2 hmsg hval2_can
        rw [hfm.1]
        apply bind_congr_mem_obs; intro f_at hfat
        have hfat_can := hfm.2 f_at hfat
        have hz_allp : V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.FoldpinWeights.CanonQCP p.z.val :=
          V2.NKRefine.FoldpinWeights.allP_of_prefix (fun i hi pt hpt =>
            hz i (by rw [p.z.property] at hi; exact hi) pt hpt)
        have hpw := V2.NKRefine.FoldpinWeights.PointWeightsF5W24_new_eq_canon p.point_alpha p.z hpt hz_allp
        rw [hpw.1]
        apply bind_congr_mem_obs; intro r5 _
        cases r5 with
        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        | Ok val3 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
          apply bind_congr_mem_obs; intro w_at hwat
          have hwat_can := V2.NKRefine.FoldpinVerifyRows.PointWeightsF5W24_at_table_g_pin8_ok_canon
            val3 p.alpha p.kappa r1 val2 digits w_at hwat
          have hqw := V2.NKRefine.FoldpinVerifyHelpers.query_weight_mle_pairs_f5_eq_canon geo r1 digits powers hpow
          rw [hqw.1]
          apply bind_congr_mem_obs; intro q_at hqat
          have hqat_can := hqw.2 q_at hqat
          have hqm := V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon q_at lambda hqat_can hlam
          rw [hqm.1]
          apply bind_congr_mem_obs; intro q hq
          have hq_can := hqm.2 q (by rw [hqm.1]; exact hq)
          have hcomb := V2.NKRefine.FoldpinWeights.Decic_add_f_eq_canon w_at q hwat_can hq_can
          rw [hcomb.1]
          apply bind_congr_mem_obs; intro combined hc
          have hcomb_can := hcomb.2 combined (by rw [hcomb.1]; exact hc)
          rw [(V2.NKRefine.FoldpinWeights.Decic_mul_eq_canon f_at combined hfat_can hcomb_can).1]

theorem back_PreparedF5W24_from_proof_with_slices_nk : ∀ pub slices proof hash g,
    (∀ i6 i7 s,
      aspis_r1_cost_probe.f5w24_format.OFF_OOD = Result.ok i6 →
      aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE = Result.ok i7 →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i6, «end» := i7 } = Result.ok s →
      V2.NKRefine.FoldpinVerifyCanon.WordsCanon s) →
    (plan_prep_nk pub slices proof hash g).erase =
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices sha pub slices proof hash g := by
  intro pub slices proof hash g hood
  unfold plan_prep_nk
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices
  simp only [
    eq_aspis_r1_cost_probe_f5w24_format_OFF_SEMANTIC,
    eq_aspis_r1_cost_probe_f5w24_format_SEMANTIC_PREFIX_BYTES,
    eq_aspis_r1_cost_probe_f5w24_format_COLS,
    eq_aspis_r1_cost_probe_f5w24_format_F_BYTES,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_OOD,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_INACTIVE,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND0,
    eq_aspis_core_field_decic_Decic_from_le_bytes,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_FOLDED_ROOT,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_FINAL,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_new,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_sample_affine_g,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_f,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_g,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries]
  expandBranches
  simp only [erase_seq, erase_local, erase_pure, erase_loop, erase_if, erase_into, erase_ask,
    Aeneas.Std.uncurry, back_read_state_f5_with_slices_nk,
    Observed.back_sample_ood_f_simul, Observed.back_TranscriptF5_new,
    Observed.back_TranscriptF5_sample_affine_g, Observed.back_TranscriptF5_scalar_f,
    Observed.back_TranscriptF5_scalar_g, Observed.back_TranscriptF5_queries,
    erase_uncurry, erase_tuple, erase_option, erase_result, erase_branch,
    branch_bind, Aeneas.Std.bind_assoc]
  apply bind_congr_mem_obs; intro i _
  apply bind_congr_mem_obs; intro i1 _
  apply bind_congr_mem_obs; intro i2 _
  apply bind_congr_mem_obs; intro sem_prefix _
  apply bind_congr_mem_obs; intro r hr
  cases r with
  | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    rcases val with ⟨point, values, state⟩
    have ⟨_, hvalues_can⟩ := read_state_f5_with_slices_canon pub slices sem_prefix hash point values state hr
    apply bind_congr_mem_obs; intro i3 _
    apply bind_congr_mem_obs; intro i4 _
    apply bind_congr_mem_obs; intro r27_len _
    apply bind_congr_mem_obs; intro i5 _
    apply bind_congr_mem_obs; intro r27 _
    rw [(V2.NKRefine.FoldpinVerifyRows.sample_ood_f_simul_eq_canon sha state r27 hash).1]
    apply bind_congr_mem_obs; intro o _
    cases o with
    | none => rfl
    | some v =>
      rcases v with ⟨z, state1⟩
      apply bind_congr_mem_obs; intro s _
      apply bind_congr_mem_obs; intro r1 _
      apply bind_congr_mem_obs; intro a _
      apply bind_congr_mem_obs; intro s1 _
      apply bind_congr_mem_obs; intro r2 _
      apply bind_congr_mem_obs; intro a1 _
      apply bind_congr_mem_obs; intro i6 hi6
      apply bind_congr_mem_obs; intro i7 hi7
      apply bind_congr_mem_obs; intro ood_bytes hood_s
      have hood_can := hood i6 i7 ood_bytes hi6 hi7 hood_s
      apply bind_congr_mem_obs; intro i8 _
      apply bind_congr_mem_obs; intro s2 _
      apply bind_congr_mem_obs; intro o1 ho1
      cases o1 with
      | none => rfl
      | some v1 =>
        have hv1_can := V2.NKRefine.FoldpinVerifyCanon.Decic_from_le_bytes_canon s2 v1 ho1
        apply bind_congr_mem_obs; intro i9 _
        apply bind_congr_mem_obs; intro round0 _
        apply bind_congr_mem_obs; intro i10 _
        apply bind_congr_mem_obs; intro folded_and_r1 _
        apply bind_congr_mem_obs; intro i11 _
        apply bind_congr_mem_obs; intro final_message _
        apply bind_congr_mem_obs; intro t _
        apply bind_congr_mem_obs; intro gt1 hgt1
        rcases gt1 with ⟨g1, t1⟩
        have hg1_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_sample_affine_g_canon sha t 30#u8 ood_bytes (g1, t1) hgt1
        apply bind_congr_mem_obs; intro s3 _
        apply bind_congr_mem_obs; intro kt2 hkt2
        rcases kt2 with ⟨kappa, t2⟩
        have hkap_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_f_canon sha t1 31#u8 s3 false (kappa, t2) hkt2
        apply bind_congr_mem_obs; intro a0t3 _
        rcases a0t3 with ⟨alpha0, t3⟩
        apply bind_congr_mem_obs; intro a1t4 _
        rcases a1t4 with ⟨alpha1, t4⟩
        apply bind_congr_mem_obs; intro qrt5 _
        rcases qrt5 with ⟨r3, t5⟩
        cases r3 with
        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        | Ok val1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
          apply bind_congr_mem_obs; intro s4 _
          apply bind_congr_mem_obs; intro rt6 _
          rcases rt6 with ⟨rho, t6⟩
          have hvals_deref : V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.Pin9VerifierArith.CanonF (alloc.vec.Vec.deref values).val := by
            simpa [alloc.vec.Vec.deref, Slice.from_val] using hvalues_can
          rw [(V2.NKRefine.FoldpinVerifyBase.batch_parts_and_horner_g_commuted_eq_canon
            g1 (alloc.vec.Vec.deref values) ood_bytes v1 kappa hg1_can hvals_deref hood_can hv1_can hkap_can).1]

private theorem PreparedF5W24_from_proof_canon
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
    (proof : Slice Std.U8) (hash : SolanaDigest)
    (g g1 : Array aspis_core.field.decic.Decic 30#usize)
    (val : aspis_r1_cost_probe.f5w24_verify.PreparedF5W24)
    (hood : ∀ i6 i7 s,
      aspis_r1_cost_probe.f5w24_format.OFF_OOD = Result.ok i6 →
      aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE = Result.ok i7 →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i6, «end» := i7 } = Result.ok s →
      V2.NKRefine.FoldpinVerifyCanon.WordsCanon s)
    (h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices sha pub slices proof hash g =
      Result.ok (core.result.Result.Ok val, g1)) :
    V2.NKRefine.FoldpinWeights.CanonArrG g1 ∧
    V2.NKRefine.Pin9VerifierArith.CanonF val.kappa ∧
    V2.NKRefine.FoldpinWeights.CanonArrG val.alpha ∧
    V2.NKRefine.Pin9VerifierArith.CanonF val.rho ∧
    V2.NKRefine.FoldpinWeights.CanonArrF val.point_alpha ∧
    V2.NKRefine.FoldpinVerifyRows.CanonArrQCP val.z ∧
    V2.NKRefine.Pin9VerifierArith.CanonG val.claim := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices at h
  simp only [
    eq_aspis_r1_cost_probe_f5w24_format_OFF_SEMANTIC,
    eq_aspis_r1_cost_probe_f5w24_format_SEMANTIC_PREFIX_BYTES,
    eq_aspis_r1_cost_probe_f5w24_format_COLS,
    eq_aspis_r1_cost_probe_f5w24_format_F_BYTES,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_OOD,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_INACTIVE,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND0,
    eq_aspis_core_field_decic_Decic_from_le_bytes,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_FOLDED_ROOT,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_FINAL,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_new,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_sample_affine_g,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_f,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_g,
    eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries] at h
  rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
  rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
  rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
  rcases result_bind_ok_inv_ev h with ⟨sem_prefix, _, h⟩
  rcases result_bind_ok_inv_ev h with ⟨r, hr, h⟩
  rcases result_bind_ok_inv_ev h with ⟨cf, hcf, h⟩
  cases cf with
  | Break residual =>
    dsimp only at h
    rcases result_bind_ok_inv_ev h with ⟨r1, hr1, h⟩
    cases residual with
    | Ok x => cases x
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hr1
      subst hr1; simp at h
  | Continue v0 =>
    dsimp only at h
    rcases v0 with ⟨point, values, state⟩
    have hrok : r = core.result.Result.Ok (point, values, state) := by
      cases r with
      | Ok x => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf; rfl
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    rw [hrok] at hr
    have ⟨hpt_can, hvals_can⟩ := read_state_f5_with_slices_canon pub slices sem_prefix hash point values state hr
    rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
    rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
    rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
    rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
    rcases result_bind_ok_inv_ev h with ⟨r27, _, h⟩
    rcases result_bind_ok_inv_ev h with ⟨o, ho, h⟩
    cases o with
    | none => simp at h
    | some vz =>
      dsimp only at h
      rcases vz with ⟨z, state1⟩
      have hso := V2.NKRefine.FoldpinVerifyRows.sample_ood_f_simul_eq_canon sha state r27 hash
      have hz_can := hso.2 z state1 (by rw [← hso.1]; exact ho)
      rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨i6, hi6, h⟩
      rcases result_bind_ok_inv_ev h with ⟨i7, hi7, h⟩
      rcases result_bind_ok_inv_ev h with ⟨ood_bytes, hood_s, h⟩
      have hood_can := hood i6 i7 ood_bytes hi6 hi7 hood_s
      rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨s2, _, h⟩
      rcases result_bind_ok_inv_ev h with ⟨o1, ho1, h⟩
      cases o1 with
      | none => simp at h
      | some v1 =>
        dsimp only at h
        have hv1_can := V2.NKRefine.FoldpinVerifyCanon.Decic_from_le_bytes_canon s2 v1 ho1
        rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨round0, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨folded_and_r1, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨t, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨⟨g1', t1⟩, hgt1, h⟩
        have hg1_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_sample_affine_g_canon sha t 30#u8 ood_bytes (g1', t1) hgt1
        rcases result_bind_ok_inv_ev h with ⟨s3, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨⟨kappa, t2⟩, hkt2, h⟩
        have hkap_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_f_canon sha t1 31#u8 s3 false (kappa, t2) hkt2
        rcases result_bind_ok_inv_ev h with ⟨⟨alpha0, t3⟩, ha0, h⟩
        have ha0_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_g_canon sha t2 32#u8 round0 false (alpha0, t3) ha0
        rcases result_bind_ok_inv_ev h with ⟨⟨alpha1, t4⟩, ha1, h⟩
        have ha1_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_g_canon sha t3 33#u8 folded_and_r1 false (alpha1, t4) ha1
        rcases result_bind_ok_inv_ev h with ⟨⟨r3, t5⟩, _, h⟩
        rcases result_bind_ok_inv_ev h with ⟨cf1, _, h⟩
        cases cf1 with
        | Break residual =>
          dsimp only at h
          rcases result_bind_ok_inv_ev h with ⟨r4, hr4, h⟩
          cases residual with
          | Ok x => cases x
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hr4
            subst hr4; simp at h
        | Continue val1 =>
          dsimp only at h
          rcases result_bind_ok_inv_ev h with ⟨s4, _, h⟩
          rcases result_bind_ok_inv_ev h with ⟨⟨rho, t6⟩, hrho, h⟩
          have hrho_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_f_canon sha t5 35#u8 s4 false (rho, t6) hrho
          rcases result_bind_ok_inv_ev h with ⟨claim, hclaim, h⟩
          have hvals_deref : V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.Pin9VerifierArith.CanonF (alloc.vec.Vec.deref values).val := by
            simpa [alloc.vec.Vec.deref, Slice.from_val] using hvals_can
          have hbp := V2.NKRefine.FoldpinVerifyBase.batch_parts_and_horner_g_commuted_eq_canon
            g1' (alloc.vec.Vec.deref values) ood_bytes v1 kappa hg1_can hvals_deref hood_can hv1_can hkap_can
          have hclaim_can := hbp.2 claim (by rw [← hbp.1]; exact hclaim)
          simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have halpha_can : V2.NKRefine.FoldpinWeights.CanonArrG (Array.make 2#usize [alpha0, alpha1]) := by
            apply V2.NKRefine.FoldpinWeights.array_make_allP
            intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          exact ⟨hg1_can, hkap_can, halpha_can, hrho_can, hpt_can, hz_can, hclaim_can⟩

theorem back_verify_unobserved_with_slices_nk : ∀ pub slices proof hash,
    (plan_verify_nk pub slices proof hash).erase =
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices sha pub slices proof hash := by
  intro pub slices proof hash
  unfold plan_verify_nk
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
  simp only [
    eq_aspis_r1_cost_probe_f5w24_format_parse_shape_f5,
    eq_aspis_r1_cost_probe_f5w24_format_canonical_scan_f5,
    eq_aspis_core_field_decic_Decic_ZERO,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_GEOMETRY,
    V2.NKRefine.FoldpinVerifyHelpers.eq_checked_geometry_f5,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_NODES,
    eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND0,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_FOLDED_ROOT,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND1,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_FINAL,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_CERTIFICATE,
    eq_aspis_r1_cost_probe_f5w24_format_CERTIFICATE_BYTES,
    eq_aspis_r1_cost_probe_f5w24_one_tx_merged_merkle_f5]
  expandBranches
  simp only [erase_seq, erase_local, erase_pure, erase_loop, erase_if, erase_into, erase_ask,
    Aeneas.Std.uncurry, Observed.back_merged_merkle_f5,
    erase_uncurry, erase_tuple, erase_option, erase_result, erase_branch,
    branch_bind, Aeneas.Std.bind_assoc]
  apply bind_congr_mem_obs; intro r _
  cases r with
  | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    apply bind_congr_mem_obs; intro r1 hr1
    cases r1 with
    | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
      have ⟨⟨w_i0, w_i1, w_s0, hw_i0, hw_i1, hw_s0, hw_c0⟩,
            ⟨w_i2, w_i3, w_s1, hw_i2, hw_i3, hw_s1, hw_c1⟩⟩ :=
        canonical_scan_f5_words_ex proof hr1
      have ⟨hch_in, hch_r0⟩ := off_folded_chain hw_i0 hw_i1
      have hch_fin := off_openings_chain hw_i2 hw_i3
      have hood : ∀ i6 i7 s,
          aspis_r1_cost_probe.f5w24_format.OFF_OOD = Result.ok i6 →
          aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE = Result.ok i7 →
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
            { start := i6, «end» := i7 } = Result.ok s →
          V2.NKRefine.FoldpinVerifyCanon.WordsCanon s := by
        intro i6 i7 s hi6 hi7 hs
        rw [hw_i0, Result.ok.injEq] at hi6; subst hi6
        have ⟨_, hle⟩ := hch_in i7 hi7
        exact wordsCanon_of_parent_range hw_c0 hw_s0 hs (le_refl _) hle (by simp)
      rw [back_PreparedF5W24_from_proof_with_slices_nk pub slices proof hash _ hood]
      apply bind_congr_mem_obs; intro p hp
      rcases p with ⟨r2, g1⟩
      cases r2 with
      | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        have ⟨hg1_can, hkap_can, halpha_can, hrho_can, hpt_can, hz_can, hclaim_can⟩ :=
          PreparedF5W24_from_proof_canon pub slices proof hash _ g1 val hood hp
        apply bind_congr_mem_obs; intro i _
        apply bind_congr_mem_obs; intro s _
        apply bind_congr_mem_obs; intro r3 hr3
        cases r3 with
        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        | Ok val1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
          have hinv := V2.NKRefine.Pin9VerifierScan.checked_geometry_f5_inverses_canon val.queries s val1 hr3
          have hpw := V2.NKRefine.FoldpinWeights.powers_f_eq_canon 21#usize val.rho hrho_can
          rw [hpw.1]
          apply bind_congr_mem_obs; intro w hw
          have hw_can := hpw.2 w (by rw [hpw.1]; exact hw)
          apply bind_congr_mem_obs; intro i1 hi1
          apply bind_congr_mem_obs; intro i2 hi2
          apply bind_congr_mem_obs; intro openings hsub
          have hfold := V2.NKRefine.Pin9VerifierScan.canonical_scan_f5_folded_canon proof openings i1 i2 hi1 hi2 hsub hr1
          have hc1c2 := V2.NKRefine.Pin9VerifierScan.canonical_scan_f5_c1c2_canon proof openings i1 i2 hi1 hi2 hsub hr1
          rw [V2.NKRefine.Pin9VerifierScan.projected_f5_eq_of_inverses_canon w val1 hinv]
          apply bind_congr_mem_obs; intro r4 hr4
          cases r4 with
          | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
          | Ok val2 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
            have ⟨hcircle_can, hline_can⟩ := V2.NKRefine.FoldpinVerifyBase.projected_f5_ok_canon w val1 hinv val2 hr4
            have hjb := V2.NKRefine.FoldpinVerifyBase.joint_base_g_eq_canon openings g1 val2.circle hc1c2 hg1_can hcircle_can
            rw [hjb.1]
            apply bind_congr_mem_obs; intro r5 hr5
            cases r5 with
            | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
            | Ok val3 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
              have hval3_can := hjb.2 val3 hr5
              have hline_deref : V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.FoldpinWeights.CanonArrF (alloc.vec.Vec.deref val2.line).val := by
                simpa [alloc.vec.Vec.deref, Slice.from_val] using hline_can
              have hlsc := V2.NKRefine.FoldpinVerifyHelpers.line_sums_and_cubic_g_eq_canon
                openings val.queries val1 w (alloc.vec.Vec.deref val2.line) val.alpha val3
                hfold hinv hw_can hline_deref halpha_can hval3_can
              rw [hlsc.1]
              apply bind_congr_mem_obs; intro lrr hlrr
              rcases lrr with ⟨lhs1, rhs1, rhs2⟩
              have ⟨_, _, hrhs2_can⟩ := hlsc.2 lhs1 rhs1 rhs2 hlrr
              apply bind_congr_mem_obs; intro b _
              split_ifs
              · rfl
              · apply bind_congr_mem_obs; intro i3 hi3
                apply bind_congr_mem_obs; intro i4 hi4
                apply bind_congr_mem_obs; intro s2 hs2
                have hs2_can : V2.NKRefine.FoldpinVerifyCanon.WordsCanon s2 := by
                  rw [hw_i1, Result.ok.injEq] at hi4; subst hi4
                  have ⟨heq_r0, _⟩ := hch_r0 i3 hi3
                  exact wordsCanon_of_parent_range hw_c0 hw_s0 hs2 (by omega) (le_refl _) (by omega)
                apply bind_congr_mem_obs; intro d hd
                have hd_can := V2.NKRefine.FoldpinWeights.array_index_allP halpha_can 0#usize d hd
                have hfr0 := V2.NKRefine.FoldpinVerifyHelpers.finish_relation_round_g_eq_canon s2 d val.claim hs2_can hd_can hclaim_can
                rw [hfr0.1]
                apply bind_congr_mem_obs; intro r6 hr6
                cases r6 with
                | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                | Ok val4 =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                  have hval4_can := hfr0.2 val4 hr6
                  apply bind_congr_mem_obs; intro i5 hi5
                  apply bind_congr_mem_obs; intro i6 hi6
                  apply bind_congr_mem_obs; intro s3 hs3
                  have hs3_can : V2.NKRefine.FoldpinVerifyCanon.WordsCanon s3 := by
                    rw [hw_i2, Result.ok.injEq] at hi5; subst hi5
                    have ⟨_, hle_f⟩ := hch_fin i6 hi6
                    exact wordsCanon_of_parent_range hw_c1 hw_s1 hs3 (le_refl _) hle_f (by simp)
                  apply bind_congr_mem_obs; intro d1 hd1
                  have hd1_can := V2.NKRefine.FoldpinWeights.array_index_allP halpha_can 1#usize d1 hd1
                  have hfr1 := V2.NKRefine.FoldpinVerifyHelpers.finish_relation_round_g_eq_canon s3 d1 val4 hs3_can hd1_can hval4_can
                  rw [hfr1.1]
                  apply bind_congr_mem_obs; intro r7 hr7
                  cases r7 with
                  | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                  | Ok val5 =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                    have hval5_can := hfr1.2 val5 hr7
                    apply bind_congr_mem_obs; intro s4 hs4
                    have hs4_can : V2.NKRefine.FoldpinVerifyCanon.WordsCanon s4 := by
                      rw [hw_i3, Result.ok.injEq] at hi1; subst hi1
                      have ⟨heq_f, _⟩ := hch_fin i6 hi6
                      exact wordsCanon_of_parent_range hw_c1 hw_s1 hs4 (by omega) (le_refl _) (by omega)
                    apply bind_congr_mem_obs; intro i7 _
                    apply bind_congr_mem_obs; intro i8 _
                    apply bind_congr_mem_obs; intro i9 _
                    apply bind_congr_mem_obs; intro s5 _
                    rw [back_final_sumcheck_checks_f5_nk val s4 val5 rhs2 val1 s5 hash w
                      hkap_can halpha_can hpt_can hz_can hs4_can hval5_can hrhs2_can hw_can]
                    apply bind_congr_mem_obs; intro r8 _
                    cases r8 with
                    | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                    | Ok _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]

/-- Direct operational bridge from `AspisV2Pin8.verify_unobserved_with_slices = .ok (.Ok ())`
to `Returns H (plan_verify_nk pub slices proof s) (.Ok ()) (RequestsNK pub slices proof s H)`. -/
theorem returns_verify_nk (H : V2.Sound.RO.Exchange.Bytes → Block)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
    (proof : Slice U8) (s : SolanaDigest)
    (ok : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices sha pub slices proof s =
      Result.ok (.Ok ())) :
    Returns H (plan_verify_nk pub slices proof s) (.Ok ()) (RequestsNK pub slices proof s H) :=
  ⟨(back_verify_unobserved_with_slices_nk pub slices proof s).trans ok, rfl⟩

#print axioms V2.NKRefine.Pin8Wire.swapHeader8_involutive
#print axioms V2.NKRefine.Pin8Wire.mapTrace8_byteRun
#print axioms back_read_state_f5_with_slices_nk
#print axioms back_final_sumcheck_checks_f5_nk
#print axioms back_PreparedF5W24_from_proof_with_slices_nk
#print axioms back_verify_unobserved_with_slices_nk
#print axioms returns_verify_nk

end
end V2.NKRefine.ObservedNK
