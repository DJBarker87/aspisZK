import complete9.RevFinalNK9
import Stages

/-!
# V2-PIN-8 Top-Level Reverse Verifier Refinement (`TopReverseNK9`)

Assembles Stages 0, 1a (`RevSemanticNK9`), 1b (`RevPrepNK9`), 2 (`RevRelations`),
3 (`RevFinalNK9`), and 4 (`RevFinalNK9.merged_merkle_nk_rev`) into
`verifier_ok_of_wire_nk`: any consistent ordered byte-oracle trace satisfying
`TraceSound (Pin8Wire.pin8H H) t` and `WireAcceptanceNK` causes the translated
V2-PIN-8 verifier `AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices`
(using `AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32`) to return
`Result.ok (.Ok ())`.
-/

namespace V2.Complete9.RevNK
open Aeneas Aeneas.Std
open AspisV2 (SolanaDigest)
open AspisV2.aspis_core.field.decic (Decic)
open AspisV2.aspis_r1_cost_probe.f5w24_verify (CanonicalPublicSlices)
open AspisV2.aspis_statement.pool_v1.f5w24_types (PairForestTerminalStatement24)
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open V2.NKRefine.VerifierLeaf V2.NKRefine.Pin8Wire
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-- Scan-ordered model acceptance for the V2-PIN-8 split-key AIR `Payment.NKCopy.completeAirNK`. -/
def acceptedNK {Q : ℕ} (t : Exchange.Trace) {l : List (Fin Q)}
    (log : Run.Recorded t bF l)
    (success : ∀ i, (Online.readCoins bF D₀ pack₀ t log i).isSome)
    (leaves : Leaves Bytes) (p : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) : Prop :=
  let r := Online.attempt bF D₀ pack₀ t log success leaves
  let c := Sequential.claim D₀ v2Layout t r
  let ord := OnlineV2.ordOf t log (r.w .queries)
  parseProof t (script log) x claims stops (publicBytes p env) ≠ none ∧
  (∃ perm c₁ c₂ v, Nodes D₀ t r x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D₀ m c.messages r.w ∧
  readG claims 1 = queryClaimOrd D₀ m (fillScaled v2Layout c.messages leaves) r.w ord ∧
  AcceptOrd D₀ (Payment.NKCopy.completeAirNK p.toStatement D₀) m
    (fillScaled v2Layout c.messages leaves) r.w ord

/-- Wire-level acceptance for V2-PIN-8: `acceptedNK`, exact retry/query stopping counts
`StopsMinimal`, and scan-ordered Merkle node layout `NodesOrd`. -/
def WireAcceptanceNK {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    (log : Run.Recorded t bF l)
    (success : ∀ i, (Online.readCoins bF D₀ pack₀ t log i).isSome)
    (leaves : Leaves Bytes) (pay : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) : Prop :=
  let r := Online.attempt bF D₀ pack₀ t log success leaves
  let ord := OnlineV2.ordOf t log (r.w .queries)
  acceptedNK t log success leaves pay env x claims stops ∧
  StopsMinimal bF t (script log) stops ∧
  ∃ a c v, NodesOrd D₀ t r ord x a c v

def StagesNK (pub : PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest) : Prop :=
  wireChecks (bytes b.val) ∧
  ∃ p g msg claim rhs geo cert w root,
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices
        sha pub slices b s (Array.repeat 30#usize Decic.ZERO) = Result.ok (.Ok p, g) ∧
    Relations b p g msg claim rhs geo cert w root ∧
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5
        sha p msg claim rhs geo cert s w = Result.ok (.Ok ()) ∧
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5
        sha b p root s = Result.ok (.Ok ())

private theorem result_bind_ok_inv_tr {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (hxy : (x >>= f) = Result.ok y) : ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases hx : x with
  | vis _ _ => rw [hx, Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
  | div => rw [hx, Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
  | ret a => rw [hx, Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩

private theorem read_state_tail_canon_tr
    (pub : PairForestTerminalStatement24)
    (sem_prefix : Slice Std.U8) (hash : SolanaDigest) (state : Array Std.U8 32#usize)
    (alpha1 : Array AspisV2.aspis_core.field.quintic.Quintic 10#usize)
    (val2 : alloc.vec.Vec AspisV2.aspis_core.field.quintic.Quintic)
    (state1 : Array Std.U8 32#usize)
    (h : (do
      let wide := Array.repeat 17#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO
      let alpha := Array.repeat 10#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO
      let (r, wide1, alpha1') ← AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows sha sem_prefix hash state wide alpha
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let («at», state1', running) := val
        let tail ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sem_prefix { start := «at» }
        let r1 ← AspisV2.aspis_r1_cost_probe.f5w24_format.parse_record_f5 27#u8 tail
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i19 ← lift (Std.Usize.wrapping_mul 4#usize AspisV2.aspis_r1_cost_probe.f5w24_format.COLS)
          let r2 ← AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice val1 i19
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2' =>
            let i20 ← lift (Std.Usize.wrapping_mul 3#usize AspisV2.aspis_r1_cost_probe.f5w24_format.COLS)
            let s19 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice AspisV2.aspis_core.field.quintic.Quintic) val2' { «end» := i20 }
            let (s20, _) ← core.slice.Slice.as_chunks 30#usize s19
            let r3 ← core.array.TryFromSharedArraySlice.try_from 3#usize s20
            let r4 ← core.result.Result.map_err (AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError sha) r3 ()
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r5 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub val3 alpha1' wide1
              let r6 ← core.result.Result.map_err (AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError sha) r5 ()
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let i21 ← lift (Std.Usize.wrapping_mul 3#usize AspisV2.aspis_r1_cost_probe.f5w24_format.COLS)
                let i22 ← lift (Std.Usize.wrapping_add i21 29#usize)
                let mask ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice AspisV2.aspis_core.field.quintic.Quintic) val2' i22
                let q ← Array.index_usize wide1 11#usize
                let q1 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul q val4
                let q2 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.add mask q1
                let b ← core.cmp.PartialEq.ne.trait_default AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic running q2
                if b then Result.ok (core.result.Result.Err AspisV2.aspis_r1_cost_probe.verifier.Error.Semantic)
                else Result.ok (core.result.Result.Ok (alpha1', val2', state1'))
              | core.ops.control_flow.ControlFlow.Break res_ =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array AspisV2.aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec AspisV2.aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame AspisV2.aspis_r1_cost_probe.verifier.Error) res_
            | core.ops.control_flow.ControlFlow.Break res_ =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array AspisV2.aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec AspisV2.aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame AspisV2.aspis_r1_cost_probe.verifier.Error) res_
          | core.ops.control_flow.ControlFlow.Break res_ =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array AspisV2.aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec AspisV2.aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame AspisV2.aspis_r1_cost_probe.verifier.Error) res_
        | core.ops.control_flow.ControlFlow.Break res_ =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array AspisV2.aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec AspisV2.aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame AspisV2.aspis_r1_cost_probe.verifier.Error) res_
      | core.ops.control_flow.ControlFlow.Break res_ =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Array AspisV2.aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec AspisV2.aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize)) (core.convert.FromSame AspisV2.aspis_r1_cost_probe.verifier.Error) res_)
      = Result.ok (core.result.Result.Ok (alpha1, val2, state1))) :
    V2.NKRefine.FoldpinWeights.CanonArrF alpha1 ∧ V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.Pin9VerifierArith.CanonF val2.val := by
  have hrr := V2.NKRefine.FoldpinVerifyRows.read_rows_eq_canon sha sem_prefix hash state
    (Array.repeat 17#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO)
    (Array.repeat 10#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO)
    (V2.NKRefine.FoldpinWeights.array_repeat_allP _ V2.NKRefine.FoldpinWeights.Quintic_ZERO_canon)
    (V2.NKRefine.FoldpinWeights.array_repeat_allP _ V2.NKRefine.FoldpinWeights.Quintic_ZERO_canon)
  dsimp only at h
  rcases result_bind_ok_inv_tr h with ⟨⟨r, wide1, alpha1'⟩, h1, h⟩
  have halpha1' := (hrr.2 r wide1 alpha1' (by rw [← hrr.1]; exact h1)).2.1
  rcases result_bind_ok_inv_tr h with ⟨cf, hcf, h⟩
  cases cf with
  | Break res_ =>
    cases res_ with
    | Ok x => cases x
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
  | Continue val =>
    dsimp only at h
    rcases val with ⟨atp, st1, run⟩
    rcases result_bind_ok_inv_tr h with ⟨tail, _, h⟩
    rcases result_bind_ok_inv_tr h with ⟨r1, _, h⟩
    rcases result_bind_ok_inv_tr h with ⟨cf1, _, h⟩
    cases cf1 with
    | Break res_ =>
      cases res_ with
      | Ok x => cases x
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
    | Continue val1 =>
      dsimp only at h
      rcases result_bind_ok_inv_tr h with ⟨i19, hi19, h⟩
      rcases result_bind_ok_inv_tr h with ⟨r2, hr2, h⟩
      rcases result_bind_ok_inv_tr h with ⟨cf2, hcf2, h⟩
      cases cf2 with
      | Break res_ =>
        cases res_ with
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
          unfold AspisV2.aspis_r1_cost_probe.f5w24_format.COLS at hi19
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
        rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨⟨_, _⟩, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨cf3, _, h⟩
        cases cf3 with
        | Break res_ =>
          cases res_ with
          | Ok x => cases x
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
        | Continue _ =>
          dsimp only at h
          rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
          rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
          rcases result_bind_ok_inv_tr h with ⟨cf4, _, h⟩
          cases cf4 with
          | Break res_ =>
            cases res_ with
            | Ok x => cases x
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
          | Continue _ =>
            dsimp only at h
            rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
            rcases result_bind_ok_inv_tr h with ⟨b, _, h⟩
            split_ifs at h
            · simp at h
            · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨halpha1', hval2'⟩

private theorem read_state_f5_with_slices_canon_tr
    (pub : PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices)
    (sem_prefix : Slice Std.U8) (hash : SolanaDigest)
    (alpha1 : Array AspisV2.aspis_core.field.quintic.Quintic 10#usize)
    (values : alloc.vec.Vec AspisV2.aspis_core.field.quintic.Quintic)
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
  rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
  split_ifs at h
  · simp at h
  · rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
    cases slices with
    | none =>
      dsimp only at h
      rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨cf, _, h⟩
      cases cf with
      | Break res_ =>
        cases res_ with
        | Ok x => cases x
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
      | Continue _ =>
        dsimp only at h
        repeat (first
          | exact read_state_tail_canon_tr pub sem_prefix hash _ alpha1 values state1 h
          | (rcases result_bind_ok_inv_tr h with ⟨p, _, h⟩; try (have _ : _ × _ := p; rcases p with ⟨_, _⟩)))
    | some _ =>
      dsimp only at h
      repeat (first
        | exact read_state_tail_canon_tr pub sem_prefix hash _ alpha1 values state1 h
        | (rcases result_bind_ok_inv_tr h with ⟨p, _, h⟩; try (have _ : _ × _ := p; rcases p with ⟨_, _⟩)))

private theorem PreparedF5W24_from_proof_canon_tr
    (pub : PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices)
    (proof : Slice Std.U8) (hash : SolanaDigest)
    (g g1 : Array Decic 30#usize)
    (val : AspisV2.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24)
    (hood : ∀ i6 i7 s,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OOD = Result.ok i6 →
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE = Result.ok i7 →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i6, «end» := i7 } = Result.ok s →
      V2.NKRefine.FoldpinVerifyCanon.WordsCanon s)
    (h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices sha pub slices proof hash g =
      Result.ok (core.result.Result.Ok val, g1)) :
    V2.NKRefine.FoldpinWeights.CanonArrG g1 ∧
    V2.NKRefine.FoldpinWeights.CanonArrG val.alpha ∧
    V2.NKRefine.Pin9VerifierArith.CanonF val.rho ∧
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
  rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
  rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
  rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
  rcases result_bind_ok_inv_tr h with ⟨sem_prefix, _, h⟩
  rcases result_bind_ok_inv_tr h with ⟨r, hr, h⟩
  rcases result_bind_ok_inv_tr h with ⟨cf, hcf, h⟩
  cases cf with
  | Break res_ =>
    dsimp only at h
    rcases result_bind_ok_inv_tr h with ⟨r1, hr1, h⟩
    cases res_ with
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
    have ⟨_, hvals_can⟩ := read_state_f5_with_slices_canon_tr pub slices sem_prefix hash point values state hr
    rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
    rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
    rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
    rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
    rcases result_bind_ok_inv_tr h with ⟨r27, _, h⟩
    rcases result_bind_ok_inv_tr h with ⟨o, ho, h⟩
    cases o with
    | none => simp at h
    | some vz =>
      dsimp only at h
      rcases vz with ⟨z, state1⟩
      rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨i6, hi6, h⟩
      rcases result_bind_ok_inv_tr h with ⟨i7, hi7, h⟩
      rcases result_bind_ok_inv_tr h with ⟨ood_bytes, hood_s, h⟩
      have hood_can := hood i6 i7 ood_bytes hi6 hi7 hood_s
      rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨s2, _, h⟩
      rcases result_bind_ok_inv_tr h with ⟨o1, ho1, h⟩
      cases o1 with
      | none => simp at h
      | some v1 =>
        dsimp only at h
        have hv1_can := V2.NKRefine.FoldpinVerifyCanon.Decic_from_le_bytes_canon s2 v1 ho1
        rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨round0, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨folded_and_r1, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨_, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨t, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨⟨g1', t1⟩, hgt1, h⟩
        have hg1_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_sample_affine_g_canon sha t 30#u8 ood_bytes (g1', t1) hgt1
        rcases result_bind_ok_inv_tr h with ⟨s3, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨⟨kappa, t2⟩, hkt2, h⟩
        have hkap_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_f_canon sha t1 31#u8 s3 false (kappa, t2) hkt2
        rcases result_bind_ok_inv_tr h with ⟨⟨alpha0, t3⟩, ha0, h⟩
        have ha0_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_g_canon sha t2 32#u8 round0 false (alpha0, t3) ha0
        rcases result_bind_ok_inv_tr h with ⟨⟨alpha1, t4⟩, ha1, h⟩
        have ha1_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_g_canon sha t3 33#u8 folded_and_r1 false (alpha1, t4) ha1
        rcases result_bind_ok_inv_tr h with ⟨⟨r3, t5⟩, _, h⟩
        rcases result_bind_ok_inv_tr h with ⟨cf1, _, h⟩
        cases cf1 with
        | Break res_ =>
          dsimp only at h
          rcases result_bind_ok_inv_tr h with ⟨r4, hr4, h⟩
          cases res_ with
          | Ok x => cases x
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, Aeneas.Std.bind_tc_ok, Result.ok.injEq] at hr4
            subst hr4; simp at h
        | Continue val1 =>
          dsimp only at h
          rcases result_bind_ok_inv_tr h with ⟨s4, _, h⟩
          rcases result_bind_ok_inv_tr h with ⟨⟨rho, t6⟩, hrho, h⟩
          have hrho_can := V2.NKRefine.FoldpinVerifyCanon.TranscriptF5_scalar_f_canon sha t5 35#u8 s4 false (rho, t6) hrho
          rcases result_bind_ok_inv_tr h with ⟨claim, hclaim, h⟩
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
          exact ⟨hg1_can, halpha_can, hrho_can, hclaim_can⟩

theorem stages_suffice_nk (pub : PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (stages : StagesNK pub slices b s) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub slices b s =
      Result.ok (.Ok ()) := by
  rw [solana_digest_pin8_eq_sha]
  obtain ⟨wire,p,g,msg,claim,rhs,geo,cert,w,root,prep,rel,fin,trees⟩ := stages
  obtain ⟨head,scan⟩ := (wire_pass b).mpr wire
  unfold Relations sectionAt at rel
  obtain ⟨hints,opens,proj,joint,lhs,r0,d0,first,r1,d1,folded,arr,
      eh,eg,ew,eo,ej,ek,eline,e0,ed0,ea,e1,ed1,eb,em,ec,ef,ear,er⟩ := rel
  have hinv := V2.NKRefine.Pin9VerifierScan.checked_geometry_f5_inverses_canon p.queries hints geo eg
  have hopen := V2.NKRefine.Pin9VerifierScan.canonical_scan_f5_folded_canon b opens _ _
    openings_start nodes_start eo scan
  have hc1c2 := V2.NKRefine.Pin9VerifierScan.canonical_scan_f5_c1c2_canon b opens _ _
    openings_start nodes_start eo scan
  obtain ⟨⟨w_i0, w_i1, w_s0, hw_i0, hw_i1, hw_s0, hw_c0⟩,
          ⟨w_i2, w_i3, w_s1, hw_i2, hw_i3, hw_s1, hw_c1⟩⟩ := canonical_scan_f5_words_ex_nk b scan
  have hwi0_eq : w_i0 = 8040#usize := by rw [ood_start, Result.ok.injEq] at hw_i0; exact hw_i0.symm
  have hwi1_eq : w_i1 = 10120#usize := by rw [folded_start, Result.ok.injEq] at hw_i1; exact hw_i1.symm
  have hwi2_eq : w_i2 = 10152#usize := by rw [round1_start, Result.ok.injEq] at hw_i2; exact hw_i2.symm
  have hwi3_eq : w_i3 = 12952#usize := by rw [openings_start, Result.ok.injEq] at hw_i3; exact hw_i3.symm
  have hoff_inact : AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE = Result.ok 9840#usize := by
    simp only [AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_ENDPOINTS_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_POINTS,
      AspisV2.aspis_r1_cost_probe.f5w24_format.COLS,
      AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES, ood_start, bind_ok,
      usize_mul_result 3#usize 30#usize 90#usize (by simp),
      usize_mul_result 90#usize 20#usize 1800#usize (by simp)]
    exact usize_add_result 8040#usize 1800#usize 9840#usize rfl
  have hood : ∀ i6 i7 s',
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OOD = Result.ok i6 →
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE = Result.ok i7 →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
        { start := i6, «end» := i7 } = Result.ok s' →
      V2.NKRefine.FoldpinVerifyCanon.WordsCanon s' := by
    intro i6 i7 s' hi6 hi7 hs'
    have hi6_eq : i6 = 8040#usize := by rw [ood_start, Result.ok.injEq] at hi6; exact hi6.symm
    have hi7_eq : i7 = 9840#usize := by rw [hoff_inact, Result.ok.injEq] at hi7; exact hi7.symm
    exact wordsCanon_of_parent_range_nk hw_c0 hw_s0 hs'
      (by rw [hwi0_eq, hi6_eq]) (by rw [hwi1_eq, hi7_eq]; decide) (by rw [hwi0_eq, hi6_eq]; simp)
  have ⟨hg1_can, halpha_can, hrho_can, hclaim_can⟩ :=
    PreparedF5W24_from_proof_canon_tr pub slices b s _ g p hood prep
  have hpw := V2.NKRefine.FoldpinWeights.powers_f_eq_canon 21#usize p.rho hrho_can
  have ew_pin9 := hpw.1.trans ew
  have hw_can := hpw.2 w ew_pin9
  have ⟨hcircle_can, hline_can⟩ := V2.NKRefine.FoldpinVerifyBase.projected_f5_ok_canon w geo hinv proj ej
  have hjb := V2.NKRefine.FoldpinVerifyBase.joint_base_g_eq_canon opens g proj.circle hc1c2 hg1_can hcircle_can
  have ek_pin9 := hjb.1.trans ek
  have hjoint_can := hjb.2 joint ek
  have hline_deref : V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.FoldpinWeights.CanonArrF (alloc.vec.Vec.deref proj.line).val := by
    simpa [alloc.vec.Vec.deref, Slice.from_val] using hline_can
  have eline_pin9 := (V2.NKRefine.FoldpinVerifyHelpers.line_sums_and_cubic_g_eq_canon
    opens p.queries geo w (alloc.vec.Vec.deref proj.line) p.alpha joint
    hopen hinv hw_can hline_deref halpha_can hjoint_can).1.trans eline
  have hr0_can : V2.NKRefine.FoldpinVerifyCanon.WordsCanon r0 :=
    wordsCanon_of_parent_range_nk hw_c0 hw_s0 e0 (by rw [hwi0_eq]; decide) (by rw [hwi1_eq]) (by rw [hwi0_eq]; decide)
  have hd0_can := V2.NKRefine.FoldpinWeights.array_index_allP halpha_can 0#usize d0 ed0
  have hfr0 := V2.NKRefine.FoldpinVerifyHelpers.finish_relation_round_g_eq_canon r0 d0 p.claim hr0_can hd0_can hclaim_can
  have ea_pin9 := hfr0.1.trans ea
  have hfirst_can := hfr0.2 first ea
  have hr1_can : V2.NKRefine.FoldpinVerifyCanon.WordsCanon r1 :=
    wordsCanon_of_parent_range_nk hw_c1 hw_s1 e1 (by rw [hwi2_eq]) (by rw [hwi3_eq]; decide) (by rw [hwi2_eq]; simp)
  have hd1_can := V2.NKRefine.FoldpinWeights.array_index_allP halpha_can 1#usize d1 ed1
  have eb_pin9 := (V2.NKRefine.FoldpinVerifyHelpers.finish_relation_round_g_eq_canon r1 d1 first hr1_can hd1_can hfirst_can).1.trans eb
  have same := (decic_test lhs lhs).mpr rfl
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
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
    eq_aspis_r1_cost_probe_f5w24_format_CERTIFICATE_BYTES]
  simp only [head,scan,prep,geo_start,openings_start,nodes_start,
    round0_start,folded_start,round1_start,final_start,cert_start,cert_size,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.uncurry,eh,eg,ew_pin9,eo,
    V2.NKRefine.Pin9VerifierScan.projected_f5_eq_of_inverses_canon w geo hinv,
    ej,ek_pin9,eline_pin9,same,
    Bool.false_eq_true,↓reduceIte,e0,ed0,ea_pin9,e1,ed1,eb_pin9,em,bind_lift,cert_end,ec,fin,ef,ear,er,trees]

variable {H : Bytes → Block} {pub : PairForestTerminalStatement24}
  {o : Option CanonicalPublicSlices} {pay : Payment.Public} {env : Envelope}
  {b : Slice U8} {s : SolanaDigest} {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops}

/-- Reverse verifier completeness for V2-PIN-8 (`AspisV2Pin8`, `a99cc563`):
for every consistent ordered trace `t` satisfying `TraceSound (Pin8Wire.pin8H H) t`
and `WireAcceptanceNK`, `AspisV2Pin8...verify_unobserved_with_slices` returns
`Result.ok (.Ok ())`. -/
theorem verifier_ok_of_wire_nk {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D₀ pack₀ t log i).isSome}
    (h : SHA H) (ht : TraceSound (pin8H H) t)
    (inputs : InputBytesMatch pub o (publicBytes pay env))
    (valid : StatementValid pub) (stmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    (drop : DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (ord : OrderedStates t Q) (unique : Uncontested bF t Q)
    (accept : WireAcceptanceNK log success leaves pay env (bytes b.val) claims stops) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub o b s =
      Result.ok (.Ok ()) := by
  obtain ⟨⟨parsed,_,first,second,checks⟩,minimal,a,c,v,nodes⟩ := accept
  obtain ⟨z,ok⟩ := Option.ne_none_iff_exists'.mp parsed
  have wire := parseProof_implies_wireChecks ok
  have len : b.val.length = 65372 := by simpa [Refine.bytes] using wire.1.1
  obtain ⟨p,g,ep,prep⟩ := from_proof_with_slices_nk_rev (D := D₀) (layout := v2Layout)
    (success := success) (leaves := leaves) rfl H h ht inputs valid stmt alloc.semantic
    drop chunks ord unique ok minimal s checks.semantic checks.distinct
  obtain ⟨msg,claim,rhs,geo,cert,w,root,rel⟩ := relations_rev_v2 H ok prep nodes checks.check
  have fin := final_sumcheck_checks_f5_nk_rev_v2 H h ht ord unique ok alloc.equality alloc.weights
    slices widen factor prep rel first second checks.final s
  have trees := merged_merkle_nk_rev h ht (by omega) prep rel.root_bytes nodes s
  exact stages_suffice_nk pub o b s
    ⟨wire,p,g,msg,claim,rhs,geo,cert,w,root,ep,rel.rel,fin,trees⟩

#print axioms stages_suffice_nk
#print axioms verifier_ok_of_wire_nk
end
end V2.Complete9.RevNK
