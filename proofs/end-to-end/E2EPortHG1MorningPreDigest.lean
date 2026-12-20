import E2EPortHG1MorningPostScratch

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReplyBit

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Parser AspisRefine.Stage2

attribute [local instance] Classical.propDecidable

private abbrev transcriptLength (bytes : alloc.vec.Vec U8) :=
  core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len (alloc.vec.Vec.deref bytes))

/-- Carry a returned rejection or an outer stop from the actual source
parser, public serializer, or public transcript length conversion. -/
def preDigestStop (pub : Join.Public) (view : verifier.View) : Option (Result Unit) :=
  match (r1_wire.Prefix.parse view.semantic).match with
  | .ok (.Ok _) =>
    match (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub).match with
    | .ok (.Ok bytes) =>
      match (transcriptLength bytes).match with
      | .ok (.Ok _) => none
      | .ok (.Err _) => some (.ok ())
      | .vis (.fail e) _ => some (.fail e)
      | .div => some .div
    | .ok (.Err _) => some (.ok ())
    | .vis (.fail e) _ => some (.fail e)
    | .div => some .div
  | .ok (.Err _) => some (.ok ())
  | .vis (.fail e) _ => some (.fail e)
  | .div => some .div

private theorem semantic_wire_stop (H : Oracle) (pub : Join.Public)
    (view : verifier.View) (status : Result Unit)
    (stopped : preDigestStop pub view = some status) :
    ∃ err : r1_wire.Error, r1_semantic.verify_unobserved (dig H) pub view.semantic () =
      Aeneas.Std.bind status (fun _ => .ok (.Err err)) := by
  unfold preDigestStop at stopped
  rw [verify_unobserved_prefix_factor]
  rcases AspisE2E.PoolCostF.result_trichotomy (r1_wire.Prefix.parse view.semantic) with
    ⟨result, parsed⟩ | ⟨err, failed⟩ | diverged
  · rw [parsed, Result.match.ok] at stopped
    rw [parsed, bind_ok]
    cases result with
    | Err err =>
      cases Option.some.inj stopped
      exact ⟨err, by simp only [bind_ok]⟩
    | Ok parsedPrefix =>
      unfold semanticAfterPrefix r1_semantic.public_transcript
      rcases AspisE2E.PoolCostF.result_trichotomy
          (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub) with
        ⟨serial, written⟩ | ⟨err, failed⟩ | diverged
      · rw [written, Result.match.ok] at stopped
        cases serial with
        | Err err =>
          cases Option.some.inj stopped
          exact ⟨.Public, by
            simp only [written, bind_ok, core.result.Result.map_err, bind_tc_eq,
              r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]⟩
        | Ok bytes =>
          simp only [written, bind_ok, core.result.Result.map_err,
            core.result.Result.Insts.CoreOpsTry.branch]
          unfold r1_wire.SemanticTranscript.new
          dsimp only
          rcases AspisE2E.PoolCostF.result_trichotomy (transcriptLength bytes) with
            ⟨len, casted⟩ | ⟨err, failed⟩ | diverged
          · simp only [casted, Result.match.ok] at stopped
            simp only [transcriptLength] at casted
            rw [casted, bind_ok]
            cases len with
            | Ok _ => cases stopped
            | Err err =>
              cases Option.some.inj stopped
              exact ⟨.Public, by
                simp only [bind_ok, bind_tc_eq, core.result.Result.map_err,
                  r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]⟩
          · simp only [failed, Result.match.fail] at stopped
            cases Option.some.inj stopped
            simp only [transcriptLength] at failed
            exact ⟨.Public, by simp only [failed, bind_fail]⟩
          · simp only [diverged, Result.match.div] at stopped
            cases Option.some.inj stopped
            simp only [transcriptLength] at diverged
            exact ⟨.Public, by simp only [diverged, bind_div]⟩
      · simp only [failed, Result.match.fail] at stopped
        cases Option.some.inj stopped
        exact ⟨.Public, by simp only [failed, bind_fail]⟩
      · simp only [diverged, Result.match.div] at stopped
        cases Option.some.inj stopped
        exact ⟨.Public, by simp only [diverged, bind_div]⟩
  · simp only [failed, Result.match.fail] at stopped
    cases Option.some.inj stopped
    exact ⟨.Public, by simp only [failed, bind_fail]⟩
  · simp only [diverged, Result.match.div] at stopped
    cases Option.some.inj stopped
    exact ⟨.Public, by simp only [diverged, bind_div]⟩

/-- The actual post-View continuation propagates these fixed outer stops
unchanged and maps either returned wire error to the original Semantic tag. -/
theorem preparePackedView_preDigestStop (H : Oracle) (pub : Join.Public)
    (view : verifier.View) (hook : verifier.candidate.one_tx.Hook) (g : PrepareWeights)
    (status : Result Unit) (stopped : preDigestStop pub view = some status) :
    preparePackedView (dig H) pub () hook g view =
      Aeneas.Std.bind status (fun _ => .ok (.Err verifier.Error.Semantic, g)) := by
  obtain ⟨err, run⟩ := semantic_wire_stop H pub view status stopped
  unfold preparePackedView
  rw [run]
  rcases AspisE2E.PoolCostF.result_trichotomy status with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
  · simp only [bind_tc_eq, bind_ok, core.result.Result.map_err,
      verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · simp only [bind_fail]
  · simp only [bind_div]

/-- Source verdict stop prior to SHA, with the View obtained from the
original successful scratch path. Outer failure and divergence survive
exactly, while a source wire rejection returns Semantic. -/
theorem verify_unobserved_postScratchStop (proof : Slice U8) (admit : PackedCallerAdmitted proof)
    (scratch : alloc.vec.Vec U8)
    (allocated : aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8 = .ok (.Ok scratch)) :
    ∃ view : verifier.View, view.semantic.val.length = 13831 ∧
      ∀ (pub : Join.Public) (status : Result Unit), preDigestStop pub view = some status →
        ∀ H : Oracle, verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () =
          Aeneas.Std.bind status (fun _ => .ok (.Err verifier.Error.Semantic)) := by
  obtain ⟨view, length, cut⟩ := prepare_packed_postScratch proof admit scratch allocated
  refine ⟨view, length, ?_⟩
  intro pub status stopped H
  unfold verifier.candidate.one_tx.verify_unobserved verifier.candidate.one_tx.verify_hooked
  simp only [admit.1, admit.2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    verifier.candidate.one_tx.Hook.note]
  rw [cut H pub _ _, preparePackedView_preDigestStop H pub view _ _ status stopped]
  rcases AspisE2E.PoolCostF.result_trichotomy status with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
  · simp only [Aeneas.Std.uncurry, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · simp only [bind_fail]
  · simp only [bind_div]

private abbrev verifierScratch := aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8

/-- The scratch and View are selected from the exact source equations.
The result depends only on the public input, proof, and emitted source
setup. No oracle value is available to this classifier. -/
def preDigestRawStop (pub : Join.Public) (proof : Slice U8) : Option RawVerifierResult :=
  if admission : PackedCallerAdmitted proof ∧ ∃ scratch, verifierScratch = .ok (.Ok scratch) then
    let scratch := Classical.choose admission.2
    let cut := verify_unobserved_postScratchStop proof admission.1 scratch (Classical.choose_spec admission.2)
    (preDigestStop pub (Classical.choose cut)).map fun status =>
      Aeneas.Std.bind status (fun _ => .ok (.Err verifier.Error.Semantic))
  else none

theorem preDigestRawStop_exact (H : Oracle) (pub : Join.Public) (proof : Slice U8)
    (raw : RawVerifierResult) (stopped : preDigestRawStop pub proof = some raw) :
    verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () = raw := by
  unfold preDigestRawStop at stopped
  split at stopped
  · rename_i admission
    dsimp only at stopped
    obtain ⟨status, stop, rfl⟩ := Option.map_eq_some_iff.mp stopped
    exact (Classical.choose_spec (verify_unobserved_postScratchStop proof admission.1
      (Classical.choose admission.2) (Classical.choose_spec admission.2))).2 pub status stop H
  · cases stopped

#print axioms preparePackedView_preDigestStop
#print axioms verify_unobserved_postScratchStop
#print axioms preDigestRawStop_exact
end AspisE2E.PortH.G1.ReplyBit
