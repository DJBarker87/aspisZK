import R2LS57Stage6Entry
import R2LS7Entry

/-!
# `built.columns = columns` for the Stage 7 emitted continuation (`R2LS57BuiltColumns`)

If `stage7EmittedCont … columns … = ok (.Ok built, b)` then `built.columns = columns` and
`b = backend2`: the `.Ok` branch of `stage7EmittedCont` can only come from `buildHelperTail`,
whose only `.Ok` result is the literal `BuiltSemantics` with `columns := columns` and
`commitments2` unchanged. All other branches of both programs return `.Err`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.R2L PTOP.R2L.B3 PTOP.R2L.Gm PTOP.R2L.S7

/-- `from_residual` of an `Err` residual yields an `Err`, never `Ok built`. -/
private theorem fromResidual_not_ok {B : Type}
    (residual : core.result.Result Never r1_wire.Error)
    (b : B) (built : host_semantic.BuiltSemantics Hash) (b' : B)
    (h : (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
      ok (r, b)) = ok (.Ok built, b')) : False := by
  cases residual with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok x => cases x

theorem buildHelperTail_ok_columns
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (val37 : r1_wire.SemanticTranscript Hash) (bytes16 : alloc.vec.Vec U8)
    (val38 : (Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
    (built : host_semantic.BuiltSemantics Hash) (b : prover.Backend Hash)
    (h : buildHelperTail columns variant commitments2 val4 val6 val12 val14 val16 val18 val20 val22
      val24 val26 val28 val30 val32 val34 val36 val val10 val37 bytes16 val38 =
      ok (.Ok built, b)) :
    built.columns = columns ∧ b = commitments2 := by
  obtain ⟨alpha, q⟩ := val38
  unfold buildHelperTail at h
  obtain ⟨r26, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf23, _, h⟩ := I1.bind_returns _ _ _ h
  cases cf23 with
  | Break residual => exact (fromResidual_not_ok residual _ built b h).elim
  | Continue val39 =>
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf24, _, h⟩ := I1.bind_returns _ _ _ h
    cases cf24 with
    | Break residual => exact (fromResidual_not_ok residual _ built b h).elim
    | Continue val40 =>
      obtain ⟨⟨r28, val41⟩, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨cf25, _, h⟩ := I1.bind_returns _ _ _ h
      cases cf25 with
      | Break residual => exact (fromResidual_not_ok residual _ built b h).elim
      | Continue val42 =>
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨cf26, _, h⟩ := I1.bind_returns _ _ _ h
        cases cf26 with
        | Break residual => exact (fromResidual_not_ok residual _ built b h).elim
        | Continue val43 =>
          obtain ⟨⟨r30, val44⟩, _, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨cf27, _, h⟩ := I1.bind_returns _ _ _ h
          cases cf27 with
          | Break residual => exact (fromResidual_not_ok residual _ built b h).elim
          | Continue val45 =>
            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
            obtain ⟨b2, _, h⟩ := I1.bind_returns _ _ _ h
            by_cases hb2 : b2 = true
            · subst hb2; simp at h
            · have hb2' : b2 = false := by simpa using hb2
              subst hb2'
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq,
                core.result.Result.Ok.injEq] at h
              obtain ⟨hbuilt, hb⟩ := h
              subst hbuilt
              exact ⟨rfl, hb.symm⟩

#print axioms buildHelperTail_ok_columns

theorem stage7EmittedCont_ok_columns
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (backend2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (tr15 : r1_wire.SemanticTranscript Hash)
    (bytes15 : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (built : host_semantic.BuiltSemantics Hash) (b : prover.Backend Hash)
    (h : stage7EmittedCont pub columns dc backend2
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      val val10 tr15 bytes15 initial_claim = ok (.Ok built, b)) :
    built.columns = columns ∧ b = backend2 := by
  unfold stage7EmittedCont at h
  obtain ⟨⟨r25, val37, bytes16⟩, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf22, _, h⟩ := I1.bind_returns _ _ _ h
  cases cf22 with
  | Break residual =>
    dsimp only at h
    exact (fromResidual_not_ok residual _ built b h).elim
  | Continue val38 =>
    dsimp only at h
    exact buildHelperTail_ok_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

#print axioms stage7EmittedCont_ok_columns

end PTOP.R2L.S57
end
