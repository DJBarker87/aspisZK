import AspisDigSemanticSampleValues

/-! Successful-source sample and array-update projection for a semantic round.
The emitted arithmetic and boundary checks stay in the success antecedent. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Arbitrary-round source projection, retaining the emitted cast and wrapping
row expression. The selected ten callers specialize it to rows 15..24. -/
theorem semantic_round_values (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round =
      .ok (.Ok (running',alpha',out))) :
    ∃ q : aspis_core.field.QM31,
      CanonQM31 q ∧
      absQM31 q = R0P.SemSource.qm31Sample
        (recordBlock H p (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) t) ∧
      Array.update alpha round q = .ok alpha' := by
  unfold r1_semantic.semantic_round at h
  simp only [lift,bind_tc_eq,bind_ok] at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok vr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
    obtain ⟨r1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
      obtain ⟨boundary,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      obtain ⟨b,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      split at h
      · have he := Result.ok_injective h
        cases he
      · obtain ⟨⟨r2,t1⟩,hs,h⟩ := Relation.bind_ok_inv _ _ _ h
        cases r2 with
        | Err e =>
          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok q =>
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
          obtain ⟨a1,ha,h⟩ := Relation.bind_ok_inv _ _ _ h
          obtain ⟨value,_,h⟩ := Relation.bind_ok_inv _ _ _ h
          have he := Result.ok_injective h
          have eq : a1 = alpha' := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj he)).2).1
          obtain ⟨hc,hv⟩ := semantic_success_value H t t1 vr q hs
          rw [validated_record_success p _ vr hr] at hv
          exact ⟨q,hc,hv,ha.trans (congrArg Result.ok eq)⟩

#print axioms semantic_round_values
end AspisRefine.SemanticTranscript
end
