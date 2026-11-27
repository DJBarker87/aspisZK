import AspisDigSemanticPrefixState

/-! Successful source state projections for the ten relation-polynomial
semantic rows. No arithmetic or boundary identity is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Arbitrary-round source projection, retaining the emitted cast and wrapping
row expression. The selected ten callers specialize it to rows 15..24. -/
theorem semantic_round_success (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round =
      .ok (.Ok (running',alpha',out))) :
    out = prefixStep H p t (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) := by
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
          obtain ⟨a1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
          obtain ⟨value,_,h⟩ := Relation.bind_ok_inv _ _ _ h
          have he := Result.ok_injective h
          have hout : t1 = out := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj he)).2).2
          subst out
          have et := (semantic_success H t t1 vr q hs).2
          rw [validated_record_success p _ vr hr] at et
          exact et


/-- Selected round indices fit the U8 cast and the row increment without
wrapping, independently of platform word width. -/
theorem semantic_round_row (round : Usize) (h : round.val < 10) :
    (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val = 15 + round.val := by
  rw [U8.wrapping_add_val_eq,UScalar.cast_val_eq]
  simp only [UScalar.size_def,UScalarTy.U8_numBits_eq,Nat.reducePow]
  change (15 + round.val % 256) % 256 = 15 + round.val
  rw [Nat.mod_eq_of_lt (by omega : round.val < 256)]
  exact Nat.mod_eq_of_lt (by omega)

#print axioms semantic_round_row
#print axioms semantic_round_success
end AspisRefine.SemanticTranscript
end
