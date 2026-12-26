import Attempt9
import Prefix9
import Inversion9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal V2.ProverRefine4
open aspis_statement.pool_v1.f5w24_types f5w24_prover
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem preserved (l h : SharedLoPoints) (u : HelpersIn) (a : SumIn) {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H) :
    sumInput inst hash stmt l h u = Result.ok (.Ok a) →
      a.dc = u.dc ∧ a.cols.d = u.d ∧ a.cols.base = u.base := by
  intro run
  unfold sumInput beforeSum at run
  iterate 14
    obtain ⟨v,_,run⟩ := V2.Prover8.Term.bind_result run
  cases v
  case Break r _ =>
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  iterate 4
    obtain ⟨v,_,run⟩ := V2.Prover8.Term.bind_result run
  cases v
  case Break r _ =>
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  iterate 4
    obtain ⟨v,_,run⟩ := V2.Prover8.Term.bind_result run
  cases v
  case Break r _ =>
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  iterate 4
    obtain ⟨v,_,run⟩ := V2.Prover8.Term.bind_result run
  cases v
  case Break r _ =>
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  iterate 16
    obtain ⟨v,_,run⟩ := V2.Prover8.Term.bind_result run
  cases v
  case Break r _ =>
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  iterate 4
    obtain ⟨v,_,run⟩ := V2.Prover8.Term.bind_result run
  cases v
  case Break r _ =>
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  iterate 3
    obtain ⟨v,_,run⟩ := V2.Prover8.Term.bind_result run
  cases v
  case Break r _ =>
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  iterate 5
    obtain ⟨v,_,run⟩ := V2.Prover8.Term.bind_result run
  cases v
  case Break r _ =>
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨wide,_,run⟩ := V2.Prover8.Term.bind_result run
  have eq := core.result.Result.Ok.inj (Result.ok_injective run)
  subst a
  exact ⟨rfl,rfl,rfl⟩

#print axioms preserved
end
end V2.Prover9
