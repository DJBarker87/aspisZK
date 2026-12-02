import PublicFields36b
import I3FeeCanonS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem array_to_slice_val36 {α : Type} {n : Usize} (a : Array α n) : (Array.to_slice a).val = a.val := by simp [Array.val_to_slice]
theorem array_make_val36 {α : Type} (n : Usize) (l : List α) (h : l.length = n.val) : (Array.make n l h).val = l := by simp [Array.make]

set_option hygiene false in
macro "ptry " x:ident v:ident : tactic => `(tactic|
  (obtain ⟨_cf, _hcf, _hn⟩ := I1.bind_returns _ _ _ h
   clear h
   have h := _hn
   clear _hn
   rcases $x:ident with $v:ident | _e
   on_goal 2 =>
     (exfalso
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at _hcf
      have _e2 := Result.ok_injective _hcf
      subst _e2
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        bind_ok, bind_tc_ok] at h)
   simp only [core.result.Result.Insts.CoreOpsTry.branch] at _hcf
   have _e2 := Result.ok_injective _hcf
   subst _e2
   try dsimp only at h))

set_option hygiene false in
macro "pstep" : tactic => `(tactic| first
  | (obtain ⟨⟨_r, _o⟩, _hx, _hn⟩ := I1.bind_returns _ _ _ h
     clear h
     have h := _hn
     clear _hn
     ptry _r _v
     first
     | (have _cf := fields_canon36 _ _ _ _ _hx rfl
        try simp only [array_to_slice_val36, array_make_val36] at _cf)
     | have _cf := frontier_canon36 _ _ _ _ _hx rfl)
  | (obtain ⟨_y, _hy, _hn⟩ := I1.bind_returns _ _ _ h
     clear h
     have h := _hn
     clear _hn
     try (have _e := Result.ok_injective _hy; subst _e)))

/-- Every `Ok` return of the emitted `public_bytes` means each M31 value it serialises is canonical (`value >= P` is an
`Err Public`).  `sp` is the semantic public that `public_bytes` itself computes (`semantic pub = ok sp`). -/
theorem public_fields_canon36 (pub : r0.Public) (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp)
    (bytes : alloc.vec.Vec U8) (h : r0.Public.public_bytes pub = ok (core.result.Result.Ok bytes)) :
    DigestPublicCanonicalS7 sp ∧ CanonM31 sp.asset_id ∧ CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) := by
  unfold r0.Public.public_bytes at h
  obtain ⟨p, hp, h⟩ := I1.bind_returns _ _ _ h
  have hpe : p = sp := Result.ok_injective (hp.symm.trans hsp)
  subst hpe
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases cf with a | residual
  swap
  · exfalso
    rcases residual with x | e
    · cases x
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
  have hfee : aspis_statement.pool_v1.payment_relation.validate_fee p.fee_amount p.fee_payout_token_account =
      ok (core.result.Result.Ok ()) := by
    rcases r with u | e
    · cases u; exact hr
    · exfalso
      simp [core.result.Result.map_err,
        r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError,
        r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch] at hr1
      subst hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  have fee_c := fee_canon_of_validate_fee _ _ hfee
  simp only [] at h
  split at h
  all_goals
    repeat' (first | pstep | (split at h))
  all_goals
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  all_goals first
    | exact fee_c
    | assumption
    | (have e := ‹p.recipient = some _›
       intro a ha; rw [e] at ha; cases ha; assumption)
    | (have e := ‹p.recipient = none›
       intro a ha; rw [e] at ha; cases ha)
    | exact ‹∀ q ∈ [p.asset_id], CanonM31 q› _ (List.mem_singleton_self _)
    | (rw [‹p.withdrawal_amount = none›]; show CanonM31 0#u32; unfold CanonM31; simp [P])
    | (rw [‹p.withdrawal_amount = some _›]; exact ‹∀ q ∈ [_], CanonM31 q› _ (List.mem_singleton_self _))

#print axioms public_fields_canon36
end I3
