import AspisDigVerifiedClaimSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open Relation

 theorem claims_decode_fields (p : r1_wire.Prefix)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (h : r1_semantic.claims p = .ok (.Ok claims)) :
    ∃ vr c0 c1 c2,
      r1_wire.Prefix.validated_record p 25#u8 = .ok (.Ok vr) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr 0#usize = .ok (.Ok c0) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr 29#usize = .ok (.Ok c1) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr 58#usize = .ok (.Ok c2) ∧
      ∀ j : Fin 3, arrayAt claims j = ![c0,c1,c2] j := by
  unfold r1_semantic.claims at h
  obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  | Ok vr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
    obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
    | Ok vec =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
      obtain ⟨box,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
      | Ok seed =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
        obtain ⟨r,h0,h⟩ := bind_ok_inv _ _ _ h
        cases r with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
        | Ok c0 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
          rw [Array.index_mut_usize,array_index_at seed 0#usize (by scalar_tac)] at h
          simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok,uncurry] at h
          obtain ⟨r,h1,h⟩ := bind_ok_inv _ _ _ h
          cases r with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
          | Ok c1 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
            rw [Array.index_mut_usize,array_index_at _ 1#usize (by scalar_tac)] at h
            simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok,uncurry] at h
            obtain ⟨r,h2,h⟩ := bind_ok_inv _ _ _ h
            cases r with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
            | Ok c2 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
              rw [array_update_at _ 2#usize (by scalar_tac),bind_ok] at h
              have e := core.result.Result.Ok.inj (Result.ok_injective h)
              subst claims
              refine ⟨vr,c0,c1,c2,hr,h0,h1,h2,?_⟩
              intro j
              fin_cases j <;> simp [arrayAt_set]

#print axioms claims_decode_fields
end AspisRefine.Messages
end
