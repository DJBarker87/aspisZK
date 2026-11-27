import AspisSecondFoldRecord
import AspisResultTupleCut

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- Successful fold_sums exposes the actual second-fold chain. Earlier
stages remain opaque and are eliminated only through their returned success.
No model arithmetic or canonicality is a premise of this control-flow cut. -/
theorem second_fold_cut (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry) (hook : Hook)
    (sums : FoldSums) (h : fold_sums openings queries rho alpha g geometry hook = .ok (.Ok sums)) :
    ∃ c fresh second right a values,
      coefficients rho geometry = .ok (.Ok c) ∧ EbyKDot.new = .ok fresh ∧
      second_fold openings queries c geometry (Array.make 4#usize [fresh,fresh,fresh,fresh]) fresh =
        .ok (.Ok (),second,right) ∧ Array.index_usize alpha 1#usize = .ok a ∧
      finish_e4 second = .ok values ∧ cubic a values = .ok sums.rhs2 := by
  unfold fold_sums at h
  simp only [bind_tc_eq,final_opening_size,bind_ok,bind_lift] at h
  split at h
  · simp at h
  ·
    try dsimp! only at h
    rw [second_bind_eq_ok_iff] at h
    obtain ⟨rc,hc,h⟩ := h
    cases rc with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok c =>
      try simp! only [coefficients.match_2,Prod.casesOn,bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
      try dsimp! only at h
      rw [second_bind_eq_ok_iff] at h
      obtain ⟨fresh,hfresh,h⟩ := h
      try dsimp! only at h
      rw [second_bind_eq_ok_iff] at h
      obtain ⟨rb,hb,h⟩ := h
      cases rb with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok base =>
        try simp! only [coefficients.match_2,Prod.casesOn,bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
        try dsimp! only at h
        rw [second_bind_eq_ok_iff] at h
        obtain ⟨⟨rf,first⟩,hfirst,h⟩ := h
        cases rf with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok u =>
          try simp! only [coefficients.match_2,Prod.casesOn,bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
          cases u
          try dsimp! only at h
          rw [second_bind_eq_ok_iff] at h
          obtain ⟨rx0,hx0,h⟩ := h
          cases rx0 with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok x0 =>
            try simp! only [coefficients.match_2,Prod.casesOn,bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
            try dsimp! only at h
            rw [second_bind_eq_ok_iff] at h
            obtain ⟨rx1,hx1,h⟩ := h
            cases rx1 with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
            | Ok x1 =>
              try simp! only [coefficients.match_2,Prod.casesOn,bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
              try dsimp! only at h
              rw [second_bind_eq_ok_iff] at h
              obtain ⟨rx2,hx2,h⟩ := h
              cases rx2 with
              | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
              | Ok x2 =>
                try simp! only [coefficients.match_2,Prod.casesOn,bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
                try dsimp! only at h
                rw [second_bind_eq_ok_iff] at h
                obtain ⟨⟨re,first1⟩,hext,h⟩ := h
                cases re with
                | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
                | Ok u =>
                  try simp! only [coefficients.match_2,Prod.casesOn,bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
                  cases u
                  try dsimp! only at h
                  rw [second_bind_eq_ok_iff] at h
                  obtain ⟨a0,ha0,h⟩ := h
                  try dsimp! only at h
                  rw [second_bind_eq_ok_iff] at h
                  obtain ⟨v0,hv0,h⟩ := h
                  try dsimp! only at h
                  rw [second_bind_eq_ok_iff] at h
                  obtain ⟨lhs,hlhs,h⟩ := h
                  try dsimp! only at h
                  rw [second_bind_eq_ok_iff] at h
                  obtain ⟨⟨rs,second,right⟩,hsecond,h⟩ := h
                  cases rs with
                  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
                  | Ok u =>
                    try simp! only [coefficients.match_2,Prod.casesOn,bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
                    cases u
                    try dsimp! only at h
                    rw [second_bind_eq_ok_iff] at h
                    obtain ⟨a,ha,h⟩ := h
                    try dsimp! only at h
                    rw [second_bind_eq_ok_iff] at h
                    obtain ⟨values,hvalues,h⟩ := h
                    try dsimp! only at h
                    rw [second_bind_eq_ok_iff] at h
                    obtain ⟨rhs,hrhs,h⟩ := h
                    try dsimp! only at h
                    rw [second_bind_eq_ok_iff] at h
                    obtain ⟨rightValue,hright,h⟩ := h
                    simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at h
                    subst sums
                    exact ⟨c,fresh,second,right,a,values,hc,hfresh,hsecond,ha,hvalues,hrhs⟩

#print axioms second_fold_cut
end AspisRefine
