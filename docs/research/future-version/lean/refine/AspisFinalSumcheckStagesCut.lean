import AspisAcceptanceFinalStages
import AspisResultTupleCut

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open verifier.candidate.one_tx

/-- Successful final_sumcheck_checks exposes exactly the calls in P1-PARSE's
final_sumcheck_stages factorization. No model or weight conclusion is assumed. -/
theorem final_sumcheck_success_stages {H : Type} (inst : aspis_core.digest.Digest32 H)
    (p : verifier.Prepared) (message certificate : Slice U8)
    (claim rhs : aspis_core.field.wide_exact.WideExact)
    (geometry : verifier.QueryGeometry) (hash : H) (hook : Hook)
    (h : final_sumcheck_checks inst p message claim rhs geometry certificate hash hook = .ok (.Ok ())) :
    ∃ t payload lam t1 scaled initial current r t2 eq digits fv w al wv qw product embedded combined tested,
      transcript.Transcript.resume inst hash p.state = .ok t ∧
      claims_bytes claim rhs = .ok payload ∧
      transcript.Transcript.scalar_k inst t ROW_CLAIMS (Array.to_slice payload) = .ok (lam,t1) ∧
      aspis_core.field.wide_exact.WideExact.mul_qm31 rhs lam = .ok scaled ∧
      aspis_core.field.wide_exact.WideExact.add claim scaled = .ok initial ∧
      final_rounds inst t1 certificate initial = .ok (.Ok (current,r),t2) ∧
      equality_tables r = .ok (eq,digits) ∧ final_message_at message eq = .ok (.Ok fv) ∧
      weights.Weights.new p.variant p.semantic_alpha p.z = .ok (.Ok w) ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.wide_exact.WideExact))
        p.alpha { «end» := 2#usize } = .ok al ∧
      weights.Weights.mle_at w al p.kappa eq digits = .ok (.Ok wv) ∧
      query_weight_mle_pairs p geometry r = .ok (.Ok qw) ∧
      aspis_core.field.QM31.mul qw lam = .ok product ∧
      aspis_core.field.wide_exact.WideExact.from_qm31 product = .ok embedded ∧
      aspis_core.field.wide_exact.WideExact.add wv embedded = .ok combined ∧
      aspis_core.field.wide_exact.WideExact.mul fv combined = .ok tested ∧
      core.cmp.PartialEq.ne.trait_default
        aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact tested current = .ok false := by
  rw [Parser.final_sumcheck_stages] at h
  unfold Parser.finalSumcheckStages at h
  simp only [bind_tc_eq,Hook.note,bind_ok,bind_lift] at h
  try dsimp! only at h
  rw [second_bind_eq_ok_iff] at h
  obtain ⟨t,ht,h⟩ := h
  try dsimp! only at h
  rw [second_bind_eq_ok_iff] at h
  obtain ⟨payload,hp,h⟩ := h
  try dsimp! only at h
  rw [second_bind_eq_ok_iff] at h
  obtain ⟨⟨lam,t1⟩,hlam,h⟩ := h
  try dsimp! only at h
  rw [second_bind_eq_ok_iff] at h
  obtain ⟨scaled,hscaled,h⟩ := h
  try dsimp! only at h
  rw [second_bind_eq_ok_iff] at h
  obtain ⟨initial,hinitial,h⟩ := h
  try dsimp! only at h
  rw [second_bind_eq_ok_iff] at h
  obtain ⟨⟨rr,t2⟩,hrounds,h⟩ := h
  cases rr with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok cr =>
    try simp! only [bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
    rcases cr with ⟨current,r⟩
    try dsimp! only at h
    try dsimp! only at h
    rw [second_bind_eq_ok_iff] at h
    obtain ⟨⟨eq,digits⟩,heq,h⟩ := h
    try dsimp! only at h
    rw [second_bind_eq_ok_iff] at h
    obtain ⟨rf,hfv,h⟩ := h
    cases rf with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok fv =>
      try simp! only [bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
      try dsimp! only at h
      rw [second_bind_eq_ok_iff] at h
      obtain ⟨rwts,hw,h⟩ := h
      cases rwts with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok w =>
        try simp! only [bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
        try dsimp! only at h
        rw [second_bind_eq_ok_iff] at h
        obtain ⟨al,hal,h⟩ := h
        try dsimp! only at h
        rw [second_bind_eq_ok_iff] at h
        obtain ⟨rwv,hwv,h⟩ := h
        cases rwv with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok wv =>
          try simp! only [bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
          try dsimp! only at h
          rw [second_bind_eq_ok_iff] at h
          obtain ⟨rqw,hqw,h⟩ := h
          cases rqw with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok qw =>
            try simp! only [bind_tc_eq,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Hook.note] at h
            try dsimp! only at h
            rw [second_bind_eq_ok_iff] at h
            obtain ⟨product,hproduct,h⟩ := h
            try dsimp! only at h
            rw [second_bind_eq_ok_iff] at h
            obtain ⟨embedded,hembedded,h⟩ := h
            try dsimp! only at h
            rw [second_bind_eq_ok_iff] at h
            obtain ⟨combined,hcombined,h⟩ := h
            try dsimp! only at h
            rw [second_bind_eq_ok_iff] at h
            obtain ⟨tested,htested,h⟩ := h
            try dsimp! only at h
            rw [second_bind_eq_ok_iff] at h
            obtain ⟨b,hb,h⟩ := h
            cases b with
            | true => simp at h
            | false =>
              exact ⟨t,payload,lam,t1,scaled,initial,current,r,t2,eq,digits,fv,w,al,wv,qw,product,embedded,
                combined,tested,ht,hp,hlam,hscaled,hinitial,hrounds,heq,hfv,hw,hal,hwv,hqw,hproduct,
                hembedded,hcombined,htested,hb⟩

#print axioms final_sumcheck_success_stages
end AspisRefine
