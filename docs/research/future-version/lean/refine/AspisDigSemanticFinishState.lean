import AspisDigSemanticRoundsState

/-! State-only projection of successful verify_finish_unobserved. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Compose the actual record lookup and successful circle call. -/
theorem prefix_circle_success (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (row : U8) (vr : r1_wire.ValidatedRecord) (q : aspis_core.circle.SecureCirclePoint)
    (hr : r1_wire.Prefix.validated_record p row = .ok (.Ok vr))
    (hc : r1_wire.SemanticTranscript.circle_validated (dig H) t vr = .ok (.Ok q,out)) :
    out = prefixStep H p t row := by
  have et := (circle_success H t out vr q hc).2
  rw [validated_record_success p row vr hr] at et
  exact et

attribute [local irreducible] r1_semantic.semantic_rounds
  r1_wire.SemanticTranscript.circle_validated prefixStep next

/-- The arithmetic/checking continuation cannot change the sampler state
that the successful Verified value returns. -/
theorem verify_finish_success (H : Oracle)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (p : r1_wire.Prefix) (t : T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t challenges = .ok (.Ok sem)) :
    sem.transcript = prefixStep H p
      (prefixStep H p (roundRows.foldl (prefixStep H p) t) 25#u8) 26#u8 := by
  unfold r1_semantic.verify_finish_unobserved at h
  obtain ⟨r0,hs,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r0 with
  | Err e =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  | Ok state1 =>
    try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
    rcases state1 with ⟨running,alpha,t1⟩
    try simp only [uncurry] at h
    obtain ⟨r1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r1 with
    | Err e =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
    | Ok claims =>
      try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
      obtain ⟨r2,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      obtain ⟨r3,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      cases r3 with
      | Err e =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
      | Ok terminal =>
        try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
        obtain ⟨a,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨a1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨a2,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨q,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨mask,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨r4,hr4,h⟩ := Relation.bind_ok_inv _ _ _ h
        cases r4 with
        | Err e =>
          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
        | Ok vr25 =>
          try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
          obtain ⟨r5,_,h⟩ := Relation.bind_ok_inv _ _ _ h
          cases r5 with
          | Err e =>
            simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
          | Ok extra =>
            try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
            obtain ⟨q1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨q2,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨q3,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨masked,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨b,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            split at h
            · have he := Result.ok_injective h
              cases he
            ·
              obtain ⟨before,_,h⟩ := Relation.bind_ok_inv _ _ _ h
              try simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
              obtain ⟨⟨r6,t2⟩,hc25,h⟩ := Relation.bind_ok_inv _ _ _ h
              cases r6 with
              | Err e =>
                simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
              | Ok z0 =>
                try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                obtain ⟨r7,hr7,h⟩ := Relation.bind_ok_inv _ _ _ h
                cases r7 with
                | Err e =>
                  simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                | Ok vr26 =>
                  try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                  obtain ⟨r8,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                  cases r8 with
                  | Err e =>
                    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                  | Ok before_z1 =>
                    try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                    try simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
                    obtain ⟨⟨r9,t3⟩,hc26,h⟩ := Relation.bind_ok_inv _ _ _ h
                    cases r9 with
                    | Err e =>
                      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                    | Ok z1 =>
                      try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                      obtain ⟨b1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                      split at h
                      · have he := Result.ok_injective h
                        cases he
                      ·
                        obtain ⟨r10,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                        cases r10 with
                        | Err e =>
                          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                        | Ok raw =>
                          try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                          obtain ⟨r11,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                          obtain ⟨a3,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                          have he := core.result.Result.Ok.inj (Result.ok_injective h)
                          have hout : sem.transcript = t3 := congrArg (fun v : r1_semantic.Verified Unit => v.transcript) he.symm
                          have e25 := prefix_circle_success H p t1 t2 25#u8 vr25 z0 hr4 hc25
                          have e26 := prefix_circle_success H p t2 t3 26#u8 vr26 z1 hr7 hc26
                          have e1 := semantic_rounds_success H p t t1 running alpha hs
                          rw [hout,e26,e25,e1]

#print axioms prefix_circle_success
#print axioms verify_finish_success
end AspisRefine.SemanticTranscript
end
