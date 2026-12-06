import AspisDigSemanticRoundsValues
import AspisDigCircleValues

/-! Sample values returned by successful verify_finish_unobserved. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] r1_semantic.semantic_rounds
  r1_wire.SemanticTranscript.circle_validated prefixStep next

/-- The successful arithmetic/checking continuation retains the canonical
alpha and circle sample values returned by its actual sampling calls. -/
theorem verify_finish_values
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse) (H : Oracle)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (p : r1_wire.Prefix) (t : T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t challenges = .ok (.Ok sem)) :
    (∀ j, CanonQM31 (Relation.arrayAt sem.alpha j)) ∧
    (∀ j, absQM31 (Relation.arrayAt sem.alpha j) = R0P.SemSource.qm31Sample
      (recordBlock H p (byteRow (15+j.val)) ((roundRows.take j.val).foldl (prefixStep H p) t))) ∧
    (∀ k, CircleMap.CanonPoint (Relation.arrayAt sem.z k)) ∧
    CircleMap.widePoint (Relation.arrayAt sem.z ⟨0,by scalar_tac⟩) =
      (CircleMap.selectedSample .First (recordBlock H p 25#u8 (roundRows.foldl (prefixStep H p) t))).val ∧
    CircleMap.widePoint (Relation.arrayAt sem.z ⟨1,by scalar_tac⟩) =
      (CircleMap.selectedSample .Second (recordBlock H p 26#u8
        (prefixStep H p (roundRows.foldl (prefixStep H p) t) 25#u8))).val := by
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
                          have e25 := prefix_circle_success H p t1 t2 25#u8 vr25 z0 hr4 hc25
                          have e1 := semantic_rounds_success H p t t1 running alpha hs
                          have av := semantic_rounds_values H p t t1 running alpha hs
                          rw [validated_record_success p _ vr25 hr4] at hc25
                          rw [validated_record_success p _ vr26 hr7] at hc26
                          obtain ⟨cz0,ez0⟩ := circle_row_value contract H t1 t2 (recordAt p 25#u8) .First z0 hc25
                          obtain ⟨cz1,ez1⟩ := circle_row_value contract H t2 t3 (recordAt p 26#u8) .Second z1 hc26
                          rw [e25,e1] at ez1
                          rw [e1] at ez0
                          cases he
                          refine ⟨av.1,av.2,?_,ez0,ez1⟩
                          intro k
                          fin_cases k
                          · exact cz0
                          · exact cz1

#print axioms verify_finish_values
end AspisRefine.SemanticTranscript
end
