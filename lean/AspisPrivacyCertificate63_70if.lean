import AspisPrivacyCertificate63_70ie

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open AspisRR.Repaired
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] preludeCode

/-- A rejected original prelude has no later physical reads. This covers both
sampler refusal sites without assuming either sampler succeeds. -/
theorem prelude_rejected_body_reads70 {C D : Type} (a4 : Arith4 C) (a5 : Arith5 D)
    (d : AttemptData) (x : AspisRR.Public) (hist : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (why : Rejection)
    (rejected_added : (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome = .Rejected why) :
    (eval H (honestCode6 (fun _ : Unit => d) () x hist helper padding enc mask a4 a5)).1 =
      (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1 := by
  let p := (eval H (prefixExecution9 d x helper padding enc mask)).2
  let r3 := eval H (honestCode3 (fun _ : Unit => d) () x hist helper padding enc mask)
  let r4 := eval H (honestCode4 (fun _ : Unit => d) () x hist helper padding enc mask a4)
  have pRejected : p.1.outcome = .Rejected why := by
    simp only [p,prefixExecution9,eval_bind,rejected_added,eval]
  have noMaterial : materialOfPrefix10 d x p = none := by
    simp only [materialOfPrefix10,pRejected]
  have four := arithmetic_recovered_prefix70 a4 d x hist H helper padding enc mask
  change r4 = match materialOfPrefix10 d x p with
    | none => (r3.1,⟨r3.2,none,none,.prefix⟩)
    | some m => let q := eval H (suffixCode4 a4 (a4.columns (restrictMaterial4 m)) m.semantic x r3.2)
                (r3.1 ++ q.1,q.2) at four
  rw [noMaterial] at four
  rw [honestCode6_closed]
  change (r4.1 ++ (closedAfter6 a5 d x H helper padding enc mask r4).1) = _
  rw [four]
  simp only [closedAfter6,openingMaterial6,eval,List.append_nil]
  simp only [r3,honestCode3,eval_bind,record_eval,rejected_added,eval,List.append_nil]

#print axioms prelude_rejected_body_reads70
end PTOP.AspisPrivacyCertificate62
