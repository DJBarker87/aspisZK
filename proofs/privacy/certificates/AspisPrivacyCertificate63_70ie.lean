import AspisPrivacyCertificate63_70ic

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open AspisRR.Repaired
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The original arithmetic body is attached to the same retained prefix
receipt used by finishAttempt21. No successful-prefix premise is added. -/
theorem arithmetic_recovered_prefix70 {C : Type} (a : Arith4 C) (d : AttemptData)
    (x : AspisRR.Public) (hist : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    let p := (eval H (prefixExecution9 d x helper padding enc mask)).2
    let r3 := eval H (honestCode3 (fun _ : Unit => d) () x hist helper padding enc mask)
    eval H (honestCode4 (fun _ : Unit => d) () x hist helper padding enc mask a) =
      match materialOfPrefix10 d x p with
      | none => (r3.1,⟨r3.2,none,none,.prefix⟩)
      | some m =>
        let q := eval H (suffixCode4 a (a.columns (restrictMaterial4 m)) m.semantic x r3.2)
        (r3.1 ++ q.1,q.2) := by
  have sub : ∀ av ∈ (eval H (prefixExecution9 d x helper padding enc mask)).1,
      av ∈ (eval H (honestCode3 (fun _ : Unit => d) () x hist helper padding enc mask)).1 := by
    rw [prefixExecution9_trace d x hist H helper padding enc mask]
    exact fun _ h => h
  have recovery := (prefix_recovery_in_trace10 d x H
    (honestCode3 (fun _ : Unit => d) () x hist helper padding enc mask) helper padding enc mask sub).2
  dsimp only
  rw [honestCode4_eval]
  simp only [afterPrefix4,recovery]
  cases hm : materialOfPrefix10 d x (eval H (prefixExecution9 d x helper padding enc mask)).2 with
  | none => simp only [hm,eval,List.append_nil]
  | some m => simp only [hm]

#print axioms arithmetic_recovered_prefix70
end PTOP.AspisPrivacyCertificate62
