import AspisPrivacyCertificate63_70hx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Complete body length, keeping the actual prefix, arithmetic rows and
opening result distinct. This is valid on every original early exit. -/
theorem body_trace_length70 {C D : Type} (a4 : Arith4 C) (a5 : Arith5 D)
    (d : AttemptData) (x : AspisRR.Public) (hist : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    let p3 := eval H (honestCode3 (fun _ : Unit => d) () x hist helper padding enc mask)
    let p6 := eval H (honestCode6 (fun _ : Unit => d) () x hist helper padding enc mask a4 a5)
    p6.1.length = p3.1.length + 3*p6.2.priorResult.rows.length +
      ((p6.2.opening.map (fun o => o.reads x)).getD []).length := by
  simp only [honestCode6,eval_bind,record_eval,honestCode4]
  rw [afterPrefix6_eval]
  generalize hr : eval H (honestCode3 (fun _ : Unit => d) () x hist helper padding enc mask) = p3
  generalize hs : eval H (afterPrefix4 a4 d x helper padding enc mask p3) = p4
  have count := afterPrefix4_trace a4 d x H helper padding enc mask p3
  rw [hs] at count
  dsimp only at count
  rw [count] 
  unfold closedAfter6
  split <;> simp only [List.length_append,Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,
    List.length_nil,Nat.add_zero,rows_length4]

#print axioms body_trace_length70
end PTOP.AspisPrivacyCertificate62
