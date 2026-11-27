import AspisPrivacyCertificate63_70hx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Repaired
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] rowAnswers4 circleSample4

/-- The complete arithmetic suffix is counted by its original cut, preserving
the precise boundary/extra-mask index rather than evaluating ten rounds. -/
theorem arithmetic_exit_length70 {C : Type} (a : Arith4 C) (columns : C)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash) (p : JointCall SRun) :
    let q := eval H (suffixCode4 a columns sem x p)
    q.1.length = match q.2.cut with
      | .sumcheck why => 3*sumCount4 10 0 (some why)
      | _ => 36 := by
  obtain ⟨o,path,reads⟩ := suffixCode4_eval a columns sem x H p
  have count := (sumcheck_count4 a columns sem x H 10 0 (initialCursor4 a columns sem) o path).1
  dsimp only
  rw [reads]
  cases cut : o.cut with
  | some why => simp only [cut,finishSum4,rows_length4,count]
  | none =>
    have count10 : o.rows.length = 10 := by simpa only [cut,sumCount4] using count
    simp only [cut]
    try dsimp only
    generalize hu : rowAnswers4 x H o.cursor.state 25 4 (a.encodeClaims (a.claimsRecord columns o.cursor.alpha)).1 = U
    generalize hv : rowAnswers4 x H U.advanced 26 5 (a.encodeEndpoint (a.endpointRecord columns (circleSample4 false U.squeezed))).1 = V
    simp only [finishCircle4,rows_length4,List.length_append,List.length_cons,List.length_nil,count10]
    generalize hb : decide (circleSample4 false U.squeezed = circleSample4 true V.squeezed) = flag
    cases flag <;> rfl

#print axioms arithmetic_exit_length70
end PTOP.AspisPrivacyCertificate62
