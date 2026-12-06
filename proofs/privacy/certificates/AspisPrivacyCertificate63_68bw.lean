import AspisPrivacyCertificate63_68bu

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open AspisV8R19.OracleProgramOps

open PTOP.ComposeArithmetic24P

/-- The original first-publication class forgets the publication's values. -/
theorem evaluatedPattern_published68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (store : Store) (pub : Publication)
    (published_added : (eval H (attemptCode21 s k store)).2.outcome = .published pub) :
    evaluatedPattern21 H s (n+1) k store = .inr ⟨0,Fin.elim0,.inr ()⟩ := by
  simp only [evaluatedPattern21,attemptAnswers21,published_added]

attribute [local irreducible] evaluatedPattern21 attemptCode21

/-- The two distinct-Good publication points have the same actual guard
class. Neither class equality nor publication success is an ADDED premise. -/
theorem publication_same_class68 {C D : Type} (s0 : CallInputs21 C D)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (available_added : (s0.data 0).available 0 = true) :
    let t := publicationFixture68 s0 true
    classMap62 t [] (fun _ => zero) (switchedPoint68 false) =
      classMap62 t [] (fun _ => zero) (switchedPoint68 true) := by
  obtain ⟨left,published_left_added⟩ := publication_first_outcome68 s0 true false guard_added available_added
  obtain ⟨right,published_right_added⟩ := publication_first_outcome68 s0 true true guard_added available_added
  simp only [ite_true] at published_left_added published_right_added
  have left_pattern_added : evaluatedPattern21
      (sourceHash35 (withCoins50 (publicationFixture68 s0 true) (jointCoins62 (switchedPoint68 false))) [] (cut38 []) (fun i => switchedPoint68 false (.inl i)) (fun _ => zero))
      (withCoins50 (publicationFixture68 s0 true) (jointCoins62 (switchedPoint68 false))) 8 0 [] = .inr ⟨0,Fin.elim0,.inr ()⟩ :=
    evaluatedPattern_published68 _ _ 7 0 [] left published_left_added
  have right_pattern_added : evaluatedPattern21
      (sourceHash35 (withCoins50 (publicationFixture68 s0 true) (jointCoins62 (switchedPoint68 true))) [] (cut38 []) (fun i => switchedPoint68 true (.inl i)) (fun _ => zero))
      (withCoins50 (publicationFixture68 s0 true) (jointCoins62 (switchedPoint68 true))) 8 0 [] = .inr ⟨0,Fin.elim0,.inr ()⟩ :=
    evaluatedPattern_published68 _ _ 7 0 [] right published_right_added
  dsimp only
  unfold classMap62 guardedPattern21
  simp only [left_pattern_added,right_pattern_added]
  rfl

#print axioms evaluatedPattern_published68
#print axioms publication_same_class68
end PTOP.AspisPrivacyCertificate62
