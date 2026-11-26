import AspisPrivacyCertificate63_70e

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReadback50P PTOP.ComposeFactor33P PTOP.LateRowsPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeChallenge40P
open PTOP.SpecAttempt (Public)
open PTOP.SpecAttemptPivot
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The actual publish50 readback uses query decoding, the sum of its two
record components and the listed publication reader coordinates. Each ADDED
antecedent names one pure dependency; native attachment remains publish50_eq. -/
theorem publish50_dependencies70 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    {C D Pi : Type} (s : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (cu cv : PTOP.ComposeInstance42P.TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr tr' : PTOP.ComposeFactor33P.TRIndex33 (PTOP.ComposeFactor33P.guarded33 s store) → State)
    (queries_added : (decodePublic40 (tcReader40 (guarded33 s store) cu.1)).queries =
      (decodePublic40 (tcReader40 (guarded33 s store) cv.1)).queries)
    (fields_added : injectU cu.2.1 + cu.2.2.2 = injectU cv.2.1 + cv.2.2.2)
    (coordinates_added : ∀ c ∈ publicationCoordinates70
      (decodePublic40 (tcReader40 (guarded33 s store) cu.1)).queries,
      trAt50 s store tr c.1 c.2 = trAt50 s store tr' c.1 c.2) :
    publish50 g rep ext s store publish0 cu tr = publish50 g rep ext s store publish0 cv tr' := by
  unfold publish50
  rw [← queries_added,← fields_added]
  exact congrArg publish0 (pubOf_dependencies70 g rep ext _ _ _ _ coordinates_added)

#check PTOP.ComposeReadback50P.publish50_eq
#check PTOP.ComposeReplayX.replayLogX_member
#print axioms publish50_dependencies70
end PTOP.AspisPrivacyCertificate62
