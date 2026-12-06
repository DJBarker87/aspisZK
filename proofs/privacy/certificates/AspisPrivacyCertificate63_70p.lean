import AspisPrivacyCertificate63_70o

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReadback50P PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.LateRowsPivot
open PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] pubOf50

/-- The tree-reader support has 2513 entries, counted with repetition.
The 115 transcript-reader entries are listed separately. This is a symbolic
list-length calculation; no concrete tree is normalized. -/
theorem outputCoordinates_length70 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (tr : Block33 → Nat → State) (data : Full F E 10 64 22) :
    (outputCoordinates70 g rep ext qs tr data).length = 2513 := by
  let p := pubOf50 g rep ext qs tr data
  have shape_added := pubOf50_shapeX g rep ext qs tr data
  have replay_length_added := replayCoordinates_length70 p shape_added.1 shape_added.2
  have parents_added :
      (p.openings.flatMap queryCoordinates70 ++ [(Block33.precommit,0),(.sourceBinding,1)]).length = 1190 := by
    simp only [replayCoordinates70,List.length_append,List.length_map,List.length_range,
      List.length_cons,List.length_nil] at replay_length_added ⊢
    omega
  change (publicationCoordinates70 qs ++
    (p.openings.flatMap queryCoordinates70 ++ [(Block33.precommit,0),(Block33.sourceBinding,1)])).length = 2513
  rw [List.length_append,publicationCoordinates_length70,parents_added]

/-- The complete carried replay still has exactly 1437 entries. The
publication shape is supplied by the original composition readback theorem. -/
theorem publishingReadback_length70 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    {Pi : Type} (x : AspisRR.Public) (variant : PVSim.Prelude.Byte)
    (publish0 : Publication → Pi) (pv nonce : State) (qs : List Nat)
    (data : Full F E 10 64 22) (tc tr : Block33 → Nat → State) :
    (publishingReadback70 g rep ext x variant publish0 pv nonce qs data tc tr).2.length = 1437 := by
  exact replayLogX_length x (pubOf50 g rep ext qs tr data) variant pv nonce tc tr
    (pubOf50_shapeX g rep ext qs tr data).1 (pubOf50_shapeX g rep ext qs tr data).2

#print axioms outputCoordinates_length70
#print axioms publishingReadback_length70
end PTOP.AspisPrivacyCertificate62
