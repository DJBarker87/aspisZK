import AspisPrivacyCertificate63_70n
import AspisPrivacyCertificate63_70i

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReadback50P PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.LateRowsPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeChallenge40P PTOP.SpecAttemptPivot
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Tree-reader support of the entire publishing output. The publication
coordinates are followed by the replay parent/head coordinates of that publication. -/
def outputCoordinates70 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (tr : Block33 → Nat → State) (data : Full F E 10 64 22) : List (Block33 × Nat) :=
  publicationCoordinates70 qs ++
    ((pubOf50 g rep ext qs tr data).openings.flatMap queryCoordinates70 ++ [(.precommit,0),(.sourceBinding,1)])

def publishingReadback70 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    {Pi : Type} (x : AspisRR.Public) (variant : PVSim.Prelude.Byte)
    (publish0 : Publication → Pi) (pv nonce : State) (qs : List Nat)
    (data : Full F E 10 64 22) (tc tr : Block33 → Nat → State) : Pi × List (Bytes × State) :=
  let p := pubOf50 g rep ext qs tr data
  (publish0 p,replayLogX x p variant pv nonce tc tr)

/-- Exact factorization of the composition's actual publishing function;
query decoding and decoded field groups remain its displayed inputs. -/
theorem publishX_factor70 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    {C D Pi : Type} (s : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (pv nonce : State)
    (cu : PTOP.ComposeInstance42P.TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) :
    publishX g rep ext s store publish0 pv nonce cu tr =
      publishingReadback70 g rep ext s.publicInput s.variant publish0 pv nonce
        (decodePublic40 (tcReader40 (guarded33 s store) cu.1)).queries
        (injectU cu.2.1 + cu.2.2.2) (tcReader40 (guarded33 s store) cu.1) (trAt50 s store tr) := rfl

/-- Complete finite reader support of publication AND ordered replay. ADDED
facts are equality on 115 TC coordinates and the displayed output support;
all other reader values may differ. Fields and queries are explicit inputs. -/
theorem publishingReadback_dependencies70 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    {Pi : Type} (x : AspisRR.Public) (variant : PVSim.Prelude.Byte)
    (publish0 : Publication → Pi) (pv nonce : State) (qs : List Nat) (data : Full F E 10 64 22)
    (tc tc' tr tr' : Block33 → Nat → State)
    (transcript_added : ∀ i < 115, let c := transcriptCoordinateX i; tc c.1 c.2 = tc' c.1 c.2)
    (coordinates_added : ∀ c ∈ outputCoordinates70 g rep ext qs tr data, tr c.1 c.2 = tr' c.1 c.2) :
    publishingReadback70 g rep ext x variant publish0 pv nonce qs data tc tr =
      publishingReadback70 g rep ext x variant publish0 pv nonce qs data tc' tr' := by
  have pub_added := pubOf_dependencies70 g rep ext qs tr tr' data
    (fun c hc => coordinates_added c (List.mem_append_left _ hc))
  unfold publishingReadback70
  dsimp only
  rw [← pub_added]
  congr 1
  apply replayLog_dependencies70 x _ variant pv nonce tc tc' tr tr' transcript_added
  · intro c hc
    apply coordinates_added c
    exact List.mem_append_right _ (List.mem_append_left _ hc)
  · apply coordinates_added (.precommit,0)
    apply List.mem_append_right
    exact List.mem_append_right _ (by simp)
  · apply coordinates_added (.sourceBinding,1)
    apply List.mem_append_right
    exact List.mem_append_right _ (by simp)

#print axioms publishX_factor70
#print axioms publishingReadback_dependencies70
end PTOP.AspisPrivacyCertificate62
