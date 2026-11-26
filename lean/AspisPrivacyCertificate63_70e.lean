import AspisPrivacyCertificate63_70d

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReadback50P PTOP.ComposeFactor33P PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
open PTOP.ComposeArithmetic22P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Publication is a function of query positions, decoded field groups,
three roots and the explicitly listed opening coordinates. -/
theorem pubOf_dependencies70 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (tr tr' : Block33 → Nat → State) (data : Full F E 10 64 22)
    (coordinates_added : ∀ c ∈ publicationCoordinates70 qs, tr c.1 c.2 = tr' c.1 c.2) :
    pubOf50 g rep ext qs tr data = pubOf50 g rep ext qs tr' data := by
  have roots_added (b : Block33) (n : Nat)
      (hm : (b,n) ∈ [(.prefixTranscript,PModel.offset 18 18),
        (.prefixTranscript,2*2^18+6+PModel.offset 18 18),
        (.opening,10+2*2^18+PModel.offset 18 18)]) : tr b n = tr' b n :=
    coordinates_added (b,n) (List.mem_append_left _ hm)
  have openings_added := openingsOf_dependencies70 rep ext qs tr tr' data (by
    intro i c hc
    apply coordinates_added c
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨qs.getD i.val 0,List.mem_ofFn.mpr ⟨i,rfl⟩,hc⟩)
  unfold pubOf50
  simp only [Nat.add_zero,
    roots_added .prefixTranscript (PModel.offset 18 18) (by simp),
    roots_added .prefixTranscript (2*2^18+6+PModel.offset 18 18) (by simp),
    roots_added .opening (10+2*2^18+PModel.offset 18 18) (by simp),openings_added]

#print axioms pubOf_dependencies70
end PTOP.AspisPrivacyCertificate62
