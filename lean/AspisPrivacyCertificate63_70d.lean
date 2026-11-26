import AspisPrivacyCertificate63_70b

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReadback50P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.ComposeArithmetic24P PTOP.LateRowsPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Six leaf/salt coordinates and 54 sibling coordinates per query. -/
def openingCoordinates70 (q : Nat) : List (Block33 × Nat) :=
  [(.c1Salts,2*q+1),(.prefixTranscript,q),
   (.c2Salts,2*q+1),(.prefixTranscript,2*2^18+6+q),
   (.opening,10+(2*(q/4)+1)),(.opening,10+2*2^18+(q/4))] ++
  (List.range 18).flatMap fun l =>
    [(.prefixTranscript,PModel.offset 18 l + siblingIndex8 (q / 2^l)),
     (.prefixTranscript,2*2^18+6+(PModel.offset 18 l + siblingIndex8 (q / 2^l))),
     (.opening,10+2*2^18+(PModel.offset 18 l + siblingIndex8 ((q/4) / 2^l)))]

def publicationCoordinates70 (qs : List Nat) : List (Block33 × Nat) :=
  [(.prefixTranscript,PModel.offset 18 18),
   (.prefixTranscript,2*2^18+6+PModel.offset 18 18),
   (.opening,10+2*2^18+PModel.offset 18 18)] ++
  (List.ofFn fun i : Fin 22 => qs.getD i.val 0).flatMap openingCoordinates70

/-- Publication openings depend exactly on the displayed query slots and
reader coordinates, with the decoded field groups held fixed. -/
theorem openingsOf_dependencies70 {F E : Type} [Field F] [Field E]
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (tr tr' : Block33 → Nat → State)
    (data : Full F E 10 64 22)
    (coordinates_added : ∀ (i : Fin 22) c, c ∈ openingCoordinates70 (qs.getD i.val 0) →
      tr c.1 c.2 = tr' c.1 c.2) :
    openingsOf50 rep ext qs tr data = openingsOf50 rep ext qs tr' data := by
  unfold openingsOf50
  congr 1
  funext i
  have h (b : Block33) (n : Nat) (hm : (b,n) ∈ openingCoordinates70 (qs.getD i.val 0)) :
      tr b n = tr' b n := coordinates_added i (b,n) hm
  simp only [h .c1Salts (2*(qs.getD i.val 0)+1) (by simp [openingCoordinates70]),
    h .c2Salts (2*(qs.getD i.val 0)+1) (by simp [openingCoordinates70]),
    h .prefixTranscript (qs.getD i.val 0) (by simp [openingCoordinates70]),
    h .prefixTranscript (2*2^18+6+qs.getD i.val 0) (by simp [openingCoordinates70]),
    h .opening (10+(2*((qs.getD i.val 0)/4)+1)) (by simp [openingCoordinates70]),
    h .opening (10+2*2^18+((qs.getD i.val 0)/4)) (by simp [openingCoordinates70])]
  congr 2 <;> apply List.map_congr_left <;> intro l hl
  all_goals
    apply h
    simp only [openingCoordinates70,List.mem_append,List.mem_flatMap,List.mem_range] 
    exact Or.inr ⟨l,List.mem_range.mp hl,by simp⟩

#print axioms openingsOf_dependencies70
end PTOP.AspisPrivacyCertificate62
