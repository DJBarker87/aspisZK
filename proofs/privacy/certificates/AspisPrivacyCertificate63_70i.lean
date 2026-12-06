import AspisPrivacyCertificate63_70h

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

theorem parentCoordinates_length70 (b : Block33) (base level pos n : Nat) :
    (parentCoordinates70 b base level pos n).length = n := by
  induction n generalizing level pos with
  | zero => rfl
  | succ n ih => simp only [parentCoordinates70,List.length_cons,ih]

theorem queryCoordinates_length70 (q : QueryOpening8) (shape_added : pathShapeX q) :
    (queryCoordinates70 q).length = 54 := by
  rcases shape_added with ⟨a,b,c⟩
  simp only [treeHeightX] at a b c
  simp only [queryCoordinates70,List.length_append,pathCoordinates70,parentCoordinates_length70,a,b,c]

theorem replayCoordinates_length70 (p : Publication)
    (count_added : p.openings.length = 22) (shape_added : ∀ q ∈ p.openings, pathShapeX q) :
    (replayCoordinates70 p).length = 1305 := by
  have length_core (qs : List QueryOpening8) (shape : ∀ q ∈ qs, pathShapeX q) :
      (qs.flatMap queryCoordinates70).length = qs.length * 54 := by
    induction qs with
    | nil => rfl
    | cons q rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      rw [queryCoordinates_length70 q (shape q (by simp)),
        ih (by intro r hr; exact shape r (by simp [hr]))]
      omega
  have lengths_added := length_core p.openings shape_added
  simp only [replayCoordinates70,List.length_append,List.length_map,List.length_range,
    List.length_cons,List.length_nil,lengths_added,count_added]

theorem openingCoordinates_length70 (q : Nat) : (openingCoordinates70 q).length = 60 := by
  have lengths_added := flatMap_const_lengthX (List.range 18)
    (fun l => [(Block33.prefixTranscript,PModel.offset 18 l + siblingIndex8 (q / 2^l)),
      (.prefixTranscript,2*2^18+6+(PModel.offset 18 l + siblingIndex8 (q / 2^l))),
      (.opening,10+2*2^18+(PModel.offset 18 l + siblingIndex8 ((q/4) / 2^l)))]) 3
    (fun _ => rfl)
  simp only [openingCoordinates70,List.length_append,List.length_cons,List.length_nil,
    lengths_added,List.length_range]

theorem publicationCoordinates_length70 (qs : List Nat) :
    (publicationCoordinates70 qs).length = 1323 := by
  have lengths_added := flatMap_const_lengthX (List.ofFn fun i : Fin 22 => qs.getD i.val 0)
    openingCoordinates70 60 openingCoordinates_length70
  simp only [publicationCoordinates70,List.length_append,List.length_cons,List.length_nil,
    lengths_added,List.length_ofFn]

#print axioms parentCoordinates_length70
#print axioms queryCoordinates_length70
#print axioms replayCoordinates_length70
#print axioms openingCoordinates_length70
#print axioms publicationCoordinates_length70
end PTOP.AspisPrivacyCertificate62
