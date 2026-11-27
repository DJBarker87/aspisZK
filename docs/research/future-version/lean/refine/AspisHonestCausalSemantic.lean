import AspisHonestCausalTranscript
import AspisHonestSemanticIdentities

/-! Read the semantic prefix of the actual chosen-oracle transcript. The
selected algebra and serialized payload construction use precisely its zero
challenges, rather than assumed reader output. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCausalSemantic
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message)

theorem prefix_rows :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds.take 25 =
      HonestSemanticReader.messages p root c1 c2 (fun _ => 0) (fun _ => 0) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 25
  · rw [List.getElem?_take, if_pos hi,
      semantic_entry D E stored pub p root c1 c2 v tail ⟨i,hi⟩]
    simp only [HonestSemanticReader.messages, List.getElem?_ofFn, dite_eq_left hi]
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [HonestSemanticReader.messages, List.length_ofFn]; omega)]

theorem read (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact) :
    LiteralSemanticPrefix.read eK 0
      ((transcript D E stored pub p root c1 c2 v tail 40).rounds.take 25) =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p (fun _ => 0)) := by
  rw [prefix_rows]
  exact HonestSemanticReader.honest_semantic_messages_read ..

/-- Every challenge input to the selected algebra/codec construction equals
its actual reached sampler value, including chi and eta. -/
theorem selected_challenges_zero :
    HonestSelectedSerialized.challenges 0 0 (fun _ => 0) (fun _ => ⟨0,by rfl⟩) =
      (fun _ : Fin 25 => 0) := by
  funext i
  simp [HonestSelectedSerialized.challenges]

#print axioms prefix_rows
#print axioms read
#print axioms selected_challenges_zero
end AspisRefine.HonestCausalSemantic
