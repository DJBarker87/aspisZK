import AspisR33Decision
import AspisHonestFinalPairs
import AspisHonestDecisionAssembly

/-! Canonical certificate readback on the actual causal rows, and symbolic
assembly of the unchanged R33 final predicate from its local observations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFinalPartAssembly
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open OraclePortCompactDraft OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

theorem certificate_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full) (root : State)
    (w1 : LiteralTranscript.C1Word) (w2 : LiteralTranscript.C2Word) (wV : LiteralTranscript.VWord)
    (cert : Fin 6 → HonestCertificate.Pair) (rest : Nat → SelectedTranscriptParams.Message)
    (parsed : Parsed) (q : Fin 22 → Fin 262144) (i : Fin 6) :
    let P := transcript D E stored pub p root w1 w2 wV (HonestCertificate.tail cert rest) 40
    ∃ mb, (typedRows parsed q (LiteralTranscript.erasePrefix P))[34+i.val]? =
      some (mb,((.ordinary 0 : TranscriptView.Value WideExact),0)) ∧
      AspisOneTx.decodePairS mb = some (cert i) := by
  dsimp only
  have hi := i.isLt
  have he := entry D E stored pub p root w1 w2 wV (HonestCertificate.tail cert rest)
    40 (34+i.val) (by omega) (by omega)
  rw [message,AspisR33.message_off33 D E stored _ (34+i.val) _ (by omega)] at he
  simp only [proof,dite_eq_right (by omega : ¬ (34+i.val < 25)),
    ite_eq_right (by omega : 34+i.val ≠ 30)] at he
  have ht := HonestDecisionAssembly.typed_payload_entry parsed q _ (34+i.val)
    (HonestCertificate.tail cert rest (34+i.val)) (challenge pub (34+i.val)) (by omega) (by omega) he
  refine ⟨_,?_,HonestCertificate.tail_decode cert rest i⟩
  simpa only [challenge,ite_eq_right (by omega : 34+i.val ≠ 26),
    ite_eq_right (by omega : 34+i.val ≠ 31),ite_eq_right (by omega : 34+i.val ≠ 27)] using ht

theorem of_pairs (d : HonestSpend.Data) (rs : AspisAcceptance.Rounds)
    (data : MatchingSupport.Data WideExact) (q : Fin 22 → Fin 262144) (a b : WideExact)
    (h33 : rs[33]? = some (AspisR33.claimsMessage a b,((.ordinary 0 : TranscriptView.Value WideExact),0)))
    (ha : a = data.p1.eval data.alpha1)
    (hb : b = AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0 (QueryResidualBridge.values data q))
    (hcert : ∀ i : Fin 6, ∃ mb, rs[34+i.val]? =
      some (mb,((.ordinary 0 : TranscriptView.Value WideExact),0)) ∧
      AspisOneTx.decodePairS mb = some (HonestFinalPairs.pairs d i))
    (hfinal : AspisAcceptance.FinalCheck LiteralOpeningView.eK (HonestFinalPairs.rounds d)
      a b 0 0 data q) : AspisR33.FinalPartR33 rs data q 0 := by
  refine ⟨AspisR33.claimsMessage a b,0,0,a,b,HonestFinalPairs.rounds d,
    HonestFinalPairs.rounds_length d,h33,rfl,AspisR33.decodePairS_claimsMessage a b,ha,hb,?_,hfinal⟩
  intro i hi
  obtain ⟨mb,he,hd⟩ := hcert ⟨i,hi⟩
  exact ⟨mb,0,0,he,hd,HonestFinalPairs.challenge_at d ⟨i,hi⟩⟩

#print axioms certificate_entry
#print axioms of_pairs
end AspisRefine.HonestFinalPartAssembly
