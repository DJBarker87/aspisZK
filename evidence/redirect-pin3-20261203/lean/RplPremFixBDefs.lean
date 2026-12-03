import RplPremLabels
import AspisRRFixBProv

/-! Re-exports FixB provider-premise definitions directly from `AspisRRFixBProv`
(`AspisRR.FixB.{duplexPred, AllOutLog, HonestStatementsOK, DeliveredPatchGrammarOK,
NoPatchOnFailure, PatchAnswersCoinOnly, DeliveredTranscriptPred}`) with no local copies,
plus small helper lemmas for `duplexPred`, `AllOutLog`, and `RootShape`/`TranscriptFrame40`
disjointness. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.FixB
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisR1
open ManySpend.RplPrem ManySpend.RplPrem.B2a ManySpend.RplPrem.Grammar
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

abbrev Pub := AspisRR.Public
abbrev Input := AspisR1.OraclePortStoredExperimentC4.Input

export AspisRR.FixB
  (duplexPred AllOutLog HonestStatementsOK DeliveredPatchGrammarOK
   NoPatchOnFailure PatchAnswersCoinOnly DeliveredTranscriptPred)

/-! ### Helper lemmas -/

theorem allOutLog_of_allOut {Q A R : Type} {P : R → Prop} {p : HonestCall.Program Q A R}
    (h : AllOut P p) (acc : List (Q × A)) :
    AllOutLog (fun _ r => P r) p acc := by
  induction p generalizing acc with
  | done r => exact h
  | ask q next ih =>
    intro a
    exact ih a (h a) ((q, a) :: acc)

theorem openingDomain_length : RawTranscriptFrameBytes.openingDomain.length = 29 := rfl

theorem reseed_length_62 (tag : AspisV8R19.DuplexFrames.Byte) (s : State) :
    (RawTranscriptFrameBytes.reseed tag s).length = 62 := by
  simp [RawTranscriptFrameBytes.reseed, openingDomain_length, bytes_length]

theorem reseed_take_openingDomain (tag : AspisV8R19.DuplexFrames.Byte) (s : State) :
    (RawTranscriptFrameBytes.reseed tag s).take 29 = RawTranscriptFrameBytes.openingDomain := by
  have hlen : RawTranscriptFrameBytes.openingDomain.length = 29 := rfl
  simp only [RawTranscriptFrameBytes.reseed, List.append_assoc]
  rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]

theorem duplexPred_reseed (tag : AspisV8R19.DuplexFrames.Byte) (s : State) :
    duplexPred (RawTranscriptFrameBytes.reseed tag s) = some s := by
  unfold duplexPred
  rw [if_pos ⟨reseed_take_openingDomain tag s, reseed_length_62 tag s⟩]
  exact BinRawByteCollisionTargets.trailing_frame _ s

theorem duplexPred_of_prefix_ne62 (s : State) (tail : Bytes)
    (hlen : (bytes s ++ tail).length ≠ 62) :
    duplexPred (bytes s ++ tail) = some s := by
  unfold duplexPred
  rw [if_neg (fun h => hlen h.2)]
  exact BinRawByteCollisionTargets.fixed_frame 0 [] s tail rfl

theorem duplexPred_absorb_of_len_ne62 (s : State) (row : Nat) (payload : Bytes)
    (hlen : (RawTranscriptFrameBytes.absorb s row payload).length ≠ 62) :
    duplexPred (RawTranscriptFrameBytes.absorb s row payload) = some s := by
  have heq : RawTranscriptFrameBytes.absorb s row payload =
      bytes s ++ ([0, RawTranscriptFrameBytes.label row] ++ payload) := by
    simp [RawTranscriptFrameBytes.absorb, List.append_assoc]
  rw [heq] at hlen ⊢
  exact duplexPred_of_prefix_ne62 s _ hlen

theorem duplexPred_challenge (s : State) :
    duplexPred (AspisRR.Fixed.challengeInput s) = some s := by
  apply duplexPred_of_prefix_ne62
  simp [bytes_length]

theorem duplexPred_advance (s : State) :
    duplexPred (AspisRR.Fixed.advanceInput s) = some s := by
  apply duplexPred_of_prefix_ne62
  simp [bytes_length]

private theorem semanticDomain_head :
    RawTranscriptFrameBytes.semanticDomain[0]? = some (85 : Fin 256) := by
  decide +kernel

private theorem semanticDomain_len :
    RawTranscriptFrameBytes.semanticDomain.length = 42 := rfl

theorem nodeAddress_not_transcriptFrame40 (x : AspisRR.Public) (l r : State) :
    ¬ TranscriptFrame40 x (AspisRR.Fixed.nodeAddress l r) := by
  intro ht
  have hlen : (AspisRR.Fixed.nodeAddress l r).length = 66 := by
    simp [AspisRR.Fixed.nodeAddress, bytes_length]
  rcases ht with ⟨root, he⟩ | ⟨s', row, pay, hrow, he⟩ | ⟨s', he⟩ | ⟨s', he⟩ | ⟨s', he⟩
  · have hh := congrArg (fun q : Bytes => q[0]?) he
    have hn0 : (AspisRR.Fixed.nodeAddress l r)[0]? = some (0x12 : Fin 256) := by
      simp [AspisRR.Fixed.nodeAddress]
    have hs0 : (AspisRR.Fixed.semanticStartAddress x root)[0]? = some (85 : Fin 256) := by
      unfold AspisRR.Fixed.semanticStartAddress RawTranscriptFrameBytes.publicInit
      simp only [List.append_assoc]
      rw [List.getElem?_append_left (by rw [semanticDomain_len]; omega)]
      exact semanticDomain_head
    rw [hn0, hs0] at hh
    have hv := congrArg Fin.val (Option.some.inj hh)
    omega
  · have hh := congrArg (fun q : Bytes => q[33]?) he
    have hn33 : (AspisRR.Fixed.nodeAddress l r)[33]? = some (0xFF : Fin 256) := by
      unfold AspisRR.Fixed.nodeAddress
      have h33 : ([0x12] ++ bytes l).length = 33 := by simp [bytes_length]
      rw [List.append_assoc, List.getElem?_append_right (by omega), h33]
      simp
    have ha33 : (RawTranscriptFrameBytes.absorb s' row pay)[33]? =
        some (RawTranscriptFrameBytes.label row) := by
      unfold RawTranscriptFrameBytes.absorb
      rw [List.append_assoc, List.getElem?_append_right (by rw [bytes_length]; omega), bytes_length]
      simp
    rw [hn33, ha33] at hh
    have hv := congrArg Fin.val (Option.some.inj hh)
    simp only [RawTranscriptFrameBytes.label] at hv
    omega
  · have hh := congrArg List.length he
    rw [hlen] at hh
    simp [AspisRR.Fixed.challengeInput, bytes_length] at hh
  · have hh := congrArg List.length he
    rw [hlen] at hh
    simp [AspisRR.Fixed.advanceInput, bytes_length] at hh
  · have hh := congrArg List.length he
    rw [hlen, reseed_length_62] at hh
    omega

end ManySpend.RplPrem.FixB
end
#print axioms ManySpend.RplPrem.FixB.allOutLog_of_allOut
#print axioms ManySpend.RplPrem.FixB.duplexPred_reseed
#print axioms ManySpend.RplPrem.FixB.duplexPred_absorb_of_len_ne62
#print axioms ManySpend.RplPrem.FixB.nodeAddress_not_transcriptFrame40
