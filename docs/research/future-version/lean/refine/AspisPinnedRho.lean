import AspisPinnedChallengeDigits
import AspisPinnedSourceRead
import AspisPinnedSpecialChallenges
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
def PinnedRho : QM31Exact := (word 1891420045 413190407 1093543573 967485479 0 0 0 0).re
def PinnedRhoDigits : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1891420045,by norm_num [AspisCircleGroupOrder.P]⟩,⟨413190407,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1093543573,by norm_num [AspisCircleGroupOrder.P]⟩,⟨967485479,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem PinnedRhoRank : (R0C.ModuloField.blockRank reply0113).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv PinnedRhoDigits).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,PinnedRhoDigits,reply0113,byteState,octets,AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem PinnedRhoValue : SelectedChallengeMap.rhoOf (R0P.SemSource.semChal reply0113) = PinnedRho := by
  rw [R0P.SemSource.semChal,qm31_of_digits _ PinnedRhoDigits PinnedRhoRank]
  rfl
attribute [local irreducible] proofBytes

theorem pinned_query_tail_state_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    (Messages.queryTail H pinnedPublic proofBytes pinnedParsed).2 = reply0101 := by
  have hs := Messages.query_sampler_value D E pinnedPublic proofBytes pinnedParsed H
    (Messages.parsed_row_bounds _ _ pinned_parse_summed)
  dsimp only at hs
  rw [Messages.prefix_msgsOf D E pinnedPublic proofBytes pinnedParsed H 31 (by omega),
    Messages.msgsOf_off33 D E pinnedPublic proofBytes pinnedParsed H 31 (by omega)] at hs
  change (eval H (LiteralByteSampler.samp 31 (pinnedTranscript D E H 31)
    (pinnedInput.proof 31)).toProgram).2 = _ at hs
  rw [actual_query_challenge_of_recorded D E H hrecord] at hs
  exact (congrArg Prod.snd hs).symm

theorem pinned_rho_tail_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    SelectedChallengeMap.rhoOf (Messages.rhoTail H pinnedPublic proofBytes pinnedParsed).1 =
      PinnedRho := by
  have hst := pinned_query_tail_state_of_recorded D E H hrecord
  unfold Messages.rhoTail
  dsimp only
  rw [hst]
  change SelectedChallengeMap.rhoOf
    (R0P.SemSource.semChal (step H (H request0112)).1) = _
  rw [recorded_answer0112 H hrecord]
  have hs : (step H reply0112).1 = reply0113 := by
    change H request0113 = reply0113
    exact recorded_answer0113 H hrecord
  rw [hs,PinnedRhoValue]

#print axioms PinnedRhoRank
#print axioms PinnedRhoValue
#print axioms pinned_query_tail_state_of_recorded
#print axioms pinned_rho_tail_of_recorded
end AspisRefine.PinnedArithmetic
