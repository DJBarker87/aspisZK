import AspisHonestOracleSchedule
import AspisHonestAuthenticationJoin

/-! The running chosen-value table has one explicit total-oracle realization.
All ordinary raw squeeze blocks are zero; gamma is the actual nonzero mapper's
image of zero, not an assumed zero challenge. Query blocks are the chosen eight.
This does not construct the complete stored messages/causal protocol instance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestChosenValues
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 FS2.Duplex AspisR1
open HonestOracle HonestOracleRows HonestZeroChallenge HonestOracleSchedule


theorem ordinary_zero : R0C.ModuloField.ordinary (0 : State) = 0 := by
  have hz : R0C.ModuloCounting.reduce (by positivity : 0 < AspisCircleGroupOrder.P^8)
      (0 : Fin (256^32)) = 0 := by
    apply Fin.ext
    exact Nat.zero_mod _
  rw [R0C.ModuloField.ordinary,blockRank_zero,hz,R0C.ModuloField.fieldRank_zero]

theorem sigma_zero (i : Nat) (hi : i ≠ 27) : SelectedTranscriptParams.params.σ i 0 = 0 := by
  rw [SelectedTranscriptParams.params_sigma]
  unfold SelectedChallengeMap.sigma
  rw [if_neg hi]
  split
  · exact ordinary_zero
  · split
    · rfl
    · exact semChal_zero

theorem gamma_read : SelectedTranscriptParams.params.σ 27 0 = R0C.ModuloField.gamma 0 ∧
    R0C.ModuloField.gamma 0 ≠ 0 := by
  exact ⟨rfl,R0C.ModuloField.gamma_ne_zero 0⟩

/-- Rows 1--25, 28--30, 32 and 33--39, at their literal byte addresses.
The shape premises only select ordinary rows and a payload constructor. -/
theorem literal_zero (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (h26 : i ≠ 26) (h27 : i ≠ 27) (h31 : i ≠ 31)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (payload : SelectedTranscriptParams.Message) (hm : LiteralTranscript.erase m = .payload payload) :
    (eval (oracle HonestQueryWords.block) (LiteralByteSampler.samp i P m).toProgram).2 =
      (.ordinary 0,0) := by
  rw [ordinary_literal _ i hi h0 h26 h31 P m payload hm,sigma_zero i h27]

theorem reseed_literal (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval (oracle HonestQueryWords.block) (LiteralByteSampler.samp 26 P (.payload m)).toProgram).2 =
      (.ordinary 0, oracle HonestQueryWords.block (OpeningReseedFrame.frame P.statement.tag 0)) := by
  rw [sampler_value]
  have h := reseed_bounded HonestQueryWords.block (LiteralTranscript.erasePrefix P) m
  rw [sigma_zero 26 (by omega)] at h
  exact h

/-- The ordinary chosen-value addresses are also distinct from every sampler
block address. Both kinds are the actual flattened shared-oracle addresses. -/
theorem ordinary_query_distinct (i : Nat) (hi : i < 40) (hq : i ≠ 31) (j : Fin 8) :
    squeeze (bytes (absorbed (SelectedTranscriptParams.label i))) ≠
      squeeze (bytes (code ⟨240+j.val,by omega⟩)) := by
  rw [ordinary_absorbed i hi hq]
  intro h
  have he := code_injective (AspisV8R19.UniformStateFirstHit.bytes_injective (squeeze_injective h))
  have hv := congrArg Fin.val he
  rw [label_value i hi] at hv
  change 160+i = 240+j.val at hv
  have := j.isLt
  omega

#print axioms ordinary_zero
#print axioms sigma_zero
#print axioms gamma_read
#print axioms literal_zero
#print axioms reseed_literal
#print axioms ordinary_query_distinct
end AspisRefine.HonestChosenValues
