import AspisHonestOracleRows

/-! Zero sampler outputs via rank identities, not reduction of the positional
rank numeral or tower-cardinality encodings. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestZeroChallenge
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 FS2.Duplex AspisR1
open AspisCircleGroupOrder
open HonestOracle HonestOracleRows

theorem blockRank_zero : R0C.ModuloField.blockRank (0 : State) = 0 := by
  apply Fin.ext
  rw [R0C.ModuloField.blockRank_value]
  simp

theorem qm31Rank_zero : R0P.SemSource.qm31Rank 0 = 0 := by
  have hz : finFunctionFinEquiv (fun _ : Fin 4 => (0 : Fin P)) = 0 := by
    apply Fin.ext
    simp
  rw [R0P.SemSource.qm31Rank, Equiv.trans_apply, ← hz, Equiv.symm_apply_apply]
  rfl

theorem qm31Sample_zero : R0P.SemSource.qm31Sample (0 : State) = 0 := by
  have hz : R0C.ModuloCounting.reduce (by positivity : 0 < P^4)
      (0 : Fin (256^32)) = 0 := by
    apply Fin.ext
    exact Nat.zero_mod _
  rw [R0P.SemSource.qm31Sample, blockRank_zero, hz, qm31Rank_zero]

theorem semChal_zero : R0P.SemSource.semChal (0 : State) = 0 := by
  rw [R0P.SemSource.semChal, qm31Sample_zero, map_zero]

/-- In particular chi, theta, mu and eta are actually zero at these samplers'
addresses for every prefix/message, rather than a requested oracle contract. -/
theorem semantic_row_zero (blocks : Fin 8 → State) (i : Nat) (lo : 0 < i) (hi : i < 25)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D])
      i P (.payload m)).toProgram).2 = (.ordinary 0, 0) := by
  rw [ordinary_row blocks i (by omega) (by omega) (by omega) (by omega),
    SelectedTranscriptParams.params_sigma, SelectedChallengeMap.semantic_row i hi, semChal_zero]

#print axioms blockRank_zero
#print axioms qm31Rank_zero
#print axioms qm31Sample_zero
#print axioms semChal_zero
#print axioms semantic_row_zero
end AspisRefine.HonestZeroChallenge
