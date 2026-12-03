import MultiRplBoundNr

/-! Algebraic reorganization of the FixE explicit bound (`AspisRRFixEFinal.lean:383-388`)
at `K = 1408`, `P = m * 10464` (`= 10464 * m`), `S = 1252 * b.calls`, `I = 1111 * b.submissions`,
`N = b.calls`, `extra = []`, `B4 = B4Prime b.calls (Nr b) 120`, `B3 = B3w b (1252 * b.calls) (1111 * b.submissions)`,
and `eps0 = eps0Unrounded b.calls 1111 0 0 initLen 0 b`, into `B_explicit_multi_nr b m initLen`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.RrFinalM

open ManySpend.RplBound ManySpend.MultiRplBound

theorem fixE_rhs_reorg (b : HonestCall.Budget) (m initLen : Nat)
    (hCard : Fintype.card AspisV8R19.SourceDuplexStep.State = 2^256) :
    let Nr := b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111
    let M := 0 + b.calls * (m * 10464)
    AspisRR.BlitzLevelBridge.Klevel b.work b.calls (b.work + 1252 * b.calls + 1111 * b.submissions) b.submissions +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * AspisRR.RealCaseR.kernelC 1408) +
        AspisR1.BinCombinedMerkleCollision.kappa Nr +
        ((Nr : ℚ) * (M : ℚ) / (Fintype.card AspisV8R19.SourceDuplexStep.State : ℚ)) +
        ((Nr : ℚ) * 16842752 / (Fintype.card AspisV8R19.SourceDuplexStep.State : ℚ))) +
      ManySpend.Rpl.B4.B4Prime b.calls Nr 120 +
      ManySpend.RplHiddenW.B3w b (1252 * b.calls) (1111 * b.submissions) +
      (eps0Unrounded b.calls 1111 0 0 initLen 0 b +
        (b.calls : ℚ) * (((Nr + b.calls * (m * 10464) : Nat) : ℚ) *
          ManySpend.SimFresh.epsPProved +
          (ManySpend.SimFresh.epsPProved + ManySpend.SimCons.epsCProved))) =
    B_explicit_multi_nr b m initLen := by
  intro Nr M
  have hM : M = M_targets_multi b m := by
    dsimp only [M, M_targets_multi, P_labels_multi]
    rw [Nat.zero_add, Nat.mul_comm m 10464]
  have hP : m * 10464 = P_labels_multi m := by
    dsimp only [P_labels_multi]
    exact Nat.mul_comm m 10464
  have hNr : Nr = ManySpend.RplBound.Nr b := rfl
  have hB3 : ManySpend.RplHiddenW.B3w b (1252 * b.calls) (1111 * b.submissions) = term4B3w b :=
    term4_withheld_eq b
  have hT6 : eps0Unrounded b.calls 1111 0 0 initLen 0 b = term6Eps0 b initLen := rfl
  have hT1 : AspisRR.BlitzLevelBridge.Klevel b.work b.calls
      (b.work + 1252 * b.calls + 1111 * b.submissions) b.submissions = term1Klevel b := rfl
  rw [hCard, hM, hP, hNr, hB3, hT6, hT1]
  unfold B_explicit_multi_nr term2RootMulti term5SwapMulti epsRead delta0
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  ring

end ManySpend.RrFinalM
end

#print axioms ManySpend.RrFinalM.fixE_rhs_reorg
