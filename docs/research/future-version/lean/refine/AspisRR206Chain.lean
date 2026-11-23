import AspisRR206AliasG

/-! Round 206, item 4 with the alias term discharged: the non-fresh chain bound.

`nonfresh_chain_total`: the average of the non-fresh chain of round 203's `staged_fb_le_split`
over the tape-and-salt coordinates and the labels is at most the sum over the `n` stages of

  `(Q_j + Q_j 262142)/2^256 + Q_j 262143/2^256`   (`nhe_mass`: `TouchLab` and `NodeHit`)
  `+ (Q_j + Q_j 262142)/2^256 + 2 Q_j/2^256`      (`lf_mass`: `Hit` and positions 0, 1)
  `+ C(262142, 2)/2^256 + Pal/2^256`              (`alias_mass`),

with `Pal = 262145 * 262144 / 2 + 262145 * 262142`, `Q_j = Qv j` the budget before call `j`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round206
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204 AspisRR.Round205
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

theorem nonfresh_chain_total {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (Qv : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyH TT (stagedTau τ labels) 1 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
            (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
            (fun _ _ => 0)) else 0) ≤
      ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + Pal / (2 : ℚ)^256)) :=
  nonfresh_chain_mass C D Qv budget (fun _ => Round160.duplicateEps 262142 + Pal / (2 : ℚ)^256)
    (fun m H => alias_mass C H m)

#print axioms nonfresh_chain_total
end AspisRR.Round206
end
