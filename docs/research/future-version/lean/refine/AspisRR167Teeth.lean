import AspisRR167Staged
import AspisRR167BlindnessObstruction
import AspisRR166TerminalTeeth

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round167
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable

/-- The Merkle-parent diagnostic satisfies the CORRECTED honest cache
address shape. Its parent query is charged at the first label window. -/
theorem parent_cache_shape (label root : State) (secret : Fin 0 → State)
    (decode : Bytes → Bytes) :
    ∀ entry ∈ [(Fixed.nodeAddress label 0,root)],
      boundaryDanger (fun _ : Fin 1 => label) secret decode entry.1 := by
  intro entry mem
  have eq : entry = (Fixed.nodeAddress label 0,root) := List.mem_singleton.mp mem
  subst entry
  exact Or.inl ⟨0,parent_supplies_guess label⟩

/-- The candidate terminal epsilon has the three requested charges, once
apiece. This identity is not a proof of its general END target. -/
theorem terminalEps_formula (B C_H k Q N S : Nat) :
    terminalEps B C_H k Q N S =
      64*((C_H:ℚ)+k*Round133.C_V)*B/(2:ℚ)^256 +
      (Q:ℚ)*N/(256^32:ℚ) + (Nat.choose S 2:ℚ)/(256^32:ℚ) := by
  rw [terminalEps,Round160.duplicateEps_formula]
  norm_num [Round164.missingEps]

theorem missingEps_le_terminalEps (B C_H k Q N S : Nat) :
    Round164.missingEps B C_H k ≤ terminalEps B C_H k Q N S := by
  have secret : 0 ≤ (Q:ℚ)*N/(2:ℚ)^256 := by positivity
  have exceptional : 0 ≤ Round160.duplicateEps S := by
    unfold Round160.duplicateEps; positivity
  unfold terminalEps
  linarith

/-- The original round163 accepting fresh-salt satisfier satisfies the new
explicit epsilon via its existing probe gate, without a blindness claim. -/
theorem satisfier_terminal_target (D : LiteralByteProtocol.Decoder) :
    Round165.TerminalOnly.TerminalMissingTarget (Round163.T D) D
      (terminalEps Round163.N 0 1 Round163.Q Round163.N Round163.N) := by
  exact (Round166.satisfier_terminal_target D).2.2.trans
    (missingEps_le_terminalEps Round163.N 0 1 Round163.Q Round163.N Round163.N)

theorem satisfier_terminal_eps_lt_one :
    terminalEps Round163.N 0 1 Round163.Q Round163.N Round163.N < 1 := by
  rw [terminalEps_formula,Round163.numerical_Q]
  rw [Nat.choose_two_right]
  norm_num [Round163.N,Round133.C_V_value]

/-- END with one epsilon remaining on the accepting round163 fixture.
The general campaign terminal-arm target remains open. -/
theorem satisfier_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins)
    (eps_outside : ℚ) (outside : OutsideTarget (Round163.T D) D eps_outside) :
    weakMass (erase (Round163.T D)) ≤
      lazyMean (erase (Round163.T D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round163.T D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Round163.N 0 1 Round163.Q Round163.N Round163.N +
      6*1574126^2/(256^32 : ℚ) +
      (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + eps_outside := by
  have prior := Round166.satisfier_END D coins eps_outside outside
  have enlarged := missingEps_le_terminalEps Round163.N 0 1 Round163.Q Round163.N Round163.N
  change Round164.missingEps 524288 0 1 ≤ _ at enlarged
  linarith

#print axioms parent_cache_shape
#print axioms terminalEps_formula
#print axioms missingEps_le_terminalEps
#print axioms satisfier_terminal_target
#print axioms satisfier_terminal_eps_lt_one
#print axioms satisfier_END
end AspisRR.Round167
end
