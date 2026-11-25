import AspisRRSalt152Good

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt152
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145
open AspisRR.RoundSalt146 AspisRR.RoundSalt147 AspisRR.RoundSalt148
open AspisRR.RoundSalt149 AspisRR.RoundSalt150 AspisRR.RoundSalt151
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean endObservation

def terminalMass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) : ℚ :=
  mean (fun s : Fin (8*n) → NZ =>
    lazyMean (endObservation D s m k post dec) emptyTable
      (fun z => ind (terminalPreimage shown m k f i z.2)))

/-- Original one-call END material mass. F, SQ, LQ, SB, LB and EF are displayed
separately; no injectivity assumption survives in this statement. -/
theorem terminal_mass_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    terminalMass D shown m k f i post dec ≤
      66/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256 +
      seedTwo n + saltTwo n + entropyTerm n := by
  have h := original_good_bound (inventoryData D)
    (fun s (_ : EntropyCoins n) => endObservation D s m k post dec)
    (coordinate m k f i)
    (fun _ _ z => terminalPreimage shown m k f i z.2)
  have accounted : terminalMass D shown m k f i post dec ≤
      terminalGoodMass D shown m k f i post dec + seedTwo n + saltTwo n + entropyTerm n := by
    simpa only [terminalMass,terminalGoodMass,mean_const,seedTwo,saltTwo,entropyTerm,
      RoundSalt131.derivation_count] using h
  have good := terminal_good_bound D shown factors m k f i post dec base Z budget
  linarith

#print axioms terminal_mass_bound
end AspisRR.RoundSalt152
end
