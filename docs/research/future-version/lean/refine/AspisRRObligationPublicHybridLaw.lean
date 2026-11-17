import AspisRRHonestChain

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Operational

/-- Privacy's public hybrid join, with exactly the existing PublicHybridDensity
quantifiers and pole exponent. This is an interface alias, not a discharge.
The privacy proof must derive it from the per-history simulator comparison,
PoleSetBound, PoleAfterCommit, honest compiler identities, and public erasure/
alias analysis, including bottom and rejected histories. Neither those named
premises nor ConditionalTableLaw alone imply this inequality. -/
def PublicHybridLaw {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]
    (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (δ : ℚ) (εSim εErase εAlias : Nat → ℚ) : Prop :=
  PublicHybridDensity cap sample entry sim nc pc D d adv δ εSim εErase εAlias
end AspisRR.Obligations
end
