import AspisRRObligationRemainingFixed
import AspisRRObligationPublicHybridLaw

/-! The hybrid observer is pinned to the operational H interpreter, not an
arbitrary law vector. Delta is the round-18 constant. Additive source bounds
remain named inputs; no useful numerical value is claimed for them. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortStoredExperimentC4 AspisRR.Operational
open AspisRR.LazyContext AspisRR.HonestIdeal

abbrev HybridObserver := Nat → (PublicRecord → ℚ) → ℚ

variable {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]

def operationalHybrid
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) : HybridObserver :=
  fun j f => mean (fun t => lazyMean
    (H j sample entry sim (nc t) (pc t) D d adv) (fun _ => none)
    (fun r => f (publicRecord r)))

def HybridAdmissible
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (family : HybridObserver) : Prop :=
  family = operationalHybrid sample entry sim nc pc D d adv

def PublicHybridLawFixed (cap : Nat) (family : HybridObserver)
    (epsilonSim epsilonErase epsilonAlias : Nat → ℚ) : Prop :=
  (∀ j < cap, 0 ≤ epsilonSim j ∧ 0 ≤ epsilonErase j ∧ 0 ≤ epsilonAlias j) ∧
  ∀ j < cap, ∀ f : PublicRecord → ℚ, Bounded f →
    family j f ≤ poleFactor deltaBar ^ 8 *
      (family (j+1) f + epsilonSim j + epsilonErase j + epsilonAlias j)

/-- Any actual adjacent public-test violation survives EVERY admissible
observer. The witness is a concrete rational strict inequality, not a renamed
assumption that PublicHybridLawFixed fails. -/
theorem public_test_gap_fails
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (family : HybridObserver)
    (admissible : HybridAdmissible sample entry sim nc pc D d adv family)
    (cap j : Nat) (within : j < cap)
    (epsilonSim epsilonErase epsilonAlias : Nat → ℚ)
    (f : PublicRecord → ℚ) (bounded : Bounded f)
    (gap : poleFactor deltaBar ^ 8 *
      (operationalHybrid sample entry sim nc pc D d adv (j+1) f +
        epsilonSim j + epsilonErase j + epsilonAlias j) <
      operationalHybrid sample entry sim nc pc D d adv j f) :
    ¬ PublicHybridLawFixed cap family epsilonSim epsilonErase epsilonAlias := by
  intro good
  have bound := good.2 j within f bounded
  rw [admissible] at bound
  exact (not_le_of_gt gap) bound

/-- Zeroing all observations makes density vacuous but fails attachment as
soon as one operational test has nonzero expectation. -/
theorem zero_hybrid_not_admissible
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (j : Nat) (f : PublicRecord → ℚ)
    (nonzero : operationalHybrid sample entry sim nc pc D d adv j f ≠ 0) :
    ¬ HybridAdmissible sample entry sim nc pc D d adv (fun _ _ => 0) := by
  intro eq
  exact nonzero (congrFun (congrFun eq j) f).symm

theorem operational_hybrid_admissible
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) :
    HybridAdmissible sample entry sim nc pc D d adv
      (operationalHybrid sample entry sim nc pc D d adv) := rfl

/-- The original consumer's exact public-density formula, now obtained only
for an admissible operational family and the fixed delta. This projects an
OPEN density premise; it is not a per-history-to-public transport proof. -/
theorem public_density_of_fixed
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (family : HybridObserver) (cap : Nat)
    (epsilonSim epsilonErase epsilonAlias : Nat → ℚ)
    (admissible : HybridAdmissible sample entry sim nc pc D d adv family)
    (law : PublicHybridLawFixed cap family epsilonSim epsilonErase epsilonAlias) :
    PublicHybridDensity cap sample entry sim nc pc D d adv deltaBar
      epsilonSim epsilonErase epsilonAlias := by
  have bound := law.2
  rw [admissible] at bound
  exact bound

#print axioms public_test_gap_fails
#print axioms zero_hybrid_not_admissible
#print axioms operational_hybrid_admissible
#print axioms public_density_of_fixed
end AspisRR.Fixed
end
