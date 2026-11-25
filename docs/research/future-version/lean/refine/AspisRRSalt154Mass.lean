import AspisRRSalt154Bridge

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt154
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt143
open AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt149
open AspisRR.RoundSalt150 AspisRR.RoundSalt151 AspisRR.RoundSalt152
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean RoundSalt153.commonEnd endObservation

abbrev CallCoordinate := Fin 8 × Fin 3 × Fin 262144

def commonCoordinateMass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (m : Fin n) (c : CallCoordinate)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) : ℚ :=
  mean (fun s : Fin (8*n) → NZ => lazyMean (RoundSalt153.commonEnd D s m post dec)
    emptyTable (fun z => ind (terminalPreimage shown m c.1 c.2.1 c.2.2
      (RoundSalt153.selected z.2 c.1))))

/-- The marginal is a law equality, including the private diagnostic reads. -/
theorem common_coordinate_mass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (m : Fin n) (c : CallCoordinate)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    commonCoordinateMass D shown m c post dec =
      terminalMass D shown m c.1 c.2.1 c.2.2 post dec := by
  unfold commonCoordinateMass terminalMass
  apply mean_congr
  intro s
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  exact congrArg (fun e => ind (terminalPreimage shown m c.1 c.2.1 c.2.2 e))
    (common_selected_at D s m c.1 H post dec)

def commonUnionMass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) : ℚ :=
  mean (fun s : Fin (8*n) → NZ => lazyMean (RoundSalt153.commonEnd D s m post dec)
    emptyTable (fun z => ind (∃ c : CallCoordinate,
      terminalPreimage shown m c.1 c.2.1 c.2.2 (RoundSalt153.selected z.2 c.1))))

/-- Union on one common experiment, with every excluded branch still paid. -/
theorem common_union_mass_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    commonUnionMass D shown m post dec ≤
      (6291456:ℚ) * (66/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) +
        2*Z/(2:ℚ)^256 + seedTwo n + saltTwo n + entropyTerm n) := by
  have union : commonUnionMass D shown m post dec ≤
      mean (fun s : Fin (8*n) → NZ => ∑ c : CallCoordinate,
        lazyMean (RoundSalt153.commonEnd D s m post dec) emptyTable
          (fun z => ind (terminalPreimage shown m c.1 c.2.1 c.2.2
            (RoundSalt153.selected z.2 c.1)))) := by
    unfold commonUnionMass
    apply mean_mono
    intro s
    exact lazy_finite_union (RoundSalt153.commonEnd D s m post dec) emptyTable
      (fun c : CallCoordinate => fun z => terminalPreimage shown m c.1 c.2.1 c.2.2
        (RoundSalt153.selected z.2 c.1))
  have sum_eq : (mean (fun s : Fin (8*n) → NZ => ∑ c : CallCoordinate,
        lazyMean (RoundSalt153.commonEnd D s m post dec) emptyTable
          (fun z => ind (terminalPreimage shown m c.1 c.2.1 c.2.2
            (RoundSalt153.selected z.2 c.1))))) =
      ∑ c : CallCoordinate, terminalMass D shown m c.1 c.2.1 c.2.2 post dec := by
    rw [RoundSalt9.mean_sum_fin]
    apply Finset.sum_congr rfl
    intro c _
    exact common_coordinate_mass D shown m c post dec
  have bounded := Finset.sum_le_sum (s := (Finset.univ : Finset CallCoordinate))
    (fun c _ => terminal_mass_bound D shown factors m c.1 c.2.1 c.2.2 post dec base Z budget)
  have size : Fintype.card CallCoordinate = 6291456 := by
    simp only [CallCoordinate, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_univ, size, nsmul_eq_mul] at bounded
  exact (le_trans union (le_of_eq sum_eq)).trans bounded

#print axioms common_coordinate_mass
#print axioms common_union_mass_bound
end AspisRR.RoundSalt154
end
