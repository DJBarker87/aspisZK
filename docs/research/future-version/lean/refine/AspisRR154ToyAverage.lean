import AspisRR154Toy

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

namespace ToyAverage
open AspisV8R19.OracleResampling

def campaigns (D : LiteralByteProtocol.Decoder) (f : Input) : Fin 1 → Trace SRun (Outcome × Bool) :=
  fun _ => Toy.campaign D f

theorem average_one (D : LiteralByteProtocol.Decoder) (f : Input) (E : Round56.Observation → Prop) :
    averageMass (campaigns D f) (fun _ => E) ≤ 1 := by
  simpa only [averageMass,campaigns,mean_const] using Toy.mass_le_one (Toy.campaign D f) E

/-- All premises of the averaged endpoint, on one and the same nonempty tape space. -/
theorem joint_satisfier (D : LiteralByteProtocol.Decoder) (f : Input) (iv : State) :
    ChronologicalProviderFixed 1 0 Toy.code ∧
    ConditionalTableLawFixed (Round47.simulator Toy.runs) 1 Toy.code ∧
    Round71.SourceOpeningBudget Toy.code ∧
    (∀ (t : Fin 1) H, Round95.HonestRunsClassified Toy.code (run H (campaigns D f t)).2.2.2) ∧
    (∀ (t : Fin 1) H, firstReads emptyTable (eval H (erase (campaigns D f t))).1 ≤ 1111) ∧
    (∀ (t : Fin 1) H, (eval H (erase (campaigns D f t))).2.1.hashCalls ≤ 0) ∧
    (∀ (t : Fin 1) H, Round75.samplerReads H (campaigns D f t) = 0) ∧
    (∀ (t : Fin 1) (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaigns D f t) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 0) ∧
    AverageMissingTarget (campaigns D f) D 1 ∧
    AverageCollisionTarget (campaigns D f) iv 1111 1 ∧
    AverageDuplicateTarget (campaigns D f) 1 ∧
    AverageOutsideTarget (campaigns D f) D 1 ∧ AverageReuseTarget (campaigns D f) D 1 :=
  ⟨Toy.provider,Toy.law,Toy.sourceBudget,fun _ => Toy.honest D f,
    fun _ => Toy.budget D f,fun _ => Toy.hashBudget D f,fun _ => Toy.samplerTotal D f,
    fun _ => Toy.ownerBound D f,average_one D f _,average_one D f _,
    average_one D f _,average_one D f _,average_one D f _⟩

theorem evaluated (D : LiteralByteProtocol.Decoder) (f : Input) (coins : HonestIdeal.Coins) :
    mean (fun t : Fin 1 => weakMass (erase (campaigns D f t))) = 0 ∧
    mean (fun t : Fin 1 => lazyMean (erase (campaigns D f t)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaigns D f t))))) = 0 ∧
    averageMass (campaigns D f) (fun t => reused (campaigns D f t) coins) = 0 := by
  simpa only [campaigns,averageMass,mean_const] using Toy.evaluated D f coins

theorem END_numeric (D : LiteralByteProtocol.Decoder) (f : Input) (iv : State)
    (coins : HonestIdeal.Coins) : mean (fun t : Fin 1 => weakMass (erase (campaigns D f t))) ≤ (5:ℚ) := by
  have result := RR_end_average f.statement iv 1 0 1111 0 0 0 (Toy.sample f) Toy.runs Toy.code
    Toy.provider Toy.law Toy.sourceBudget (fun _ : Fin 1 => Toy.tape) (fun _ => Toy.tape)
    (Toy.adv f) D coins 1 1 1 1 1
    (fun _ => Toy.honest D f) (fun _ => Toy.budget D f) (fun _ => Toy.hashBudget D f)
    (fun _ => Toy.samplerTotal D f) (fun _ => Toy.ownerBound D f)
    (average_one D f _) (average_one D f _) (average_one D f _) (average_one D f _) (average_one D f _)
  change mean (fun t : Fin 1 => weakMass (erase (campaigns D f t))) ≤
    mean (fun t : Fin 1 => lazyMean (erase (campaigns D f t)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaigns D f t))))) +
    ((0+0+1111:Nat):ℚ)*((Nat.choose (264*0) 22:ℚ)/Nat.choose 262144 22)+1+1+1+1+1 at result
  rw [(evaluated D f coins).2.1] at result
  have num : Nat.choose 0 22 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [Nat.mul_zero,num,Nat.cast_zero,zero_div,mul_zero,add_zero,zero_add] at result
  norm_num at result
  exact result

#print axioms average_one
#print axioms joint_satisfier
#print axioms evaluated
#print axioms END_numeric
end ToyAverage
end AspisRR.Round154
end
