import AspisRR155Satisfier
import AspisRR155Saving

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round154
attribute [local instance] Classical.propDecidable

def campaigns (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) :
    Fin 1 → Trace SRun (Outcome × Bool) := fun _ => campaign base D x

theorem averaged_targets (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) (iv : State) :
    AverageMissingTarget (campaigns base D x) D 1 ∧
    AverageCollisionTarget (campaigns base D x) iv (Round89.cellCount 18+1187) 1 ∧
    AverageDuplicateTarget (campaigns base D x) 1 ∧
    AverageOutsideTarget (campaigns base D x) D 1 ∧
    AverageReuseTarget (campaigns base D x) D 1 := by
  have one (E : Round56.Observation → Prop) : averageMass (campaigns base D x) (fun _ => E) ≤ 1 := by
    simpa only [averageMass,campaigns,mean_const] using Toy.mass_le_one (campaign base D x) E
  exact ⟨one _,one _,one _,one _,one _⟩

theorem END_average_instantiated (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (iv : State) (coins : HonestIdeal.Coins) :
    mean (fun t : Fin 1 => weakMass (erase (campaigns base D x t))) ≤ residualExpression + 5 := by
  obtain ⟨hm,hc,hd,ho,hr⟩ := averaged_targets base D x iv
  have result := RR_end_average x iv 1 (Round89.cellCount 18+75) (Round89.cellCount 18+1187) 1 0 1
    (sample x) (publishedRuns base) (publishedCode base) (published_provider base)
    (published_law base) (published_sourceBudget base) (fun _ : Fin 1 => tape) (fun _ => tape)
    (adv x) D coins 1 1 1 1 1
    (fun _ => honest base D x) (fun _ => budget base D x) (fun _ => hashBudget base D x)
    (fun _ => samplerTotal base D x) (fun _ => ownerBound base D x) hm hc hd ho hr
  change mean (fun t : Fin 1 => weakMass (erase (campaigns base D x t))) ≤
    mean (fun t : Fin 1 => lazyMean (erase (campaigns base D x t)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaigns base D x t))))) +
    residualExpression + 1 + 1 + 1 + 1 + 1 at result
  simp only [campaigns,mean_const,(evaluated base D x iv coins).2.1] at result ⊢
  linarith

/-- A closed public input and leaf instance instantiate the whole conjunction. -/
theorem closed_joint_satisfier (D : LiteralByteProtocol.Decoder) (iv : State) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (publishedCode fixedBase) ∧
    ConditionalTableLawFixed (Round47.simulator (publishedRuns fixedBase)) 1 (publishedCode fixedBase) ∧
    Round71.SourceOpeningBudget (publishedCode fixedBase) ∧
    (∀ H, Round95.HonestRunsClassified (publishedCode fixedBase)
      (run H (campaign fixedBase D fixedPublic)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (campaign fixedBase D fixedPublic))).1 ≤
      Round89.cellCount 18+1187) ∧
    (∀ H, (eval H (erase (campaign fixedBase D fixedPublic))).2.1.hashCalls ≤ 0) ∧
    (∀ H, Round75.samplerReads H (campaign fixedBase D fixedPublic) = 1) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign fixedBase D fixedPublic) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    MissingTarget (campaign fixedBase D fixedPublic) D 1 ∧
    CollisionTarget (campaign fixedBase D fixedPublic) iv (Round89.cellCount 18+1187) 1 ∧
    DuplicateTarget (campaign fixedBase D fixedPublic) 1 ∧
    OutsideTarget (campaign fixedBase D fixedPublic) D 1 ∧ ReuseTarget (campaign fixedBase D fixedPublic) D 1 :=
  joint_satisfier fixedBase D fixedPublic iv

#print axioms score_flatMap
#print axioms score_div
#print axioms sum_div
#print axioms lengthBytes_size
#print axioms averaged_targets
#print axioms END_average_instantiated
#print axioms closed_joint_satisfier
end AspisRR.Round155
end
