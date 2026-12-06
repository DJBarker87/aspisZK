import AspisRR155Campaign
import AspisRR155SourceShape

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable

/-- All endpoint premises on a single campaign with real oracle reads. -/
theorem joint_satisfier (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) (iv : State) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (publishedCode base) ∧
    ConditionalTableLawFixed (Round47.simulator (publishedRuns base)) 1 (publishedCode base) ∧
    Round71.SourceOpeningBudget (publishedCode base) ∧
    (∀ H, Round95.HonestRunsClassified (publishedCode base) (run H (campaign base D x)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (campaign base D x))).1 ≤ Round89.cellCount 18+1187) ∧
    (∀ H, (eval H (erase (campaign base D x))).2.1.hashCalls ≤ 0) ∧
    (∀ H, Round75.samplerReads H (campaign base D x) = 1) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign base D x) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    MissingTarget (campaign base D x) D 1 ∧
    CollisionTarget (campaign base D x) iv (Round89.cellCount 18+1187) 1 ∧
    DuplicateTarget (campaign base D x) 1 ∧ OutsideTarget (campaign base D x) D 1 ∧
    ReuseTarget (campaign base D x) D 1 :=
  ⟨published_provider base,published_law base,published_sourceBudget base,honest base D x,
    budget base D x,hashBudget base D x,samplerTotal base D x,ownerBound base D x,
    Toy.mass_le_one _ _,Toy.mass_le_one _ _,Toy.mass_le_one _ _,Toy.mass_le_one _ _,Toy.mass_le_one _ _⟩

theorem forgery_fields (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) :
    (eval H (erase (campaign base D x))).2.1.forgery.statement = x ∧
    (eval H (erase (campaign base D x))).2.1.forgery.stored = [] := by
  rw [← run_projection,(actual base D x H).2.1]
  exact (published_fields base x (sampledHistory (H [])) H).2

theorem rejected (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : (eval H (erase (campaign base D x))).2.2 ≠ true := by
  intro ok
  let G := VisitTrace.game (sample x) (publishedCode base) tape tape (adv x) 0 [] [] 0 ⟨emptyTable,[],[]⟩
  have proj : (eval H (erase (campaign base D x))).2.1 = (eval H (erase G)).2 := by
    simp only [campaign,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval]
    rfl
  rw [campaign,VisitTrace.erase_experiment] at ok
  obtain ⟨p,q,parsed,_⟩ := Round51.accepted_paths D (erase G) H ok
  rw [← proj,(forgery_fields base D x H).2] at parsed
  have header := AspisOneTx.parseSummed_header [] p parsed
  have len := ((AspisOneTx.acceptsSummed_iff []).mp header.1).1
  simp at len

theorem not_new (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : ¬ NewStatement (eval H (erase (campaign base D x))) := by
  rw [← run_projection]
  change ¬ (run H (campaign base D x)).2.1.1.forgery.statement ∉
    (run H (campaign base D x)).2.1.1.queried
  rw [(actual base D x H).2.1]
  have fields := (published_fields base x (sampledHistory (H [])) H).2.1
  change (outcome x (eval H (publishedCode base 0 x (sampledHistory (H [])))).2).forgery.statement = x at fields
  simp only [outcome,fields,List.mem_singleton,not_not]
  exact fields

theorem evaluated (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (iv : State) (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign base D x)) = 0 ∧
    lazyMean (erase (campaign base D x)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign base D x)))) = 0 ∧
    mass (campaign base D x) (reused (campaign base D x) coins) = 0 ∧
    mass (campaign base D x)
      (Round117.acceptedResidual D iv (Round89.cellCount 18+1187) (campaign base D x) coins) = 0 := by
  have weak : weakMass (erase (campaign base D x)) = 0 := by
    unfold weakMass
    calc
      _ = lazyMean (erase (campaign base D x)) emptyTable (fun _ => (0:ℚ)) := by
        apply OracleProgramLawExt.lazyMean_eq_of_eval
        intro H
        simp [WinRR,not_new base D x H,mean_const]
      _ = 0 := FS.lazyMean_const _ _ _
  have fresh : lazyMean (erase (campaign base D x)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign base D x)))) = 0 := by
    calc
      _ = lazyMean (erase (campaign base D x)) emptyTable (fun _ => (0:ℚ)) := by
        apply OracleProgramLawExt.lazyMean_eq_of_eval
        intro H
        simp [HonestIdeal.coinScore,HonestIdeal.indicator,RootSplit.FreshKS,
          HonestIdeal.KSFailure,rejected base D x H,mean_const]
      _ = 0 := FS.lazyMean_const _ _ _
  have noReuse (H : Bytes → State) : ¬ reused (campaign base D x) coins (run H (campaign base D x)) := by
    rw [reused,run_projection]
    exact fun h => not_new base D x H h.2.1
  have zero (E : Round56.Observation → Prop)
      (never : ∀ H, ¬ E (run H (campaign base D x))) : mass (campaign base D x) E = 0 := by
    unfold mass
    calc
      _ = lazyMean (Round104.materialize (campaign base D x)) emptyTable (fun _ => (0:ℚ)) := by
        apply OracleProgramLawExt.lazyMean_eq_of_eval
        intro H
        rw [Round104.materialize_eval]
        simp only [if_neg (never H)]
      _ = 0 := FS.lazyMean_const _ _ _
  exact ⟨weak,fresh,zero _ noReuse,zero _ (fun H h => noReuse H h.1)⟩

def residualExpression : ℚ :=
  (1112:ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22)

/-- The displayed K=1 expression is positive without evaluating either binomial. -/
theorem residual_positive : 0 < residualExpression := by
  have num : 0 < Nat.choose 264 22 := Nat.choose_pos (by omega)
  have den : 0 < Nat.choose 262144 22 := Nat.choose_pos (by omega)
  exact mul_pos (by norm_num : (0:ℚ) < 1112)
    (div_pos (by exact_mod_cast num) (by exact_mod_cast den))

theorem END_instantiated (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (iv : State) (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign base D x)) ≤ residualExpression + 5 := by
  have result := RR_end x iv 1 (Round89.cellCount 18+75) (Round89.cellCount 18+1187) 1 0 1
    (sample x) (publishedRuns base) (publishedCode base) (published_provider base)
    (published_law base) (published_sourceBudget base) tape tape (adv x) D coins 1 1 1 1 1
    (honest base D x) (budget base D x) (hashBudget base D x) (samplerTotal base D x)
    (ownerBound base D x) (Toy.mass_le_one _ _) (Toy.mass_le_one _ _) (Toy.mass_le_one _ _)
    (Toy.mass_le_one _ _) (Toy.mass_le_one _ _)
  change weakMass (erase (campaign base D x)) ≤
    lazyMean (erase (campaign base D x)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign base D x)))) +
    residualExpression + 1 + 1 + 1 + 1 + 1 at result
  rw [(evaluated base D x iv coins).2.1] at result
  linarith

#print axioms joint_satisfier
#print axioms forgery_fields
#print axioms rejected
#print axioms not_new
#print axioms evaluated
#print axioms residual_positive
#print axioms END_instantiated
end AspisRR.Round155
end
