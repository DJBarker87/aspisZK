import AspisRR154Average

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

namespace Toy

def emptyRun : SRun := ⟨[],[],none⟩
def code (_ : Fin 1) (x : Public) (h : History) : Program Bytes State (JointCall SRun) :=
  .done (Round47.replay x h emptyRun)
def runs (_ : Public) (_ : History) : Law SRun := [(emptyRun,1)]
def tape (_ : Nat) : Fin 1 := 0
def sample (f : Input) (_ : Nat) (_ : Fin 1) : Program Bytes State Public := .done f.statement
def bad (f : Input) : Input := {f with stored := []}
def adv (f : Input) : Adversary := .prove_h 0 (fun _ => .output (bad f))
def campaign (D : LiteralByteProtocol.Decoder) (f : Input) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (sample f) code tape tape (adv f) 0 [] [] 0 ⟨emptyTable,[],[]⟩)
def outcome (f : Input) : Outcome := ⟨bad f,[f.statement],[f.statement],0,1⟩

/-- Keep the terminal verifier opaque; induct only on its query tree. -/
def finish (o : Outcome) : Program Bytes State Bool → Trace SRun (Outcome × Bool)
  | .done b => .done (o,b)
  | .ask a next => .ask .verifier a (fun v => finish o (next v))

theorem finish_eq (o : Outcome) (P : Program Bytes State Bool) :
    finish o P = seq (lift .verifier P) (fun b => .done (o,b)) := by
  induction P with
  | done b => rfl
  | ask a next ih => simp only [finish,lift,seq]; congr 1; funext v; exact ih v

theorem shape (D : LiteralByteProtocol.Decoder) (f : Input) :
    campaign D f = .visit f.statement ⟨emptyTable,[],[]⟩
      (Round47.replay f.statement ⟨emptyTable,[],[]⟩ emptyRun)
      (finish (outcome f) (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (bad f))) := by
  rw [finish_eq]
  rfl

theorem finish_properties (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool) :
    (run H (finish o P)).1 = (eval H P).1 ∧
    (run H (finish o P)).2.1.1 = o ∧ (run H (finish o P)).2.2.2 = [] := by
  induction P with
  | done b => exact ⟨rfl,rfl,rfl⟩
  | ask a next ih =>
    obtain ⟨log,out,calls⟩ := ih (H a)
    exact ⟨congrArg (List.cons (a,H a)) log,out,calls⟩

theorem finish_cuts (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    ∀ f ∈ Round72.cuts H (finish o P) log calls,
      f.beforeCalls = calls ∧ f.origin = .verifier := by
  induction P generalizing log with
  | done b => simp [finish,Round72.cuts]
  | ask a next ih =>
    intro f mem
    rcases List.mem_cons.mp mem with eq | mem
    · subst f; exact ⟨rfl,rfl⟩
    · exact ih (H a) _ f mem

theorem provider : ChronologicalProviderFixed 1 0 code := by
  refine ⟨by omega,?_⟩
  intro t x h H
  simp [code,emptyRun,eval,Round47.replay,PVSim.Round23.replay,SRun.erase,
    PVSim.Round23.execute,AspisRR.LazyContext.finalTable]

theorem law : ConditionalTableLawFixed (Round47.simulator runs) 1 code := by
  refine ⟨by omega,?_,?_⟩
  · intro x h; simp [Round47.simulator,runs,IsLaw]
  · intro x h f
    simp [Round47.simulator,runs,code,AspisV8R19.OracleResampling.mean,lazyMean]

theorem sourceBudget : Round71.SourceOpeningBudget code := by
  intro seed x h H
  simp [code,eval,Round47.replay,emptyRun,Round71.OpeningBudget,Round71.openings,SRun.erase]

theorem classified : Round89.HonestRunsClassified code := by
  refine ⟨⟨⟨(Round86.h2_corrected_iff code).mpr ?_,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    exact Round54.honest_satisfier.1 () x h H
  · intro seed x h H
    exact Round68.honest_satisfier.2 () x h H
  · intro seed x h H i s v hit
    simp [code,eval] at hit
  · intro seed x h H i a v
    dsimp only
    intro hit
    simp [code,eval] at hit

theorem actual_properties (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    (run H (campaign D f)).2.1.1 = outcome f ∧
    ∃ v, (run H (campaign D f)).2.2.2 = [v] ∧
      ∀ cut ∈ Round72.cuts H (campaign D f) [] [],
        cut.beforeCalls = [v] ∧ cut.origin = .verifier := by
  rw [shape]
  have props := finish_properties H (outcome f) (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (bad f))
  let v : Invocation SRun := ⟨f.statement,⟨emptyTable,[],[]⟩,
    Round47.replay f.statement ⟨emptyTable,[],[]⟩ emptyRun,
    (run H (finish (outcome f) (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (bad f)))).1⟩
  refine ⟨props.2.1,v,?_,?_⟩
  · simp only [run,props.2.2,v]
  · intro cut mem
    simpa only [Round72.cuts,List.nil_append] using
      finish_cuts H (outcome f) (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (bad f)) [] [_] cut mem

theorem honest (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    Round95.HonestRunsClassified code (run H (campaign D f)).2.2.2 := by
  obtain ⟨_,v,calls,_⟩ := actual_properties D f H
  exact ⟨classified,by rw [calls]; exact Round95.singleton_satisfier v⟩

theorem budget (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign D f))).1 ≤ 1111 := by
  apply (VerifierCallBudget.firstReads_le_length _ _).trans
  rw [← run_projection,shape]
  change (run H (finish (outcome f) (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (bad f)))).1.length ≤ 1111
  rw [(finish_properties H _ _).1]
  exact AspisR33.verifier_issued D _ H _ _

theorem hashBudget (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    (eval H (erase (campaign D f))).2.1.hashCalls ≤ 0 := by
  rw [← run_projection]
  rw [(actual_properties D f H).1]
  exact le_refl 0

theorem samplerTotal (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    Round75.samplerReads H (campaign D f) = 0 := by
  obtain ⟨_,v,_,cuts⟩ := actual_properties D f H
  unfold Round75.samplerReads
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro cut mem
  simp [(cuts cut mem).2]

theorem zero_saves (x : Public) (h : History) (after : List (Bytes × State)) (id : CommitmentId) :
    Round71.k [⟨x,h,Round47.replay x h emptyRun,after⟩] 1 id = 0 := by
  simp [Round71.k,Round71.savingCalls,Round42.savingCalls,Round71.traceAt,
    Round47.trace,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,PVSim.Round23.trace,
    emptyRun,SRun.erase,PVSim.Round23.execute]

theorem ownerBound (D : LiteralByteProtocol.Decoder) (f : Input)
    (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection)
    (atCut : (Round72.cuts H (campaign D f) [] [])[j]? = some cut)
    (_selected : Round110.selector (Round105.prefixOfCut cut) = some s) :
    Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 0 := by
  rw [shape] at atCut
  have calls := (finish_cuts H (outcome f)
    (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (bad f)) [] [_] cut
    (List.mem_of_getElem? atCut)).1
  rw [calls]
  exact le_of_eq (zero_saves _ _ _ _)

theorem mass_le_one (T : Trace SRun (Outcome × Bool)) (E : Round56.Observation → Prop) :
    mass T E ≤ 1 := by
  exact (LazyContext.bounds (Round104.materialize T) emptyTable
    (fun r => if E r.2 then (1:ℚ) else 0) (fun r => by dsimp only; split <;> norm_num)).2

theorem rejected (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    (eval H (erase (campaign D f))).2.2 ≠ true := by
  intro ok
  rw [campaign,VisitTrace.erase_experiment] at ok
  obtain ⟨p,q,parsed,_⟩ := Round51.accepted_paths D _ H ok
  change AspisOneTx.parseSummed [] = some p at parsed
  have header := AspisOneTx.parseSummed_header [] p parsed
  have len := ((AspisOneTx.acceptsSummed_iff []).mp header.1).1
  simp at len

theorem evaluated (D : LiteralByteProtocol.Decoder) (f : Input) (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign D f)) = 0 ∧
    lazyMean (erase (campaign D f)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign D f)))) = 0 ∧
    mass (campaign D f) (reused (campaign D f) coins) = 0 := by
  have notNew (H : Bytes → State) : ¬ NewStatement (eval H (erase (campaign D f))) := by
    rw [← run_projection]
    change ¬ (run H (campaign D f)).2.1.1.forgery.statement ∉
      (run H (campaign D f)).2.1.1.queried
    rw [(actual_properties D f H).1]
    simp [outcome,bad]
  have weak : weakMass (erase (campaign D f)) = 0 := by
    unfold weakMass
    calc
      _ = lazyMean (erase (campaign D f)) emptyTable (fun _ => (0:ℚ)) := by
        apply OracleProgramLawExt.lazyMean_eq_of_eval
        intro H
        simp [WinRR,notNew H,AspisV8R19.OracleResampling.mean_const]
      _ = 0 := FS.lazyMean_const _ _ _
  have fresh : lazyMean (erase (campaign D f)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign D f)))) = 0 := by
    calc
      _ = lazyMean (erase (campaign D f)) emptyTable (fun _ => (0:ℚ)) := by
        apply OracleProgramLawExt.lazyMean_eq_of_eval
        intro H
        simp [HonestIdeal.coinScore,HonestIdeal.indicator,RootSplit.FreshKS,
          HonestIdeal.KSFailure,rejected D f H,AspisV8R19.OracleResampling.mean_const]
      _ = 0 := FS.lazyMean_const _ _ _
  refine ⟨weak,fresh,?_⟩
  rw [← endpoint_reused_mass _ coins]
  calc
    _ = lazyMean (erase (campaign D f)) emptyTable (fun _ => (0:ℚ)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      rw [reused_coinScore _ _ coins,if_neg]
      exact fun h => notNew H h.2.1
    _ = 0 := FS.lazyMean_const _ _ _

/-- One actual honest call, a nonempty tape carrier, the terminal verifier,
and every retained premise of RR_end on the same campaign. All epsilons are 1. -/
theorem joint_satisfier (D : LiteralByteProtocol.Decoder) (f : Input) (iv : State) :
    ChronologicalProviderFixed 1 0 code ∧
    ConditionalTableLawFixed (Round47.simulator runs) 1 code ∧
    Round71.SourceOpeningBudget code ∧
    (∀ H, Round95.HonestRunsClassified code (run H (campaign D f)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (campaign D f))).1 ≤ 1111) ∧
    (∀ H, (eval H (erase (campaign D f))).2.1.hashCalls ≤ 0) ∧
    (∀ H, Round75.samplerReads H (campaign D f) = 0) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection), (Round72.cuts H (campaign D f) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 0) ∧
    MissingTarget (campaign D f) D 1 ∧ CollisionTarget (campaign D f) iv 1111 1 ∧
    DuplicateTarget (campaign D f) 1 ∧ OutsideTarget (campaign D f) D 1 ∧
    ReuseTarget (campaign D f) D 1 :=
  ⟨provider,law,sourceBudget,honest D f,budget D f,hashBudget D f,samplerTotal D f,
    ownerBound D f,mass_le_one _ _,mass_le_one _ _,mass_le_one _ _,mass_le_one _ _,mass_le_one _ _⟩

theorem END_numeric (D : LiteralByteProtocol.Decoder) (f : Input) (iv : State)
    (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign D f)) ≤ (5:ℚ) := by
  have result := RR_end f.statement iv 1 0 1111 0 0 0 (sample f) runs code
    provider law sourceBudget tape tape (adv f) D coins 1 1 1 1 1
    (honest D f) (budget D f) (hashBudget D f) (samplerTotal D f) (ownerBound D f)
    (mass_le_one _ _) (mass_le_one _ _) (mass_le_one _ _) (mass_le_one _ _) (mass_le_one _ _)
  change weakMass (erase (campaign D f)) ≤
    lazyMean (erase (campaign D f)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign D f)))) +
    ((0+0+1111:Nat):ℚ)*((Nat.choose (264*0) 22:ℚ)/Nat.choose 262144 22)+1+1+1+1+1 at result
  rw [(evaluated D f coins).2.1] at result
  have num : Nat.choose 0 22 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [Nat.mul_zero,num,Nat.cast_zero,zero_div,mul_zero,add_zero,zero_add] at result
  norm_num at result
  exact result

#print axioms finish_eq
#print axioms shape
#print axioms finish_properties
#print axioms finish_cuts
#print axioms provider
#print axioms law
#print axioms sourceBudget
#print axioms classified
#print axioms actual_properties
#print axioms honest
#print axioms budget
#print axioms hashBudget
#print axioms samplerTotal
#print axioms zero_saves
#print axioms ownerBound
#print axioms mass_le_one
#print axioms rejected
#print axioms evaluated
#print axioms joint_satisfier
#print axioms END_numeric
end Toy
end AspisRR.Round154
end
