import AspisRR154Bound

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

variable {Tape : Type} [Fintype Tape] [Nonempty Tape]

/-- One external tape draw; the oracle remains the same chronological lazy oracle. -/
def averageMass (T : Tape → Trace SRun (Outcome × Bool))
    (E : Tape → Round56.Observation → Prop) : ℚ :=
  AspisV8R19.OracleResampling.mean (fun t => mass (T t) (E t))

def AverageMissingTarget (T : Tape → Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps_missing : ℚ) : Prop :=
  averageMass T (fun _ => Round64.MissingLabelSHA2 D) ≤ eps_missing

def AverageCollisionTarget (T : Tape → Trace SRun (Outcome × Bool))
    (iv : State) (Q : Nat) (eps_collision : ℚ) : Prop :=
  averageMass T (fun _ => Round56.Collision iv Q) ≤ eps_collision

def AverageDuplicateTarget (T : Tape → Trace SRun (Outcome × Bool)) (eps_duplicate : ℚ) : Prop :=
  averageMass T (fun _ => Round67.DuplicateHonestLeaf) ≤ eps_duplicate

def AverageOutsideTarget (T : Tape → Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps_outside : ℚ) : Prop :=
  averageMass T (fun _ => Round80.Outside2 D) ≤ eps_outside

def AverageReuseTarget (T : Tape → Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps_reuse : ℚ) : Prop :=
  averageMass T (fun _ => Round56.Reuse D) ≤ eps_reuse

theorem reused_average_composition (T : Tape → Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat) (coins : HonestIdeal.Coins) :
    averageMass T (fun t => reused (T t) coins) ≤
      averageMass T (fun t => Round117.acceptedResidual D iv Q (T t) coins) +
      averageMass T (fun _ => Round64.MissingLabelSHA2 D) +
      averageMass T (fun _ => Round56.Collision iv Q) +
      averageMass T (fun _ => Round67.DuplicateHonestLeaf) +
      averageMass T (fun _ => Round80.Outside2 D) +
      averageMass T (fun _ => Round56.Reuse D) := by
  have union := AspisV8R19.OracleResampling.mean_mono (fun t => reused_mass_composition (T t) D iv Q coins)
  simpa only [averageMass,HonestIdeal.mean_add] using union

theorem RR_end_average (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Tape → Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_collision eps_duplicate eps_outside eps_reuse : ℚ) :
    let T := fun t => VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code (nc t) (pc t) adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ t H, Round95.HonestRunsClassified code (run H (T t)).2.2.2) →
    (∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) →
    (∀ t H, (eval H (erase (T t))).2.1.hashCalls ≤ Q_H) →
    (∀ t H, Round75.samplerReads H (T t) = Q_S) →
    (∀ t (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (T t) [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    AverageMissingTarget T D eps_missing → AverageCollisionTarget T iv Q eps_collision →
    AverageDuplicateTarget T eps_duplicate → AverageOutsideTarget T D eps_outside →
    AverageReuseTarget T D eps_reuse →
    AspisV8R19.OracleResampling.mean (fun t => weakMass (erase (T t))) ≤
      AspisV8R19.OracleResampling.mean (fun t => lazyMean (erase (T t)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T t))))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse := by
  intro T honest budget hashBudget samplerTotal ownerBound hm hc hd ho hr
  have residual : averageMass T (fun t => Round117.acceptedResidual D iv Q (T t) coins) ≤
      ((Q_H + Q_S + 1111 : Nat) : ℚ) *
        ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) := by
    unfold averageMass
    apply le_trans (AspisV8R19.OracleResampling.mean_mono (fun t =>
      Round119.accepted_residual_bound x0 iv n c Q K Q_H Q_S sample runs code
        provider law sourceBudget (nc t) (pc t) adv D coins
        (honest t) (budget t) (hashBudget t) (samplerTotal t) (ownerBound t)))
    exact le_of_eq (AspisV8R19.OracleResampling.mean_const _)
  have union := reused_average_composition T D iv Q coins
  have endpoint := AspisV8R19.OracleResampling.mean_mono (fun t =>
    KSDomain.rr_failure_root_mass (Round47.own (T t)) (erase (T t)))
  simp only [endpoint_reused_mass _ coins,HonestIdeal.mean_add] at endpoint
  change AspisV8R19.OracleResampling.mean (fun t => weakMass (erase (T t))) ≤
    _ + averageMass T (fun t => reused (T t) coins) at endpoint
  unfold AverageMissingTarget at hm
  unfold AverageCollisionTarget at hc
  unfold AverageDuplicateTarget at hd
  unfold AverageOutsideTarget at ho
  unfold AverageReuseTarget at hr
  linarith

#print axioms reused_average_composition
#print axioms RR_end_average
end AspisRR.Round154
end
