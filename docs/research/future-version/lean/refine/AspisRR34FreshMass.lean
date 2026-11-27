import AspisRR34VerifierTransport
import AspisRR33WorkLedger

/-! Complete-log FreshKS mass transport. The total-read bound below is a
sanity bound, not the desired origin-separated Q_H endpoint. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round34
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisR33 RawRecordedOracleExtractionMassBin

theorem freshKS_mass_le_new (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (produced : Run → List State) :
    lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS produced)) ≤
      lazyMean (AspisR33.exp D (forgeryProver P)) emptyTable failureMass := by
  classical
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  unfold HonestIdeal.coinScore failureMass
  apply mean_mono
  intro c
  change (if RootSplit.FreshKS produced (eval H (AspisRR.experiment D dV_aspisR33 P)) c
    then (1:ℚ) else 0) ≤ _
  apply indicator_mono
  exact freshKS_transport D P produced H c

/-- No 975*capMax term occurs. B is TOTAL prior work, so this theorem does
NOT justify replacing B by Q_H when simulator calls use the shared oracle. -/
theorem freshKS_total_bound (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (produced : Run → List State) (B : Nat)
    (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B) :
    lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS produced)) ≤
      BinCombinedMerkleCollision.kappa (B+1111) +
        ((B:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 := by
  have cap : ∀ H : Bytes → State, (eval H (forgeryProver P)).1.length ≤ B := by
    intro H
    simpa only [forgeryProver, eval_bind, eval, List.append_nil] using budget H
  exact (freshKS_mass_le_new D P produced).trans
    (FailureBound.failure_bound40 D (forgeryProver P) B cap
      (CleanJoin.accepted_checks40 D _ B cap) (CleanJoin.word_alignment40 D _ B cap)
      (Round32.accepted_hit_in_prefix D _ B cap))

/-- Explicit call-cost attachment to the NEW collision budget, preserving
one runtime hash budget and a separate prover-call budget. Source entryCap
and samplerCap remain the named call-cost preconditions. -/
theorem costed_freshKS_total_bound {Seed : Type}
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (c_P c_sample Q_H Q_P : Nat) (entryCap : Round33.EntryQueryCap entry c_P)
    (sampleCap : VisitTrace.SamplerQueryCap sample c_sample)
    (nc pc : Nat → Seed) (adv : Adversary)
    (budget : ∀ H, let r := eval H (game sample entry nc pc adv 0 [] [] 0)
      r.2.hashCalls ≤ Q_H ∧ r.2.proverCalls ≤ Q_P)
    (D : LiteralByteProtocol.Decoder) (produced : Run → List State) :
    let B := Q_H + c_P*Q_P + c_sample*Q_P
    lazyMean (AspisRR.experiment D dV_aspisR33
      (game sample entry nc pc adv 0 [] [] 0)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS produced)) ≤
      BinCombinedMerkleCollision.kappa (B+1111) +
        ((B:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 := by
  apply freshKS_total_bound
  exact Round33.game_budget sample entry c_P c_sample Q_H Q_P entryCap sampleCap nc pc adv budget

#check @freshKS_total_bound
#check @costed_freshKS_total_bound
#print axioms freshKS_mass_le_new
#print axioms freshKS_total_bound
#print axioms costed_freshKS_total_bound
end AspisRR.Round34
end
