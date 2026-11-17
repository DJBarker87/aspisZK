import AspisRR41SameSite

/-! Sharper FreshKS bound for the fixed instrumented model observer.
The named simulator collision charge and sampler work are explicit. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round41
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace AspisRR.KSSelectedScan
open AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
attribute [local instance] Classical.propDecidable

/-- Public row-ledger observable; no private tape enters replay. -/
def ledgerScore (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Outcome)
    (s : Snapshot PVSim.Round23.Run (Outcome × Bool)) : ℚ :=
  Round34.rrVerifierScore D P (s.log,s.output)

/-- Replay of the ledger on the original complete log agrees exactly. -/
theorem ledger_at (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Outcome)
    (T : Trace PVSim.Round23.Run (Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State) :
    ledgerScore D P (snapshot H T) =
      VerifierPrefix.score (eval H (Round32.rowCampaign D (Round34.forgeryProver P))).2 := by
  unfold ledgerScore Round34.rrVerifierScore
  have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
  change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
    (eval H (HitMass.original D dV_aspisR33 (Round34.forgeryProver P))).1 at logs
  have trace := congrArg Prod.fst (run_projection H T)
  rw [same] at trace
  have replay := OracleProgramReplay.eval_oracleOf H
    (Round32.rowCampaign D (Round34.forgeryProver P)) (snapshot H T).log
    (by change ∀ av ∈ (run H T).1, av.2 = H av.1
        rw [trace]; exact FS.eval_consistent H _)
    (by
      intro a ha
      obtain ⟨tail,ht⟩ := Round34.row_prefix_original D (Round34.forgeryProver P) H
      change a ∈ ((run H T).1.map Prod.fst)
      rw [trace,logs,ht,List.map_append]
      exact List.mem_append_left _ ha)
  rw [replay]

theorem ledger_mass (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Outcome)
    (T : Trace PVSim.Round23.Run (Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P) :
    lazyMean (observe T) emptyTable (fun r => ledgerScore D P r.2) ≤
      AspisRowStarts40.verifierCharge40 := by
  have eq : lazyMean (observe T) emptyTable (fun r => ledgerScore D P r.2) =
      lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable (Round34.rrVerifierScore D P) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    rw [eval_observe]
    have projection := run_projection H T
    rw [same] at projection
    exact congrArg (Round34.rrVerifierScore D P) projection
  rw [eq]
  exact Round34.rr_verifier_one_charge D P

abbrev bankFailed (v : RawCutProverCompiler.RunView) (coins : HonestIdeal.Coins) : Prop :=
  GSConcreteByteDecoderBank.failed
    (AspisWide.GSConcreteReceivedWordInputs.fromWords
      (RawCutWordsFromRunExecutableBin.initialWordsFromRun v)
      (fun _ => RawCutWordsFromRunExecutableBin.finalWordFromRun v)) coins

/-- FreshKS is partitioned at the recovered PREFIX site. The verifier arm
is the ledger observable, never the larger full-log verifier-hit event. -/
theorem fresh_split
    {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall PVSim.Round23.Run))
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (B : Nat) :
    let P := erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let T := VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let whole := Round35.exactWhole D (Round34.forgeryProver P) (Tape := PVSim.Round23.Run)
    (∀ H : Bytes → State, (eval H P).1.length ≤ B) →
    ∀ (H : Bytes → State) (coins : HonestIdeal.Coins),
      RootSplit.FreshKS (Round40.own T) (eval H (erase T)) coins →
      RecordedBinaryExperimentBin.binaryCollision (B+1111)
        (eval H (AspisR33.exp D (Round34.forgeryProver P))) ∨
      PaidHit (snapshot H T) ∨
      FinalOriginHit .sampler (fun _ => whole (snapshot H T)) (snapshot H T) ∨
      FreshSimulatorStart PVSim.Round23.drawn (fun _ => whole (snapshot H T)) (snapshot H T) ∨
      ledgerScore D P (snapshot H T) = 1 ∨
      bankFailed (eval H (AspisR33.exp D (Round34.forgeryProver P))) coins := by
  intro P T whole budget H coins fresh
  have same : erase T = AspisRR.experiment D dV_aspisR33 P := erase_experiment D _ _
  by_cases coll : RecordedBinaryExperimentBin.binaryCollision (B+1111)
      (eval H (AspisR33.exp D (Round34.forgeryProver P)))
  · exact Or.inl coll
  right
  have fresh' := fresh
  rw [same] at fresh'
  obtain (⟨unused,hit⟩ | bank) := Round34.freshKS_prefix_or_bank D P B budget
    (Round40.own T) H coins fresh' coll
  · obtain ⟨s,member,bad,_,after,_,_,_,origins⟩ := Round36.attached_prefix_indexed D P T same H hit
    rcases origins with advHit | sampleHit | simHit | verHit
    · exact Or.inl (final_adversary_sub_paid (fun _ => whole (snapshot H T)) _ advHit.2)
    · exact Or.inr (Or.inl sampleHit.2)
    · right; right; left
      refine ⟨?_,simHit.2⟩
      apply (Round37.fresh_roots_iff T PVSim.Round23.drawn H).mp
      exact fresh.2
    · right; right; right; left
      rw [ledger_at D P T same H]
      exact (same_site_ledger sample code nc pc adv D H s member verHit.1 bad).2
  · exact Or.inr (Or.inr (Or.inr (Or.inr bank)))

#print axioms ledger_at
#print axioms ledger_mass
#print axioms fresh_split
#check @fresh_split
end AspisRR.Round41
end
