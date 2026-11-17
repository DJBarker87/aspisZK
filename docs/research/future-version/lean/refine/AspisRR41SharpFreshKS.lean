import AspisRR41FreshBound

/-! Composition for the instrumented model, retaining every named loss. -/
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
variable {O R : Type}

/-- Analysis-only replay on the SAME oracle; neither output is resampled. -/
def coupled (P : Program Bytes State O) (Q : Program Bytes State R) :=
  bind P fun o => bind (OracleProgramRecording.record Q) fun v => .done (o,v)

theorem coupled_left (P : Program Bytes State O) (Q : Program Bytes State R) (f : O → ℚ) :
    lazyMean (coupled P Q) emptyTable (fun r => f r.2.1) =
      lazyMean P emptyTable (fun r => f r.2) := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simp only [coupled, eval_bind, OracleProgramRecording.eval_record, eval]

theorem coupled_right (P : Program Bytes State O) (Q : Program Bytes State R)
    (f : View Bytes State R → ℚ) :
    lazyMean (coupled P Q) emptyTable (fun r => f r.2.2) = lazyMean Q emptyTable f := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simp only [coupled, eval_bind, OracleProgramRecording.eval_record, eval]

private theorem cover_score (e a b c d f : Prop) (v : ℚ) (hv : 0 ≤ v)
    (cover : e → a ∨ b ∨ c ∨ d ∨ v = 1 ∨ f) :
    indicator e ≤ indicator a + indicator b + indicator c + indicator d + v + indicator f := by
  have base := indicator_mono cover
  have h1 := indicator_or_le a (b ∨ c ∨ d ∨ v = 1 ∨ f)
  have h2 := indicator_or_le b (c ∨ d ∨ v = 1 ∨ f)
  have h3 := indicator_or_le c (d ∨ v = 1 ∨ f)
  have h4 := indicator_or_le d (v = 1 ∨ f)
  have h5 := indicator_or_le (v = 1) f
  have val : indicator (v = 1) ≤ v := by
    by_cases h : v = 1
    · simp [indicator, h]
    · simpa only [indicator, if_neg h] using hv
  linarith only [base,h1,h2,h3,h4,h5,val]

/-- The simulator starts have their OWN kappa-only term, not a row charge. -/
def simulatorTerm (Q : Nat) : ℚ := BinCombinedMerkleCollision.kappa Q

def samplerTerm (c_sample Q_P : Nat) : ℚ :=
  ((c_sample*Q_P : Nat):ℚ) * AspisPerStep.RowStarts.capMax

/-- B bounds all pre-verifier occurrences. It appears ONLY in collision
budgets; there is no B*capMax. Source/provider/path obligations are retained. -/
theorem sharper_freshKS (B Q_H Q_P n c c_sample : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (sampleCap : SamplerQueryCap sample c_sample)
    (runs : Public → History → Law PVSim.Round23.Run)
    (code : Fin n → Public → History → Program Bytes State (JointCall PVSim.Round23.Run))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (PVSim.Round23.simulator runs) n code)
    (source : SourcePathsFixed (PVSim.Round23.simulator runs) PVSim.Round23.drawn PVSim.Round23.path)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let P := erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let T := VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let whole := Round35.exactWhole D (Round34.forgeryProver P) (Tape := PVSim.Round23.Run)
    (∀ H : Bytes → State, (eval H P).1.length ≤ B) →
    (∀ H : Bytes → State, (eval H (erase T)).2.1.hashCalls ≤ Q_H ∧
      (eval H (erase T)).2.1.proverCalls ≤ Q_P) →
    (∀ H : Bytes → State, ∀ v ∈ (run H T).2.2.2,
      DecoderPathsFixed H (run H T).1 v.history v.call
        (PVSim.Round23.path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H T).2.1.1.forgery
          (whole (snapshot H T)) v.history v.after)) →
    lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round40.own T))) ≤
      BinCombinedMerkleCollision.kappa (B+1111) +
        (Q_H:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40 +
          1/(2:ℚ)^126 + simulatorTerm (B+1111) + samplerTerm c_sample Q_P := by
  intro P T whole budget work decoder
  let A := Round34.forgeryProver P
  let N := AspisR33.exp D A
  let J := coupled (observe T) N
  let fresh := fun s : Snapshot PVSim.Round23.Run (Outcome × Bool) =>
    HonestIdeal.coinScore (RootSplit.FreshKS (Round40.own T)) (s.log,s.output)
  let coll := fun v : RawCutProverCompiler.RunView => indicator
    (RecordedBinaryExperimentBin.binaryCollision (B+1111) v)
  let paid := fun s : Snapshot PVSim.Round23.Run (Outcome × Bool) => indicator (PaidHit s)
  let samp := fun s : Snapshot PVSim.Round23.Run (Outcome × Bool) => indicator
    (FinalOriginHit .sampler (fun _ => whole s) s)
  let sim := fun s : Snapshot PVSim.Round23.Run (Outcome × Bool) => indicator
    (FreshSimulatorStart PVSim.Round23.drawn (fun _ => whole s) s)
  let bank := fun v : RawCutProverCompiler.RunView => mean (fun coins => indicator (bankFailed v coins))
  have same : erase T = AspisRR.experiment D dV_aspisR33 P := erase_experiment D _ _
  have capA : ∀ H : Bytes → State, (eval H A).1.length ≤ B := by
    intro H
    simpa only [A, Round34.forgeryProver, eval_bind, eval, List.append_nil] using budget H
  have target : lazyMean (erase T) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round40.own T))) =
      lazyMean J emptyTable (fun r => fresh r.2.1) := by
    rw [coupled_left]
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    rw [eval_observe]
    exact congrArg (HonestIdeal.coinScore (RootSplit.FreshKS (Round40.own T)))
      (run_projection H T).symm
  have union : lazyMean J emptyTable (fun r => fresh r.2.1) ≤
      lazyMean J emptyTable (fun r => coll r.2.2 + paid r.2.1 + samp r.2.1 + sim r.2.1 +
        ledgerScore D P r.2.1 + bank r.2.2) := by
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    simp only [J, coupled, eval_bind, OracleProgramRecording.eval_record, eval, eval_observe]
    change mean (fun coins => indicator
      (RootSplit.FreshKS (Round40.own T) ((snapshot H T).log,(snapshot H T).output) coins)) ≤ _
    have pointwise (coins : HonestIdeal.Coins) := cover_score
      (RootSplit.FreshKS (Round40.own T) (eval H (erase T)) coins)
      _ _ _ _ _ (ledgerScore D P (snapshot H T))
      (by unfold ledgerScore Round34.rrVerifierScore VerifierPrefix.score; exact indicator_nonneg _)
      (fresh_split sample code nc pc adv D B budget H coins)
    have bound := mean_mono pointwise
    simp only [HonestIdeal.mean_add, mean_const] at bound
    rw [← run_projection H T] at bound
    exact bound
  have collisionBound : lazyMean J emptyTable (fun r => coll r.2.2) ≤
      BinCombinedMerkleCollision.kappa (B+1111) := by
    rw [coupled_right]
    exact BinCombinedMerkleCollision.mass SelectedTranscriptParams.params.iv (B+1111) N
      (AspisR33.projected_first_reads D A B capA)
  have paidBound : lazyMean J emptyTable (fun r => paid r.2.1) ≤
      (Q_H:ℚ)*AspisPerStep.RowStarts.capMax := by
    rw [coupled_left]
    exact operational_paid_mass_semantic sample code nc pc adv Q_H D dV_aspisR33 (fun H => (work H).1)
  have sampleBound : lazyMean J emptyTable (fun r => samp r.2.1) ≤ samplerTerm c_sample Q_P := by
    rw [coupled_left]
    exact Round35.sampler_snapshot_mass sample c_sample Q_P sampleCap code nc pc adv D dV_aspisR33 whole
      (fun H => (work H).2)
  have total : ∀ H : Bytes → State, firstReads emptyTable (eval H (erase T)).1 ≤ B+1111 := by
    intro H
    rw [same]
    have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
    change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
      (eval H (HitMass.original D dV_aspisR33 A)).1 at logs
    rw [logs]
    exact (AspisRec40.CallBudget.firstReads_le_length _ _).trans (original_length D A H B capA)
  have simBound : lazyMean J emptyTable (fun r => sim r.2.1) ≤ simulatorTerm (B+1111) := by
    rw [coupled_left]
    exact Round35.simulator_snapshot_mass SelectedTranscriptParams.params.iv (B+1111) n c sample
      (PVSim.Round23.simulator runs) code provider law PVSim.Round23.drawn PVSim.Round23.path source
      nc pc adv D dV_aspisR33 whole total decoder
  have verifierBound : lazyMean J emptyTable (fun r => ledgerScore D P r.2.1) ≤
      AspisRowStarts40.verifierCharge40 := by
    rw [coupled_left]
    exact ledger_mass D P T same
  have bankBound : lazyMean J emptyTable (fun r => bank r.2.2) ≤ 1/(2:ℚ)^126 := by
    rw [coupled_right]
    apply le_trans _ (le_of_eq (lazyMean_const N emptyTable (1/(2:ℚ)^126)))
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    have h := GSConcreteByteDecoderBank.failure_small
      (AspisWide.GSConcreteReceivedWordInputs.fromWords
        (RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H N))
        (fun _ => RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H N)))
    simpa only [one_div_pow] using h.le
  simp only [lazyMean_add] at union
  rw [target]
  linarith only [union,collisionBound,paidBound,sampleBound,simBound,verifierBound,bankBound]

#print axioms coupled_left
#print axioms coupled_right
#print axioms sharper_freshKS
#check @sharper_freshKS
end AspisRR.Round41
end
