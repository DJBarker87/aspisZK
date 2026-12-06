import AspisRR35OriginJoin
import AspisRR31SamplerQueryLaw

/-! Origin bounds for a final observer of the WHOLE snapshot, including its
log. This removes the output-only restriction of the earlier FinalWhole API.
The verifier arm remains an exact residual on the full scan. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round35
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisRR.VisitTrace
open AspisR1 OraclePortStoredExperimentC4
variable {Tape : Type}
attribute [local instance] Classical.propDecidable

abbrev SnapshotWhole (Tape : Type) := Snapshot Tape (Outcome × Bool) →
  List (LiteralTranscript.Message × LiteralTranscript.Challenge)

/-- Same finalObserver, before-table and call suffix as round 23; the final
transcript is now allowed to depend on the completed public oracle log. -/
theorem simulator_snapshot_mass (iv : State) (Q n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape)
    (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : SnapshotWhole Tape) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H : Bytes → State, ∀ v ∈ (run H T).2.2.2,
      DecoderPathsFixed H (run H T).1 v.history v.call
        (path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H T).2.1.1.forgery
          (whole (snapshot H T)) v.history v.after)) →
    lazyMean (observe T) emptyTable (fun r => indicator
      (FreshSimulatorStart drawn (fun _ => whole r.2) r.2)) ≤
        BinCombinedMerkleCollision.kappa Q := by
  intro T budget decoder
  have trace_eq (H : Bytes → State) : (eval H (observe T)).1 = (run H T).1 := by
    rw [eval_observe]; rfl
  have counted (H : Bytes → State) : firstReads emptyTable (eval H (observe T)).1 ≤ Q := by
    rw [trace_eq, congrArg Prod.fst (run_projection H T)]
    exact budget H
  apply le_trans _ (BinCombinedMerkleCollision.mass iv Q (observe T) counted)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  apply indicator_mono
  intro hit
  rw [eval_observe] at hit
  have localized := fresh_simulator_start_implies_visit H n c sample code provider drawn nc pc adv D d
    (fun _ => whole (snapshot H T)) hit
  obtain ⟨v,member,fresh,site,selected,within,bad⟩ := localized
  obtain ⟨weight,support,positive⟩ := operational_visit_support H n sample S code law nc pc adv D d v member
  have complete := (operational_visit_complete H n c sample code provider nc pc adv D d v member).2
  have dec := decoder H v member
  rw [← trace_eq H] at complete dec
  exact ParsedAttachment.final_simulator_hit_collision iv Q S drawn path source
    v.publicInput v.history (v.call,weight) support positive H (eval H (observe T))
    (FS.eval_consistent H (observe T)) (counted H) complete v.after
    (run H T).2.1.1.forgery (whole (snapshot H T)) dec fresh site selected within bad

/-- The sampler alternative remains quantitative under a log-adaptive
observer: only its causal superclass is used in the probability estimate. -/
theorem sampler_snapshot_mass {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public) (c Q_P : Nat)
    (cap : SamplerQueryCap sample c)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : SnapshotWhole Tape) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, (eval H (erase T)).2.1.proverCalls ≤ Q_P) →
    lazyMean (observe T) emptyTable (fun r => indicator
      (FinalOriginHit .sampler (fun _ => whole r.2) r.2)) ≤
        ((c*Q_P : Nat) : ℚ) * AspisPerStep.RowStarts.capMax := by
  intro T calls
  have transport : lazyMean (observe T) emptyTable (fun r => indicator
      (LoggedHit .sampler AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) r.2.origins emptyTable r.2.log)) =
      lazyMean (AspisRR.MarkedMass.erase (mark (choose .sampler) T)) emptyTable
        (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS)
          (mark (choose .sampler) T) emptyTable r.1)) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    rw [eval_observe]
    apply indicator_iff
    simp only [snapshot]
    rw [loggedHit_eq]
    simp only [OriginHit, List.append_nil, erase_mark]
  apply le_trans _ (show lazyMean (AspisRR.MarkedMass.erase (mark (choose .sampler) T)) emptyTable
      (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS)
        (mark (choose .sampler) T) emptyTable r.1)) ≤ _ from ?_)
  · rw [← transport]
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    rw [eval_observe]
    apply indicator_mono
    exact loggedHit_mono _ _ _ _ (fun _ _ _ _ h => h.1) _ _ _
  · apply AspisRR.MarkedMass.paid_hit_mass_of_work _ _ _ AspisPerStep.RowStarts.capMax_nonneg
    · intro a tab own pend g decoded
      exact (AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS a tab own pend g decoded).trans
        (AspisRowStarts40.charge40_le_capMax a tab)
    · intro H
      have b := sampler_work_game sample c cap code nc pc adv H 0 [] [] 0 ⟨emptyTable,[],[]⟩
      have count := calls H
      have ce : complete emptyTable H = H := by funext a; rfl
      rw [ce]
      change originWork .sampler H T ≤ c*Q_P
      simp only [T, VisitTrace.experiment, originWork_seq, originWork_lift, reduceCtorEq,
        ite_false, originWork_done, Nat.add_zero]
      simp only [T, VisitTrace.experiment, erase_seq, eval_bind, erase_lift, erase, eval] at count
      simpa only [Nat.mul_zero, Nat.add_zero] using b.trans (Nat.mul_le_mul_left c count)

/-- In particular, oracle-free sampling contributes zero, for the SAME
log-adaptive observer. No assumption that sampler answers are simulator data. -/
theorem sampler_snapshot_free {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public) (free : SamplerOracleFree sample)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : SnapshotWhole Tape) (H : Bytes → State) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ¬ FinalOriginHit .sampler (fun _ => whole (snapshot H T)) (snapshot H T) := by
  intro T
  exact sampler_free_final_absent sample free code nc pc adv D d
    (fun _ => whole (snapshot H T)) H

/-- One runtime hq; simulator-origin starts cost one kappa(Q), and sampler
starts use their separate query cap. The full-log verifier residual is kept
exact: replacing it by the row-prefix score needs a start-location join. -/
theorem snapshot_origin_bound (iv : State) (Q Q_H n c c_sample Q_P : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (sampleCap : SamplerQueryCap sample c_sample)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : SnapshotWhole Tape) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H : Bytes → State, (eval H (erase T)).2.1.proverCalls ≤ Q_P) →
    (∀ H : Bytes → State, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H : Bytes → State, ∀ v ∈ (run H T).2.2.2,
      DecoderPathsFixed H (run H T).1 v.history v.call
        (path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H T).2.1.1.forgery
          (whole (snapshot H T)) v.history v.after)) →
    lazyMean (observe T) emptyTable (fun r => indicator
      (FreshFinalHit drawn (fun _ => whole r.2) r.2)) ≤
      (Q_H:ℚ)*AspisPerStep.RowStarts.capMax +
        (((c_sample*Q_P : Nat):ℚ)*AspisPerStep.RowStarts.capMax +
          (BinCombinedMerkleCollision.kappa Q +
            lazyMean (observe T) emptyTable (fun r => indicator
              (FinalOriginHit .verifier (fun _ => whole r.2) r.2)))) := by
  intro T hq calls budget decoder
  have split : lazyMean (observe T) emptyTable (fun r => indicator
      (FreshFinalHit drawn (fun _ => whole r.2) r.2)) ≤
      lazyMean (observe T) emptyTable (fun r => indicator (PaidHit r.2)) +
        (lazyMean (observe T) emptyTable (fun r => indicator
          (FinalOriginHit .sampler (fun _ => whole r.2) r.2)) +
          (lazyMean (observe T) emptyTable (fun r => indicator
            (FreshSimulatorStart drawn (fun _ => whole r.2) r.2)) +
            lazyMean (observe T) emptyTable (fun r => indicator
              (FinalOriginHit .verifier (fun _ => whole r.2) r.2)))) := by
    rw [← lazyMean_add, ← lazyMean_add, ← lazyMean_add]
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    rw [eval_observe]
    exact final_residual_score drawn (fun _ => whole (snapshot H T)) H T
  exact split.trans (add_le_add
    (operational_paid_mass_semantic sample code nc pc adv Q_H D d hq)
    (add_le_add (sampler_snapshot_mass sample c_sample Q_P sampleCap code nc pc adv D d whole calls)
      (add_le_add (simulator_snapshot_mass iv Q n c sample S code provider law drawn path source
        nc pc adv D d whole budget decoder) (le_refl _))))

#print axioms snapshot_origin_bound
#check @snapshot_origin_bound
#print axioms simulator_snapshot_mass
#print axioms sampler_snapshot_mass
#print axioms sampler_snapshot_free
#check @simulator_snapshot_mass
#check @sampler_snapshot_mass
#check @sampler_snapshot_free
end AspisRR.Round35
end
