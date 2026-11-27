import AspisRR34FreshPrefix
import AspisRR34VerifierTransport
import AspisRR28SemanticPaid

/-! Exact recovered-prefix origin partition. The classifier is chosen at the
completed execution, retaining its oracle-dependent final transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round35
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisRR.VisitTrace
variable {Tape O X M C Y : Type}

/-- Extending the completion suffix preserves every already completed hit.
The table before the start and the decoded classifier arguments stay exact. -/
theorem hit_append (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (t : Table Bytes State) (pre after : List (Bytes × State)) :
    hitsChain3 dec bad t pre → hitsChain3 dec bad t (pre ++ after) := by
  induction pre generalizing t with
  | nil => exact False.elim
  | cons av rest ih =>
    rcases av with ⟨a,v⟩
    rintro (⟨fresh,own,pend,g,p,m,c,decoded,follow,hit⟩ | tail)
    · exact Or.inl ⟨fresh,own,pend,g,p,m,c,decoded,
        FollowAppend.bfollow_append_of_some g _ after own pend _ _ follow,hit⟩
    · exact Or.inr (ih _ tail)

/-- An attached prefix site in Round34 reaches the SAME final classifier on
any instrumented tree whose erasure is the original RR experiment. This is
pointwise: no assertion that FinalWhole factors through output alone. -/
theorem attached_prefix_four_origins (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (T : Trace Tape (Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P)
    (H : Bytes → State)
    (hit : Round34.AttachedPrefixAt D (Round34.forgeryProver P) H) :
    let cls := attached (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (ChargePrefix.charged D (Round34.forgeryProver P))).2.1.1
      (Round34.finalWholeAt D (Round34.forgeryProver P) H
        (⟨(eval H (Round34.forgeryProver P)).2,[],[],0,0⟩,true))
    LoggedHit .adversary AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
    LoggedHit .sampler AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
    LoggedHit .simulator AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
    LoggedHit .verifier AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 := by
  intro cls
  apply (final_four_way AspisRows40.FinalStarts.decFinal cls H T).mp
  rw [← hit_iff]
  have hh := (hit_iff AspisRows40.FinalStarts.decFinal cls 0 emptyTable _).mpr hit
  obtain ⟨tail,eq⟩ := Round34.row_prefix_original D (Round34.forgeryProver P) H
  rw [Round32.rowCampaign_trace] at eq
  have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
  change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
    (eval H (HitMass.original D dV_aspisR33 (Round34.forgeryProver P))).1 at logs
  have trace := congrArg Prod.fst (run_projection H T)
  rw [same] at trace
  rw [trace, logs, eq]
  exact hit_append _ _ _ _ tail hh

/-- No HashLimit and no second adversary budget. Final attachment is a
subevent of the same causal paid classifier, even for log-dependent whole. -/
theorem paid_snapshot_mass {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (AspisRR.Repaired.JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat)
    (D : LiteralByteProtocol.Decoder) (d : Decision)
    (whole : Snapshot Tape (Outcome × Bool) →
      List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    lazyMean (observe T) emptyTable (fun r => indicator
      (FinalOriginHit .adversary (fun _ => whole r.2) r.2)) ≤
        (Q_H : ℚ) * AspisPerStep.RowStarts.capMax := by
  intro T hq
  apply le_trans _ (operational_paid_mass_semantic sample code nc pc adv Q_H D d hq)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  rw [eval_observe]
  exact indicator_mono (final_adversary_sub_paid (fun _ => whole (snapshot H T)) _)

#print axioms hit_append
#print axioms attached_prefix_four_origins
#print axioms paid_snapshot_mass
#check @attached_prefix_four_origins
#check @paid_snapshot_mass
end AspisRR.Round35
end
