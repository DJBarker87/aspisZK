import AspisRRKSW4InitialWords
import AspisRRKSW3Syntax

/-! The initial row satisfies the exact pointwise nodeC decoding interface. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSW4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open CanonicalCutEnrichedTranscript

private theorem valid_zero_initial (m : LiteralTranscript.Message)
    (valid : LiteralTranscript.valid 0 m) :
    ∃ root word, m = .initial root word := by
  cases m with
  | initial root word => exact ⟨root, word, rfl⟩
  | payload b => simp [LiteralTranscript.valid] at valid
  | c2 b w => simp [LiteralTranscript.valid] at valid
  | second b w => simp [LiteralTranscript.valid] at valid

 theorem chain_zero (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (root : State) (word : LiteralTranscript.C1Word) (zero : pf 0 = .initial root word) :
    chainR33 (pr D) stored H pub pf 0 =
      ProgramSamplerMap.map Addr.toBytes
        (DuplexSamplers.initial SelectedTranscriptParams.params
          (PublicInitFrame.addr pub.pubBytes pub.initFits root)
          (PublicInitFrame.row0 SelectedTranscriptParams.params
            (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]))
          0 TranscriptView.liftChallenge) := by
  change LiteralByteSampler.samp 0 (FS.emptyPrefix pub) (pf 0) = _
  rw [zero]
  rfl

 theorem chain_zero_eval (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (root : State) (word : LiteralTranscript.C1Word) (zero : pf 0 = .initial root word) :
    let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
    let a := PublicInitFrame.row0 SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (H init.toBytes)
    let sq := squeezeA SelectedTranscriptParams.params (H a.toBytes)
    let ad := advanceA SelectedTranscriptParams.params (H a.toBytes)
    eval H (chainR33 (pr D) stored H pub pf 0).toProgram =
      ([(init.toBytes, H init.toBytes), (a.toBytes, H a.toBytes),
        (sq.toBytes, H sq.toBytes), (ad.toBytes, H ad.toBytes)],
        TranscriptView.liftChallenge (SelectedTranscriptParams.params.σ 0 (H sq.toBytes), H ad.toBytes)) := by
  rw [chain_zero D stored H pub pf root word zero]
  unfold ProgramSamplerMap.map
  rw [ProgramSamplerMap.toProgram_fromProgram, eval_rename, DuplexSamplers.initial_eval]
  rfl

theorem initial_root (pub : LiteralTranscript.Public) (root : State) :
    RawCutWordsFromView.rootFrom 8
      (PublicInitFrame.addr pub.pubBytes pub.initFits root).toBytes = root := by
  unfold RawCutWordsFromView.rootFrom
  rw [RawByteCollisionTargets.pred_tail]
  simp only [PublicInitFrame.addr, Addr.toBytes_ofBytes,
    PublicInitFrame.frame, TrailingStateFrame.frame]
  rw [RawByteCollisionTargets.trailing_frame]
  rfl

attribute [local irreducible] HitMass.original AspisRR.RoundKS14.decision

 theorem decodes_row_zero : ∀ iv, DecodesRowsDecAt NodeDec iv 0 1 := by
  intro iv D P H Q
  dsimp only
  intro ha budget hbad hcoll n raw _ hn hfirst
  have en : n = 0 := by omega
  subst n
  let C := canon P
  let i := input C H
  let run := eval H (HitMass.original D (decision separatedNode) C)
  let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
  obtain ⟨root, word, hzero⟩ := valid_zero_initial (i.proof 0)
    (AspisRR.RoundKS20.canonical_valid separatedNode D P H ha 0 (by omega))
  let init := PublicInitFrame.addr i.statement.pubBytes i.statement.initFits root
  have first : firstCell (chainR33 (pr D) i.stored H i.statement i.proof 0) = some init.toBytes := by
    rw [chain_zero D i.stored H i.statement i.proof root word hzero]
    rfl
  have raw_eq : raw = init.toBytes := by
    dsimp only [OraclePortStoredExperimentC4.enrich] at hfirst
    rw [FinalDecoding.chain_enriched] at hfirst
    exact Option.some.inj (hfirst.symm.trans first)
  subst raw
  have frame : RawCutWordsFromView.frameFromView D (view run) 0 = init.toBytes := by
    rw [AspisRR.RoundKS71R33.frame_eq40 separatedNode D C H 0 (by omega)]
    change (firstCell (chainR33 (pr D) i.stored H i.statement i.proof 0)).getD [] = init.toBytes
    rw [first]
    rfl
  have root_eq : RawCutWordsFromView.rootFrom 8 init.toBytes = root :=
    initial_root i.statement root
  have hwords := choose_initial_c1 AspisRR.RoundKS23.node D H run iv Q
    (FS.eval_consistent H _) budget hcoll (view run) rfl i.statement init.toBytes root frame root_eq
  have ev := chain_zero_eval D i.stored H i.statement i.proof root word hzero
  have reads :
      let a := PublicInitFrame.row0 SelectedTranscriptParams.params
        (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (H init.toBytes)
      Read run.1 init.toBytes ∧ Read run.1 a.toBytes ∧
        Read run.1 (squeezeA SelectedTranscriptParams.params (H a.toBytes)).toBytes ∧
        Read run.1 (advanceA SelectedTranscriptParams.params (H a.toBytes)).toBytes := by
    have all (a : Bytes) (mem : a ∈ (eval H
        (chainR33 (pr D) i.stored H i.statement i.proof 0).toProgram).1.map Prod.fst) : Read run.1 a :=
      AspisRR.RoundKS105.actual_chain_reads40 separatedNode D C H 0 (by omega) a mem
    dsimp only
    constructor
    · apply all; rw [ev]; simp only [init, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, true_or, or_true, eq_self]
    constructor
    · apply all; rw [ev]; simp only [init, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, true_or, or_true, eq_self]
    constructor
    · apply all; rw [ev]; simp only [init, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, true_or, or_true, eq_self]
    · apply all; rw [ev]; simp only [init, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, true_or, or_true, eq_self]
  obtain ⟨own, pend, g, hd, hf⟩ := initial_node_decodes AspisRR.RoundKS23.node i.statement
    (AspisRR.RoundKSW3.accepted_tag D P H ha) root iv H run.1 Q
    (FS.eval_consistent H _) budget hcoll reads w hwords
  refine ⟨own, pend, g, hd, ?_⟩
  have hp : (enrich w i).proof 0 = .initial root w.c1 := by
    change enrichMessage w (i.proof 0) = _
    rw [hzero]
    rfl
  change bfollow g (traceFrom run.1 init.toBytes) own pend
    (tableBefore emptyTable run.1 init.toBytes) =
      some (FS.emptyPrefix i.statement, (enrich w i).proof 0,
        (eval H (chainR33 (pr D) i.stored H i.statement (enrich w i).proof 0).toProgram).2)
  rw [hp]
  dsimp only [OraclePortStoredExperimentC4.enrich]
  rw [FinalDecoding.chain_enriched, ev]
  exact hf

#print axioms initial_root
#print axioms chain_zero
#print axioms chain_zero_eval
#print axioms decodes_row_zero
end AspisRR.RoundKSW4
end
