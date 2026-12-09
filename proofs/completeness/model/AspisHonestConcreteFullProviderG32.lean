import AspisHonestConcreteFullCoreG32
import AspisHonestConcreteSoundW17
import AspisHonestConcretePrefixW17
import AspisHonestConcreteProviderW17

/-! G32, part 2 (3 December 2026): Provider coherence (`provider_properties_node_fullGen`),
exact prefix count (`wAttemptFullGen_one_prefix`), pure byte-output agreement (`hOut_fullGen`),
and 8-attempt refusal link (`failure_iff_all_eight_refused_fullGen`, `failure_prob_le_pow8_fullGen`)
for `wAttemptFullGen` / `honestEventsFullGen` / `byteOutputFull`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestConcreteFullG32
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortStoredExperimentC4
open AspisAcceptance (EW KQ natVec uvecg)
open PVSim.Round23.Provenance
open AspisRR.Repaired
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestMerkleWireW5 HonestFrontCausalW13
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8 AspisRefine.NonVacuityW12
open AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningFolds
open AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open AspisRefine.HonestOpeningCausalW13
open AspisRefine.NodeMerkleW14
open AspisRefine.PublicWitnessW14
open AspisRefine.HonestOpeningCausalW14
open AspisRefine.HonestOpeningCausalW15
open AspisRefine.CompleteV2
open AspisRefine.HonestProviderW15
open AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestExplicitAcceptW17
open AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteProviderW17
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings
attribute [local instance] Classical.propDecidable

/-! ### 1. Soundness (`EvSound`) and `provider_properties_node_fullGen` -/

private def EvSoundF (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (H : Bytes → State)
    (log : List (Bytes × State)) (evs : List SEvent) (s : PVSim.Round23.Acc) : Prop :=
  TableSound H ((evs.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
  ((evs.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ log

private theorem evSoundF_append (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (H : Bytes → State)
    (l1 l2 : List (Bytes × State)) (e1 e2 : List SEvent) (s : PVSim.Round23.Acc)
    (h1 : EvSoundF node pub H l1 e1 s)
    (h2 : EvSoundF node pub H l2 e2 ((e1.flatMap SEvent.erase).foldl (stepNode node pub) s)) :
    EvSoundF node pub H (l1 ++ l2) (e1 ++ e2) s := by
  refine ⟨?_, ?_⟩
  · simpa only [List.flatMap_append, List.foldl_append] using h2.1
  · simp only [List.flatMap_append, List.foldl_append]
    rw [h2.2, h1.2, List.append_assoc]

private theorem evSoundF_bind_next (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (H : Bytes → State)
    (l1 l2 : List (Bytes × State)) (e1 e2 : List SEvent) (s : PVSim.Round23.Acc)
    (h1 : EvSoundF node pub H l1 e1 s)
    (h2 : TableSound H ((e1.flatMap SEvent.erase).foldl (stepNode node pub) s).table →
      EvSoundF node pub H l2 e2 ((e1.flatMap SEvent.erase).foldl (stepNode node pub) s)) :
    EvSoundF node pub H (l1 ++ l2) (e1 ++ e2) s :=
  evSoundF_append node pub H l1 l2 e1 e2 s h1 (h2 h1.1)

private theorem wAttemptPhase2aSem_sound
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table)
    (r : View Bytes State (State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent))
    (hr : r = eval H (wAttemptPhase2aSem pub k sw checks C gCol dCol reg sorted padQ salts r0 P2)) :
    EvSoundF AspisRR.RoundKS23.node pub H r.1 r.2.2.2.2 s := by
  rw [hr]
  unfold wAttemptPhase2aSem
  simp only [eval_bind, eval, List.append_nil, List.append_assoc]
  have h1 : EvSoundF AspisRR.RoundKS23.node pub H
      (eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
        (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1))).1
      (eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
        (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1))).2.2 s :=
    commitFullTreeProg_sound AspisRR.RoundKS23.node pub H ⟨k, 1⟩ .C2 0xf1
      (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1) s hs
  generalize eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
    (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1)) = t1 at h1 ⊢
  refine evSoundF_bind_next _ _ _ _ _ _ _ s h1 fun hs1 => ?_
  exact semRowsProg_sound _ _ _ _ _ H 2 23 P2 _ hs1

private theorem wAttemptPhase2aCircle_sound
    (pub : AspisRR.Public) (H : Bytes → State)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P25 : LiteralTranscript.Prefix)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table)
    (r : View Bytes State (LiteralTranscript.Prefix × List SEvent))
    (hr : r = eval H (wAttemptPhase2aCircle pub C gCol dCol reg sorted padQ P25)) :
    EvSoundF AspisRR.RoundKS23.node pub H r.1 r.2.2 s := by
  rw [hr]
  unfold wAttemptPhase2aCircle
  simp only [eval_bind, eval, List.append_nil, List.append_assoc]
  refine evSoundF_bind_next _ _ _ _ _ _ _ s (plainSemRowProg_sound _ _ _ _ _ _ _ _ hs) fun hs1 => ?_
  exact reseedSemRowProg_sound _ _ _ _ _ _ _ hs1

private theorem wAttemptPhase2aOpen_sound
    (pub : AspisRR.Public) (H : Bytes → State)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P27 : LiteralTranscript.Prefix)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table)
    (r : View Bytes State (LiteralTranscript.Prefix × List SEvent))
    (hr : r = eval H (wAttemptPhase2aOpen pub C gCol dCol reg sorted padQ P27)) :
    EvSoundF AspisRR.RoundKS23.node pub H r.1 r.2.2 s := by
  rw [hr]
  unfold wAttemptPhase2aOpen
  simp only [eval_bind, eval, List.append_nil, List.append_assoc]
  refine evSoundF_bind_next _ _ _ _ _ _ _ s (plainOpenRowProg_sound _ _ _ _ _ _ _ hs) fun hs1 => ?_
  refine evSoundF_bind_next _ _ _ _ _ _ _ _ (plainOpenRowProg_sound _ _ _ _ _ _ _ hs1) fun hs2 => ?_
  exact plainOpenRowProg_sound _ _ _ _ _ _ _ hs2

private theorem evSoundF_reconstruct_tail (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (l : List (Bytes × State)) (evsAll : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15) (s0 : PVSim.Round23.Acc)
    (opt : Option (Input × RawCutTranscriptRun.ErasedPrefix × Parsed × (Fin 22 → Fin 262144)))
    (h : EvSoundF node pub H l evsAll s0) :
    let prog : Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :=
      match opt with
      | none => Program.done (.rejected evsAll aud)
      | some (inp, _, _, _) => Program.done (.accepted evsAll aud inp)
    let evs := match (eval H prog).2 with | .accepted es _ _ => es | .rejected es _ => es
    EvSoundF node pub H (l ++ (eval H prog).1) evs s0 := by
  cases opt with
  | none => simpa [eval] using h
  | some r => rcases r with ⟨inp, _, _, _⟩; simpa [eval] using h

private theorem wAttemptPhase3FullGen_sound
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (gs : RealGuardSuite) (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 r2 : State) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (P32 : LiteralTranscript.Prefix) (evsSoFar : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15)
    (s0 : PVSim.Round23.Acc) (l0 : List (Bytes × State))
    (hpre : EvSoundF AspisRR.RoundKS23.node pub H l0 evsSoFar s0) :
    let r := eval H (wAttemptPhase3FullGen slicer gs pub coins sw checks C gCol dCol
      reg sorted padQ salts r0 r1 r2 c2w vw P32 evsSoFar aud)
    let evs := match r.2 with | .accepted es _ _ => es | .rejected es _ => es
    EvSoundF AspisRR.RoundKS23.node pub H (l0 ++ r.1) evs s0 := by
  dsimp only
  unfold wAttemptPhase3FullGen
  simp only [eval_bind]
  have h32 : EvSoundF AspisRR.RoundKS23.node pub H _ _ _ :=
    plainOpenRowProg_sound AspisRR.RoundKS23.node pub H
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P32))
      32 (OpeningRecordCodec.encodePayload .rho ()) _ hpre.1
  have hpre32 := evSoundF_append AspisRR.RoundKS23.node pub H _ _ _ _ s0 hpre h32
  generalize eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P32))
    32 (OpeningRecordCodec.encodePayload .rho ())) = res32 at hpre32 ⊢
  cases OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (P32.ext (.payload rhoMsg) res32.2.1))) with
  | none =>
      simpa only [eval, List.append_nil, List.append_assoc] using hpre32
  | some q =>
      dsimp only
      by_cases htg : RefusedTraceGuardGen gs (P32.ext (.payload rhoMsg) res32.2.1) q
      · simp only [htg, ↓reduceIte, eval, List.append_nil, List.append_assoc]; exact hpre32
      · simp only [htg, ↓reduceIte]
        by_cases hg4 : RefusedGuard4Gen gs (P32.ext (.payload rhoMsg) res32.2.1) q
        · simp only [hg4, ↓reduceIte, eval, List.append_nil, List.append_assoc]; exact hpre32
        · simp only [hg4, ↓reduceIte]
          by_cases hnd : RefusedNonDegenerateCheckGen gs (P32.ext (.payload rhoMsg) res32.2.1) q
          · simp only [hnd, ↓reduceIte, eval, List.append_nil, List.append_assoc]; exact hpre32
          · simp only [hnd, ↓reduceIte, eval_bind]
            rw [← List.append_assoc l0 res32.1]
            rw [← List.append_assoc (l0 ++ res32.1)]
            rw [← List.append_assoc ((l0 ++ res32.1) ++ _)]
            refine evSoundF_reconstruct_tail AspisRR.RoundKS23.node pub H _ _ aud s0 _ ?_
            simp only [List.append_assoc]
            rw [← List.append_assoc l0 res32.1, ← List.append_assoc evsSoFar res32.2.2]
            refine evSoundF_bind_next _ _ _ _ _ _ _ s0 hpre32 fun hs32 => ?_
            refine evSoundF_bind_next _ _ _ _ _ _ _ _ (plainOpenRowProg_sound _ _ _ _ _ _ _ hs32) fun hs33 => ?_
            exact finalRowsProg_sound _ _ _ H 34 6 _ _ hs33

private def AttemptEvSoundF (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (l0 : List (Bytes × State))
    (prog : Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input))
    (s : PVSim.Round23.Acc) : Prop :=
  let r := eval H prog
  let evs := match r.2 with | .accepted es _ _ => es | .rejected es _ => es
  EvSoundF node pub H (l0 ++ r.1) evs s

private theorem attemptEvSoundF_bind {α : Type} (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (l0 : List (Bytes × State)) (p : Program Bytes State α)
    (k : α → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input))
    (s : PVSim.Round23.Acc)
    (h : ∀ v : View Bytes State α, v = eval H p →
      AttemptEvSoundF node pub H (l0 ++ v.1) (k v.2) s) :
    AttemptEvSoundF node pub H l0 (bind p k) s := by
  simpa only [AttemptEvSoundF, eval_bind, List.append_assoc] using h (eval H p) rfl

theorem wAttemptFullGen_sound
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat) (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (wAttemptFullGen slicer ms gs pub w coins k)
    let evs := match r.2 with | .accepted es _ _ => es | .rejected es _ => es
    TableSound H ((evs.flatMap SEvent.erase).foldl (stepNode AspisRR.RoundKS23.node pub) s).table ∧
    ((evs.flatMap SEvent.erase).foldl (stepNode AspisRR.RoundKS23.node pub) s).log = s.log ++ r.1 := by
  change EvSoundF AspisRR.RoundKS23.node pub H _ _ s
  rw [← List.nil_append (eval H _).1]
  change AttemptEvSoundF AspisRR.RoundKS23.node pub H []
    (wAttemptFullGen slicer ms gs pub w coins k) s
  unfold wAttemptFullGen
  refine attemptEvSoundF_bind AspisRR.RoundKS23.node pub H [] _ _ s fun preRes hpreEq => ?_
  have hpre : EvSoundF AspisRR.RoundKS23.node pub H ([] ++ preRes.1) [preRes.2.2.2] s := by
    rw [List.nil_append, hpreEq]
    simpa only [EvSoundF, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      prefixProg_sound AspisRR.RoundKS23.node pub H k _ s hs
  by_cases hvalid : pub.tag = 2 ∧ ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x ∧ WalletHonest20 x w
  · rw [dite_eq_left hvalid]
    by_cases hms : RefusedMaskSampler ms coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    · rw [ite_eq_left hms]; simpa only [AttemptEvSoundF, eval, List.append_nil] using hpre
    · rw [ite_eq_right hms]
      by_cases hds : RefusedDSampler ms coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
      · rw [ite_eq_left hds]; simpa only [AttemptEvSoundF, eval, List.append_nil] using hpre
      · rw [ite_eq_right hds]
        refine attemptEvSoundF_bind AspisRR.RoundKS23.node pub H ([] ++ preRes.1) _ _ s fun p1 hp1Eq => ?_
        have hp1 : EvSoundF AspisRR.RoundKS23.node pub H p1.1 p1.2.2.2.2.2 _ :=
          wAttemptPhase1_sound _ _ _ _ _ _ _ _ _ _ _ _ _ hpre.1 p1 hp1Eq
        have h01 := evSoundF_append AspisRR.RoundKS23.node pub H _ _ _ _ s hpre hp1
        by_cases hpole : RefusedPoleTest
            (honestTrace (Classical.choose hvalid.2) w (Classical.choose_spec hvalid.2).2.1)
            p1.2.2.2.1 p1.2.2.2.2.1
        · rw [ite_eq_left hpole]
          simpa only [AttemptEvSoundF, eval, List.append_nil, List.singleton_append] using h01
        · rw [ite_eq_right hpole]
          refine attemptEvSoundF_bind AspisRR.RoundKS23.node pub H _ _ _ s fun p2s hp2sEq => ?_
          have hp2s := wAttemptPhase2aSem_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h01.1 p2s hp2sEq
          have h02s := evSoundF_append AspisRR.RoundKS23.node pub H _ _ _ _ s h01 hp2s
          by_cases hex : RefusedExtraMaskFullRank p2s.2.2.2.1
          · rw [ite_eq_left hex]
            simpa only [AttemptEvSoundF, eval, List.append_nil, List.singleton_append, List.append_assoc] using h02s
          · rw [ite_eq_right hex]
            by_cases he16 : RefusedTraceGuardEarly16Gen gs p2s.2.2.2.1
            · rw [ite_eq_left he16]
              simpa only [AttemptEvSoundF, eval, List.append_nil, List.singleton_append, List.append_assoc] using h02s
            · rw [ite_eq_right he16]
              by_cases hg3 : RefusedRoundGuard3Gen gs p2s.2.2.2.1
              · rw [ite_eq_left hg3]
                simpa only [AttemptEvSoundF, eval, List.append_nil, List.singleton_append, List.append_assoc] using h02s
              · rw [ite_eq_right hg3]
                refine attemptEvSoundF_bind AspisRR.RoundKS23.node pub H _ _ _ s fun p2c hp2cEq => ?_
                have hp2c := wAttemptPhase2aCircle_sound _ _ _ _ _ _ _ _ _ _ h02s.1 p2c hp2cEq
                have h02c := evSoundF_append AspisRR.RoundKS23.node pub H _ _ _ _ s h02s hp2c
                by_cases hec : RefusedEqualCirclePoints p2c.2.1
                · rw [ite_eq_left hec]
                  simpa only [AttemptEvSoundF, eval, List.append_nil, List.singleton_append, List.append_assoc] using h02c
                · rw [ite_eq_right hec]
                  refine attemptEvSoundF_bind AspisRR.RoundKS23.node pub H _ _ _ s fun p2o hp2oEq => ?_
                  have hp2o := wAttemptPhase2aOpen_sound _ _ _ _ _ _ _ _ _ _ h02c.1 p2o hp2oEq
                  have h02o := evSoundF_append AspisRR.RoundKS23.node pub H _ _ _ _ s h02c hp2o
                  refine attemptEvSoundF_bind AspisRR.RoundKS23.node pub H _ _ _ s fun p2b hp2bEq => ?_
                  have hp2b : EvSoundF AspisRR.RoundKS23.node pub H p2b.1 p2b.2.2.2.2.2 _ :=
                    wAttemptPhase2b_sound _ _ _ _ _ _ _ _ _ _ _ _ h02o.1 p2b hp2bEq
                  have h02b := evSoundF_append AspisRR.RoundKS23.node pub H _ _ _ _ s h02o hp2b
                  by_cases href : RefusedRow31Sampler p2b.2.2.2.2.1
                  · rw [ite_eq_left href]
                    simpa only [AttemptEvSoundF, eval, List.append_nil, List.singleton_append, List.append_assoc] using h02b
                  · rw [ite_eq_right href]
                    unfold AttemptEvSoundF
                    apply wAttemptPhase3FullGen_sound
                    simpa only [List.singleton_append, List.append_assoc] using h02b
  · rw [dite_eq_right hvalid]
    simpa only [AttemptEvSoundF, eval, List.append_nil] using hpre

theorem provider_properties_node_fullGen
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15) :
    ProviderPropertiesNode AspisRR.RoundKS23.node
      (honestEventsFullGen slicer ms gs)
      (auditW15 decodeAttempt) := by
  intro pub w coins H
  refine ⟨?_, ?_, ?_⟩
  · simp [honestEventsFullGen, eval_bind, eval]
  · simp only [honestEventsFullGen, eval_bind, eval, List.append_nil, executeNode, SRun.erase]
    have h0 : TableSound H (⟨PVSim.Round23.Provenance.empty.history.table, [], [], [], false⟩ : PVSim.Round23.Acc).table :=
      fun _ _ h => nomatch h
    have hlog := (retryLoopProg_log_match AspisRR.RoundKS23.node pub H
      (wAttemptFullGen slicer ms gs pub w coins)
      (fun k s hs => wAttemptFullGen_sound slicer ms gs pub w coins H k s hs)
      attemptCap 0 ⟨PVSim.Round23.Provenance.empty.history.table, [], [], [], false⟩ h0).2
    simpa using hlog
  · exact provider_audit_length_w15 decodeAttempt _

/-! ### 2. Prefix shape, `wAttemptFullGen_one_prefix`, and `hOut_fullGen` -/

private theorem noPrefix_append {l1 l2 : List SEvent}
    (h1 : ∀ e ∈ l1.flatMap SEvent.erase, isPrefixEvent e = false)
    (h2 : ∀ e ∈ l2.flatMap SEvent.erase, isPrefixEvent e = false) :
    ∀ e ∈ (l1 ++ l2).flatMap SEvent.erase, isPrefixEvent e = false := by
  intro e he
  rw [List.flatMap_append, List.mem_append] at he
  exact he.elim (h1 e) (h2 e)

private theorem findRowBytes_append_none (row : Nat) (xs ys : List PVSim.Round23.Event)
    (hx : findRowBytes row xs = none) :
    findRowBytes row (xs ++ ys) = findRowBytes row ys := by
  induction xs with
  | nil => rfl
  | cons e t ih =>
      cases e with
      | «prefix» _ _ _ | save _ | opening _ => exact ih hx
      | query f _ _ _ _ =>
          cases f with
          | semantic _ r _ _ =>
              simp only [List.cons_append, findRowBytes] at hx ⊢
              by_cases hr : r = row
              · simp [hr] at hx
              · simp [hr] at hx ⊢; exact ih hx
          | opening _ r _ =>
              simp only [List.cons_append, findRowBytes] at hx ⊢
              by_cases hr : r = row
              · simp [hr] at hx
              · simp [hr] at hx ⊢; exact ih hx
          | leaf _ _ _ | node _ _ | openingStart _ _ | start _ | challenge _ | advance _ =>
              exact ih hx

private theorem noRow39_append {l1 l2 : List SEvent}
    (h1 : findRowBytes 39 (l1.flatMap SEvent.erase) = none)
    (h2 : findRowBytes 39 (l2.flatMap SEvent.erase) = none) :
    findRowBytes 39 ((l1 ++ l2).flatMap SEvent.erase) = none := by
  rw [List.flatMap_append, findRowBytes_append_none 39 _ _ h1, h2]

private theorem commitFullTreeProg_no_prefix_39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    let evs := (eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2
    (∀ e ∈ evs.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (evs.flatMap SEvent.erase) = none := by
  have htree : ∀ d p,
      let evs := (eval H (commitTreeProg node pub iid tree tag payloadFn saltFn d p)).2.2
      (∀ e ∈ evs.flatMap SEvent.erase, isPrefixEvent e = false) ∧
      findRowBytes 39 (evs.flatMap SEvent.erase) = none := by
    intro d
    induction d with
    | zero =>
        intro p
        exact ⟨by simp [commitTreeProg, eval_bind, eval, SEvent.erase, isPrefixEvent], rfl⟩
    | succ d ih =>
        intro p
        dsimp only
        simp only [commitTreeProg, eval_bind, eval]
        have hL := ih (2 * p)
        have hR := ih (2 * p + 1)
        dsimp only at hL hR
        refine ⟨noPrefix_append (noPrefix_append hL.1 hR.1) ?_,
          noRow39_append (noRow39_append hL.2 hR.2) rfl⟩
        simp [SEvent.erase, isPrefixEvent]
  dsimp only
  unfold commitFullTreeProg
  rw [eval_bind]
  have h18 := htree 18 0
  dsimp only at h18
  generalize eval H (commitTreeProg node pub iid tree tag payloadFn saltFn 18 0) = r18 at h18 ⊢
  simp only [eval]
  refine ⟨noPrefix_append h18.1 ?_, noRow39_append h18.2 rfl⟩
  simp [SEvent.erase, isPrefixEvent]

private theorem row0Prog_no_prefix_39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (r0 : State) :
    let evs := (eval H (row0Prog node pub r0)).2.2
    (∀ e ∈ evs.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (evs.flatMap SEvent.erase) = none :=
  ⟨by simp [row0Prog, askFrameNode, eval_bind, eval, SEvent.erase, isPrefixEvent], rfl⟩

private theorem plainSemRowProg_no_prefix_39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (row : Nat) (hrow : row ≠ 39) (tag : Fin 256) (payload : Bytes) :
    let evs := (eval H (plainSemRowProg node pub st row tag payload)).2.2
    (∀ e ∈ evs.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (evs.flatMap SEvent.erase) = none :=
  ⟨by simp [plainSemRowProg, askFrameNode, eval_bind, eval, SEvent.erase, isPrefixEvent],
   by simp [plainSemRowProg, askFrameNode, eval_bind, eval, SEvent.erase, findRowBytes, hrow]⟩

private theorem reseedSemRowProg_no_prefix_39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (tag : Fin 256) (payload : Bytes) :
    let evs := (eval H (reseedSemRowProg node pub st tag payload)).2.2
    (∀ e ∈ evs.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (evs.flatMap SEvent.erase) = none :=
  ⟨by simp [reseedSemRowProg, askFrameNode, eval_bind, eval, SEvent.erase, isPrefixEvent], rfl⟩

private theorem plainOpenRowProg_no_prefix_39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (row : Nat) (hrow : row ≠ 39) (payload : Bytes) :
    let evs := (eval H (plainOpenRowProg node pub st row payload)).2.2
    (∀ e ∈ evs.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (evs.flatMap SEvent.erase) = none :=
  ⟨by simp [plainOpenRowProg, askFrameNode, eval_bind, eval, SEvent.erase, isPrefixEvent],
   by simp [plainOpenRowProg, askFrameNode, eval_bind, eval, SEvent.erase, findRowBytes, hrow]⟩

private theorem semRowsProg_no_row39 (pub : AspisRR.Public) (r0 : State)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (H : Bytes → State) :
    ∀ count start P, start + count ≤ 25 →
      findRowBytes 39 ((eval H (semRowsProg pub r0 c1w c2w semRule start count P)).2.2.flatMap SEvent.erase) = none
  | 0, _, _, _ => by simp [semRowsProg, eval, findRowBytes]
  | count + 1, start, P, hle => by
      simp only [semRowsProg, dite_eq_left (show start < 25 by omega), eval_bind, eval]
      exact noRow39_append
        (plainSemRowProg_no_prefix_39 AspisRR.RoundKS23.node pub H _ start (by omega) _ _).2
        (semRowsProg_no_row39 pub r0 c1w c2w semRule H count (start + 1) _ (by omega))

private theorem queryChainProg_no_prefix_39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) :
    ∀ n s bs xs,
      let evs := (eval H (queryChainProg node pub n s bs xs)).2.2.2
      (∀ e ∈ evs.flatMap SEvent.erase, isPrefixEvent e = false) ∧
      findRowBytes 39 (evs.flatMap SEvent.erase) = none
  | 0, _, _, _ => by simp [queryChainProg, eval, findRowBytes]
  | n + 1, s, bs, xs => by
      dsimp only
      simp only [queryChainProg, eval_bind, eval]
      have hrest := queryChainProg_no_prefix_39 node pub H n
        (eval H (askFrameNode node pub (.advance s) false false (0, []))).2.1
        (bs ++ [(eval H (askFrameNode node pub (.challenge s) false false (0, []))).2.1])
        (xs ++ [(eval H (askFrameNode node pub (.advance s) false false (0, []))).2.1])
      dsimp only at hrest
      have h1p : ∀ e ∈ ([(eval H (askFrameNode node pub (.challenge s) false false (0, []))).2.2].flatMap SEvent.erase),
          isPrefixEvent e = false := by
        simp [askFrameNode, eval_bind, eval, SEvent.erase, isPrefixEvent]
      have h2p : ∀ e ∈ ([(eval H (askFrameNode node pub (.advance s) false false (0, []))).2.2].flatMap SEvent.erase),
          isPrefixEvent e = false := by
        simp [askFrameNode, eval_bind, eval, SEvent.erase, isPrefixEvent]
      have h1 : findRowBytes 39 ([(eval H (askFrameNode node pub (.challenge s) false false (0, []))).2.2].flatMap SEvent.erase) = none := by
        simp [askFrameNode, eval_bind, eval, SEvent.erase, findRowBytes]
      have h2 : findRowBytes 39 ([(eval H (askFrameNode node pub (.advance s) false false (0, []))).2.2].flatMap SEvent.erase) = none := by
        simp [askFrameNode, eval_bind, eval, SEvent.erase, findRowBytes]
      exact ⟨by simpa only [List.singleton_append] using noPrefix_append h1p (noPrefix_append h2p hrest.1),
        by simpa only [List.singleton_append] using noRow39_append h1 (noRow39_append h2 hrest.2)⟩

private theorem phase1_no_prefix_39
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (p1 : State × LiteralTranscript.Prefix × QM31Exact × QM31Exact × List SEvent)
    (hp1 : p1 = (eval H (wAttemptPhase1 pub k sw checks C gCol dCol reg sorted padQ salts)).2) :
    (∀ e ∈ p1.2.2.2.2.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (p1.2.2.2.2.flatMap SEvent.erase) = none := by
  rw [hp1]
  unfold wAttemptPhase1
  simp only [eval_bind, eval]
  have ht := commitFullTreeProg_no_prefix_39 AspisRR.RoundKS23.node pub H ⟨k, 0⟩ .C1 0x71
    (fun i => encodeC1 (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol)) i)) (salts 0)
  generalize eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 0⟩ .C1 0x71
    (fun i => encodeC1 (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol)) i)) (salts 0)) = t0 at ht ⊢
  exact ⟨noPrefix_append (noPrefix_append ht.1 (row0Prog_no_prefix_39 _ _ _ _).1)
      (plainSemRowProg_no_prefix_39 _ _ _ _ 1 (by decide) _ _).1,
    noRow39_append (noRow39_append ht.2 (row0Prog_no_prefix_39 _ _ _ _).2)
      (plainSemRowProg_no_prefix_39 _ _ _ _ 1 (by decide) _ _).2⟩

private theorem phase2aSem_no_prefix_39
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix)
    (p2s : State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent)
    (hp2s : p2s = (eval H (wAttemptPhase2aSem pub k sw checks C gCol dCol reg sorted padQ salts r0 P2)).2) :
    (∀ e ∈ p2s.2.2.2.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (p2s.2.2.2.flatMap SEvent.erase) = none := by
  rw [hp2s]
  unfold wAttemptPhase2aSem
  simp only [eval_bind, eval]
  have ht := commitFullTreeProg_no_prefix_39 AspisRR.RoundKS23.node pub H ⟨k, 1⟩ .C2 0xf1
    (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1)
  generalize eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
    (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1)) = t1 at ht ⊢
  exact ⟨noPrefix_append ht.1 (semRowsProg_no_prefix pub r0 _ _ _ H 2 23 P2),
    noRow39_append ht.2 (semRowsProg_no_row39 pub r0 _ _ _ H 23 2 P2 (by omega))⟩

private theorem phase2aCircle_no_prefix_39
    (pub : AspisRR.Public) (H : Bytes → State)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P25 : LiteralTranscript.Prefix)
    (p2c : LiteralTranscript.Prefix × List SEvent)
    (hp2c : p2c = (eval H (wAttemptPhase2aCircle pub C gCol dCol reg sorted padQ P25)).2) :
    (∀ e ∈ p2c.2.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (p2c.2.flatMap SEvent.erase) = none := by
  rw [hp2c]
  unfold wAttemptPhase2aCircle
  simp only [eval_bind, eval]
  exact ⟨noPrefix_append (plainSemRowProg_no_prefix_39 _ _ _ _ 25 (by decide) _ _).1
      (reseedSemRowProg_no_prefix_39 _ _ _ _ _ _).1,
    noRow39_append (plainSemRowProg_no_prefix_39 _ _ _ _ 25 (by decide) _ _).2
      (reseedSemRowProg_no_prefix_39 _ _ _ _ _ _).2⟩

private theorem phase2aOpen_no_prefix_39
    (pub : AspisRR.Public) (H : Bytes → State)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P27 : LiteralTranscript.Prefix)
    (p2o : LiteralTranscript.Prefix × List SEvent)
    (hp2o : p2o = (eval H (wAttemptPhase2aOpen pub C gCol dCol reg sorted padQ P27)).2) :
    (∀ e ∈ p2o.2.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (p2o.2.flatMap SEvent.erase) = none := by
  rw [hp2o]
  unfold wAttemptPhase2aOpen
  simp only [eval_bind, eval]
  exact ⟨noPrefix_append (noPrefix_append (plainOpenRowProg_no_prefix_39 _ _ _ _ 27 (by decide) _).1
        (plainOpenRowProg_no_prefix_39 _ _ _ _ 28 (by decide) _).1)
      (plainOpenRowProg_no_prefix_39 _ _ _ _ 29 (by decide) _).1,
    noRow39_append (noRow39_append (plainOpenRowProg_no_prefix_39 _ _ _ _ 27 (by decide) _).2
        (plainOpenRowProg_no_prefix_39 _ _ _ _ 28 (by decide) _).2)
      (plainOpenRowProg_no_prefix_39 _ _ _ _ 29 (by decide) _).2⟩

private theorem phase2b_no_prefix_39
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (P30 : LiteralTranscript.Prefix)
    (p2b : State × LiteralTranscript.VWord × LiteralTranscript.Prefix × LiteralTranscript.Challenge × List SEvent)
    (hp2b : p2b = (eval H (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30)).2) :
    (∀ e ∈ p2b.2.2.2.2.flatMap SEvent.erase, isPrefixEvent e = false) ∧
    findRowBytes 39 (p2b.2.2.2.2.flatMap SEvent.erase) = none := by
  rw [hp2b]
  unfold wAttemptPhase2b
  simp only [eval_bind, eval]
  have ht := commitFullTreeProg_no_prefix_39 AspisRR.RoundKS23.node pub H ⟨k, 2⟩ .folded 0x72
    (fun i => encodeFolded (HonestFoldedPadded.foldedPadded (vRuleOfR C gCol dCol reg sorted padQ P30) i)) (salts 2)
  generalize eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 2⟩ .folded 0x72
    (fun i => encodeFolded (HonestFoldedPadded.foldedPadded (vRuleOfR C gCol dCol reg sorted padQ P30) i)) (salts 2)) = t2 at ht ⊢
  have h30 := plainOpenRowProg_no_prefix_39 AspisRR.RoundKS23.node pub H
    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P30))
    30 (by decide) (OpeningRecordCodec.encodePayload .second ((openRuleOfRoot2 C gCol dCol reg sorted padQ t2.2.1 P30).row30))
  have h31 : ∀ st pl,
      let evs := (eval H (queryRow31Prog AspisRR.RoundKS23.node pub st pl)).2.2
      (∀ e ∈ evs.flatMap SEvent.erase, isPrefixEvent e = false) ∧
      findRowBytes 39 (evs.flatMap SEvent.erase) = none := by
    intro st pl
    dsimp only
    unfold queryRow31Prog
    simp only [eval_bind, eval]
    have hc := queryChainProg_no_prefix_39 AspisRR.RoundKS23.node pub H 8
      (eval H (askFrameNode AspisRR.RoundKS23.node pub (.opening st 31 pl) false false (0, []))).2.1 [] []
    dsimp only at hc
    have hs0 : (∀ e ∈ ([(eval H (askFrameNode AspisRR.RoundKS23.node pub (.opening st 31 pl) false false (0, []))).2.2].flatMap SEvent.erase),
        isPrefixEvent e = false) ∧
        findRowBytes 39 ([(eval H (askFrameNode AspisRR.RoundKS23.node pub (.opening st 31 pl) false false (0, []))).2.2].flatMap SEvent.erase) = none := by
      simp [askFrameNode, eval_bind, eval, SEvent.erase, isPrefixEvent, findRowBytes]
    simpa only [List.singleton_append] using
      ⟨noPrefix_append hs0.1 hc.1, noRow39_append hs0.2 hc.2⟩
  exact ⟨noPrefix_append (noPrefix_append ht.1 h30.1) (h31 _ _).1,
    noRow39_append (noRow39_append ht.2 h30.2) (h31 _ _).2⟩

private theorem reconstructInputW17_none_of_no_row39_f (slicer : CoinSlicer) (pub : AspisRR.Public)
    (coins : Bytes) (evs : List PVSim.Round23.Event) (h39 : findRowBytes 39 evs = none) :
    reconstructInputW17 slicer pub coins evs = none := by
  unfold reconstructInputW17
  cases h1 : findAttemptIndex evs with
  | none => simp only [h1, Option.bind_none]; rfl
  | some k =>
      cases h2 : findStartRoot evs with
      | none => simp only [h1, h2, Option.bind_some, Option.bind_none]; rfl
      | some r0 => simp only [h1, h2, h39, Option.bind_some, Option.bind_none]; rfl

/-- Joint invariant on each single attempt: prefix shape (one `.prefix` at head, none in tail)
AND `byteOutputFull` single-attempt agreement. -/
private def AttemptShapeAndOut (slicer : CoinSlicer) (pub : AspisRR.Public) (coins : Bytes)
    (out : AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) : Prop :=
  (let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
   ∃ p rest, evs.flatMap SEvent.erase = p :: rest ∧
     isPrefixEvent p = true ∧ ∀ e ∈ rest, isPrefixEvent e = false) ∧
  (match out with
   | .accepted evs _ inp => (reconstructInputW17 slicer pub coins (evs.flatMap SEvent.erase)).map Prod.fst = some inp
   | .rejected evs _ => (reconstructInputW17 slicer pub coins (evs.flatMap SEvent.erase)).map Prod.fst = none)

private theorem rejected_shape_and_out (slicer : CoinSlicer) (pub : AspisRR.Public) (coins : Bytes)
    (evPre : SEvent) (tail : List SEvent) (aud : CompleteV2.Attempt CompilationW15)
    (hpre : ∃ p, evPre.erase = [p] ∧ isPrefixEvent p = true)
    (hnp : ∀ e ∈ tail.flatMap SEvent.erase, isPrefixEvent e = false)
    (h39p : findRowBytes 39 ([evPre].flatMap SEvent.erase) = none)
    (h39t : findRowBytes 39 (tail.flatMap SEvent.erase) = none) :
    AttemptShapeAndOut slicer pub coins (.rejected (evPre :: tail) aud) := by
  rcases hpre with ⟨p, hpEq, hp⟩
  refine ⟨⟨p, tail.flatMap SEvent.erase, by simp [hpEq], hp, hnp⟩, ?_⟩
  have h39 : findRowBytes 39 ((evPre :: tail).flatMap SEvent.erase) = none := by
    rw [List.flatMap_cons, findRowBytes_append_none 39 _ _ (by simpa using h39p), h39t]
  dsimp only
  rw [reconstructInputW17_none_of_no_row39_f slicer pub coins _ h39]
  rfl

private theorem phase3FullGen_shape_and_out
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (gs : RealGuardSuite) (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 r2 : State) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (P32 : LiteralTranscript.Prefix) (evPre : SEvent) (tailSoFar : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15)
    (hpre : ∃ p, evPre.erase = [p] ∧ isPrefixEvent p = true)
    (hnp : ∀ e ∈ tailSoFar.flatMap SEvent.erase, isPrefixEvent e = false)
    (h39p : findRowBytes 39 ([evPre].flatMap SEvent.erase) = none)
    (h39t : findRowBytes 39 (tailSoFar.flatMap SEvent.erase) = none) :
    ProgSatisfies H (AttemptShapeAndOut slicer pub coins)
      (wAttemptPhase3FullGen slicer gs pub coins sw checks C gCol dCol
        reg sorted padQ salts r0 r1 r2 c2w vw P32 (evPre :: tailSoFar) aud) := by
  unfold wAttemptPhase3FullGen
  refine progSatisfies_bind H _ _ _ fun res32 hres32 => ?_
  have h32 : (∀ e ∈ res32.2.flatMap SEvent.erase, isPrefixEvent e = false) ∧
      findRowBytes 39 (res32.2.flatMap SEvent.erase) = none := by
    rw [hres32]; exact plainOpenRowProg_no_prefix_39 AspisRR.RoundKS23.node pub H _ 32 (by decide) _
  have hnp32 := noPrefix_append hnp h32.1
  have h39_32 := noRow39_append h39t h32.2
  dsimp only
  cases hq : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (P32.ext (.payload rhoMsg) res32.1))) with
  | none =>
      simp only [ProgSatisfies, eval, List.cons_append]
      exact rejected_shape_and_out slicer pub coins evPre (tailSoFar ++ res32.2) aud hpre hnp32 h39p h39_32
  | some q =>
      by_cases htg : RefusedTraceGuardGen gs (P32.ext (.payload rhoMsg) res32.1) q
      · simp only [htg, ↓reduceIte, ProgSatisfies, eval, List.cons_append]
        exact rejected_shape_and_out slicer pub coins evPre (tailSoFar ++ res32.2) aud hpre hnp32 h39p h39_32
      · simp only [htg, ↓reduceIte]
        by_cases hg4 : RefusedGuard4Gen gs (P32.ext (.payload rhoMsg) res32.1) q
        · simp only [hg4, ↓reduceIte, ProgSatisfies, eval, List.cons_append]
          exact rejected_shape_and_out slicer pub coins evPre (tailSoFar ++ res32.2) aud hpre hnp32 h39p h39_32
        · simp only [hg4, ↓reduceIte]
          by_cases hnd : RefusedNonDegenerateCheckGen gs (P32.ext (.payload rhoMsg) res32.1) q
          · simp only [hnd, ↓reduceIte, ProgSatisfies, eval, List.cons_append]
            exact rejected_shape_and_out slicer pub coins evPre (tailSoFar ++ res32.2) aud hpre hnp32 h39p h39_32
          · simp only [hnd, ↓reduceIte]
            refine progSatisfies_bind H _ _ _ fun res33 hres33 => ?_
            have hnp33 : ∀ e ∈ res33.2.flatMap SEvent.erase, isPrefixEvent e = false := by
              rw [hres33]; exact (plainOpenRowProg_no_prefix_39 AspisRR.RoundKS23.node pub H _ 33 (by decide) _).1
            refine progSatisfies_bind H _ _ _ fun finRes hfinRes => ?_
            have hnpFin : ∀ e ∈ finRes.2.flatMap SEvent.erase, isPrefixEvent e = false := by
              rw [hfinRes]; exact finalRowsProg_no_prefix pub _ _ H 34 6 _
            have hnpAll := noPrefix_append (noPrefix_append hnp32 hnp33) hnpFin
            rcases hpre with ⟨p, hpEq, hp⟩
            unfold ProgSatisfies
            cases hrec : reconstructInputW17 slicer pub coins
                (((evPre :: tailSoFar ++ res32.2) ++ res33.2 ++ finRes.2).flatMap SEvent.erase) with
            | none =>
                simp only [eval, AttemptShapeAndOut, hrec, Option.map_none, and_true]
                exact ⟨p, ((tailSoFar ++ res32.2) ++ res33.2 ++ finRes.2).flatMap SEvent.erase,
                  by simp [List.cons_append, hpEq], hp, hnpAll⟩
            | some r =>
                rcases r with ⟨inp, _, _, _⟩
                simp only [eval, AttemptShapeAndOut, hrec, Option.map_some, and_true]
                exact ⟨p, ((tailSoFar ++ res32.2) ++ res33.2 ++ finRes.2).flatMap SEvent.erase,
                  by simp [List.cons_append, hpEq], hp, hnpAll⟩

private theorem wAttemptFullGen_shape_and_out
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat) :
    ProgSatisfies H (AttemptShapeAndOut slicer pub coins)
      (wAttemptFullGen slicer ms gs pub w coins k) := by
  unfold wAttemptFullGen
  refine progSatisfies_bind H _ _ _ fun preRes hpreEq => ?_
  have hpre : ∃ p, preRes.2.2.erase = [p] ∧ isPrefixEvent p = true := by
    rw [hpreEq]; exact ⟨_, rfl, rfl⟩
  have h39p : findRowBytes 39 ([preRes.2.2].flatMap SEvent.erase) = none := by
    rw [hpreEq]; rfl
  have hnpNil : ∀ e ∈ ([] : List SEvent).flatMap SEvent.erase, isPrefixEvent e = false := by simp
  have h39Nil : findRowBytes 39 (([] : List SEvent).flatMap SEvent.erase) = none := rfl
  by_cases hvalid : pub.tag = 2 ∧ ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x ∧ WalletHonest20 x w
  · rw [dite_eq_left hvalid]
    by_cases hms : RefusedMaskSampler ms coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    · rw [ite_eq_left hms]
      simpa only [ProgSatisfies, eval] using rejected_shape_and_out slicer pub coins preRes.2.2 [] _ hpre hnpNil h39p h39Nil
    · rw [ite_eq_right hms]
      by_cases hds : RefusedDSampler ms coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
      · rw [ite_eq_left hds]
        simpa only [ProgSatisfies, eval] using rejected_shape_and_out slicer pub coins preRes.2.2 [] _ hpre hnpNil h39p h39Nil
      · rw [ite_eq_right hds]
        refine progSatisfies_bind H _ _ _ fun p1 hp1Eq => ?_
        have h1 := phase1_no_prefix_39 _ _ _ _ _ _ _ _ _ _ _ _ p1 hp1Eq
        by_cases hpole : RefusedPoleTest
            (honestTrace (Classical.choose hvalid.2) w (Classical.choose_spec hvalid.2).2.1)
            p1.2.2.1 p1.2.2.2.1
        · rw [ite_eq_left hpole]
          simpa only [ProgSatisfies, eval] using rejected_shape_and_out slicer pub coins preRes.2.2 p1.2.2.2.2 _ hpre h1.1 h39p h1.2
        · rw [ite_eq_right hpole]
          refine progSatisfies_bind H _ _ _ fun p2s hp2sEq => ?_
          have h2s := phase2aSem_no_prefix_39 _ _ _ _ _ _ _ _ _ _ _ _ _ _ p2s hp2sEq
          have hnp24 := noPrefix_append h1.1 h2s.1
          have h39_24 := noRow39_append h1.2 h2s.2
          by_cases hex : RefusedExtraMaskFullRank p2s.2.2.1
          · rw [ite_eq_left hex]
            simpa only [ProgSatisfies, eval, List.cons_append] using
              rejected_shape_and_out slicer pub coins preRes.2.2 (p1.2.2.2.2 ++ p2s.2.2.2) _ hpre hnp24 h39p h39_24
          · rw [ite_eq_right hex]
            by_cases he16 : RefusedTraceGuardEarly16Gen gs p2s.2.2.1
            · rw [ite_eq_left he16]
              simpa only [ProgSatisfies, eval, List.cons_append] using
                rejected_shape_and_out slicer pub coins preRes.2.2 (p1.2.2.2.2 ++ p2s.2.2.2) _ hpre hnp24 h39p h39_24
            · rw [ite_eq_right he16]
              by_cases hg3 : RefusedRoundGuard3Gen gs p2s.2.2.1
              · rw [ite_eq_left hg3]
                simpa only [ProgSatisfies, eval, List.cons_append] using
                  rejected_shape_and_out slicer pub coins preRes.2.2 (p1.2.2.2.2 ++ p2s.2.2.2) _ hpre hnp24 h39p h39_24
              · rw [ite_eq_right hg3]
                refine progSatisfies_bind H _ _ _ fun p2c hp2cEq => ?_
                have h2c := phase2aCircle_no_prefix_39 _ _ _ _ _ _ _ _ _ p2c hp2cEq
                have hnp26 := noPrefix_append hnp24 h2c.1
                have h39_26 := noRow39_append h39_24 h2c.2
                by_cases hec : RefusedEqualCirclePoints p2c.1
                · rw [ite_eq_left hec]
                  simpa only [ProgSatisfies, eval, List.cons_append] using
                    rejected_shape_and_out slicer pub coins preRes.2.2 ((p1.2.2.2.2 ++ p2s.2.2.2) ++ p2c.2) _ hpre hnp26 h39p h39_26
                · rw [ite_eq_right hec]
                  refine progSatisfies_bind H _ _ _ fun p2o hp2oEq => ?_
                  have h2o := phase2aOpen_no_prefix_39 _ _ _ _ _ _ _ _ _ p2o hp2oEq
                  have hnp2a := noPrefix_append hnp26 h2o.1
                  have h39_2a := noRow39_append h39_26 h2o.2
                  refine progSatisfies_bind H _ _ _ fun p2b hp2bEq => ?_
                  have h2b := phase2b_no_prefix_39 _ _ _ _ _ _ _ _ _ _ _ p2b hp2bEq
                  have hnp2b := noPrefix_append hnp2a h2b.1
                  have h39_2b := noRow39_append h39_2a h2b.2
                  by_cases href : RefusedRow31Sampler p2b.2.2.2.1
                  · rw [ite_eq_left href]
                    simpa only [ProgSatisfies, eval, List.cons_append] using
                      rejected_shape_and_out slicer pub coins preRes.2.2 (((p1.2.2.2.2 ++ p2s.2.2.2) ++ p2c.2 ++ p2o.2) ++ p2b.2.2.2.2) _ hpre hnp2b h39p h39_2b
                  · rw [ite_eq_right href]
                    simpa only [List.cons_append] using
                      phase3FullGen_shape_and_out slicer gs pub H coins _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        preRes.2.2 (((p1.2.2.2.2 ++ p2s.2.2.2) ++ p2c.2 ++ p2o.2) ++ p2b.2.2.2.2) _ hpre hnp2b h39p h39_2b
  · rw [dite_eq_right hvalid]
    simpa only [ProgSatisfies, eval] using rejected_shape_and_out slicer pub coins preRes.2.2 [] _ hpre hnpNil h39p h39Nil

theorem wAttemptFullGen_prefix_shape
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat) :
    let out := (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2
    let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
    ∃ p rest, evs.flatMap SEvent.erase = p :: rest ∧
      isPrefixEvent p = true ∧ ∀ e ∈ rest, isPrefixEvent e = false :=
  (wAttemptFullGen_shape_and_out slicer ms gs pub w coins H k).1

theorem wAttemptFullGen_one_prefix
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat) :
    let out := (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2
    let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
    (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length = 1 := by
  have hshape := wAttemptFullGen_prefix_shape slicer ms gs pub w coins H k
  dsimp only at hshape ⊢
  rcases hshape with ⟨p, rest, heq, hp, hrest⟩
  rw [heq]
  have hrestZero : ∀ xs : List PVSim.Round23.Event, (∀ e ∈ xs, isPrefixEvent e = false) →
      (PVSim.Round23.attempts xs).length = 0 := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        have hx := hxs x List.mem_cons_self
        have htail := ih (fun e he => hxs e (List.mem_cons_of_mem _ he))
        cases x with
        | «prefix» _ _ _ => simp [isPrefixEvent] at hx
        | save _ | query _ _ _ _ _ | opening _ => simpa [PVSim.Round23.attempts] using htail
  cases p with
  | «prefix» _ _ _ =>
      have h0 := hrestZero rest hrest
      simp only [PVSim.Round23.attempts, List.filterMap_cons, List.length_cons] at h0 ⊢
      omega
  | save _ | query _ _ _ _ _ | opening _ => simp [isPrefixEvent] at hp

private theorem retryLoopProg_fromLastDelim_ne_f
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input))
    (hshape : ∀ k,
      let out := (eval H (runAttempt k)).2
      let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
      ∃ p rest, evs.flatMap SEvent.erase = p :: rest ∧
        isPrefixEvent p = true ∧ ∀ e ∈ rest, isPrefixEvent e = false) :
    ∀ fuel k,
      ∃ p rest, fromLastDelim isPrefixEvent ((eval H (retryLoopProg runAttempt (fuel + 1) k)).2.1.flatMap SEvent.erase) = p :: rest ∧
        isPrefixEvent p = true
  | 0, k => by
      have hs1 := hshape k
      dsimp only at hs1
      rw [retryLoopProg, eval_bind]; dsimp only
      cases hk1 : (eval H (runAttempt k)).2 <;> rw [hk1] at hs1
      · rcases hs1 with ⟨p1, r1, heq1, hp1, hr1⟩
        exact ⟨p1, r1, by simp only [eval, heq1, fromLastDelim_single isPrefixEvent p1 r1 hp1 hr1], hp1⟩
      · rcases hs1 with ⟨p1, r1, heq1, hp1, hr1⟩
        exact ⟨p1, r1, by simp only [retryLoopProg, eval_bind, eval, List.append_nil, heq1, fromLastDelim_single isPrefixEvent p1 r1 hp1 hr1], hp1⟩
  | fuel + 1, k => by
      have hs1 := hshape k
      dsimp only at hs1
      rw [retryLoopProg, eval_bind]; dsimp only
      cases hk1 : (eval H (runAttempt k)).2 <;> rw [hk1] at hs1
      · rcases hs1 with ⟨p1, r1, heq1, hp1, hr1⟩
        exact ⟨p1, r1, by simp only [eval, heq1, fromLastDelim_single isPrefixEvent p1 r1 hp1 hr1], hp1⟩
      · simp only [eval_bind, eval, List.flatMap_append]
        have htail := retryLoopProg_fromLastDelim_ne_f H runAttempt hshape fuel (k + 1)
        rcases htail with ⟨p2, r2, heq2, hp2⟩
        have hne : (fromLastDelim isPrefixEvent ((eval H (retryLoopProg runAttempt (fuel + 1) (k + 1))).2.1.flatMap SEvent.erase)).isEmpty = false := by
          rw [heq2]; rfl
        rw [fromLastDelim_append_delim isPrefixEvent _ _ hne]
        exact ⟨p2, r2, heq2, hp2⟩

private theorem retryLoopProg_fromLastDelim_f
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input))
    (hshape : ∀ k,
      let out := (eval H (runAttempt k)).2
      let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
      ∃ p rest, evs.flatMap SEvent.erase = p :: rest ∧
        isPrefixEvent p = true ∧ ∀ e ∈ rest, isPrefixEvent e = false)
    (f : List PVSim.Round23.Event → AspisRR.Reply)
    (hsingle : ∀ k,
      ProgSatisfies H
        (fun out => match out with
          | .accepted evs _ inp => f (evs.flatMap SEvent.erase) = some inp
          | .rejected evs _ => f (evs.flatMap SEvent.erase) = none)
        (runAttempt k)) :
    ∀ fuel k, 0 < fuel →
      let res := (eval H (retryLoopProg runAttempt fuel k)).2
      f (fromLastDelim isPrefixEvent (res.1.flatMap SEvent.erase)) = res.2.2
  | 0, _, hpos => by omega
  | fuel + 1, k, _ => by
      dsimp only
      simp only [retryLoopProg, eval_bind]
      have hs := hshape k
      have hf := hsingle k
      unfold ProgSatisfies at hf
      dsimp only at hs hf
      cases hk : (eval H (runAttempt k)).2 with
      | accepted evs a inp =>
          rw [hk] at hs hf
          rcases hs with ⟨p, rest, heq, hp, hrest⟩
          simp only [eval, heq, fromLastDelim_single isPrefixEvent p rest hp hrest]
          simpa [heq] using hf
      | rejected evs a =>
          rw [hk] at hs hf
          rcases hs with ⟨p, rest, heq, hp, hrest⟩
          cases fuel with
          | zero =>
              simp only [retryLoopProg, eval_bind, eval, List.append_nil, heq,
                fromLastDelim_single isPrefixEvent p rest hp hrest]
              simpa [heq] using hf
          | succ fuel' =>
              have ih := retryLoopProg_fromLastDelim_f H runAttempt hshape f hsingle (fuel' + 1) (k + 1) (by omega)
              dsimp only at ih
              have hne' := retryLoopProg_fromLastDelim_ne_f H runAttempt hshape fuel' (k + 1)
              have hne : (fromLastDelim isPrefixEvent ((eval H (retryLoopProg runAttempt (fuel' + 1) (k + 1))).2.1.flatMap SEvent.erase)).isEmpty = false := by
                rcases hne' with ⟨p2, r2, heq2, _⟩; rw [heq2]; rfl
              simp only [eval_bind, eval, List.flatMap_append]
              rw [fromLastDelim_append_delim isPrefixEvent _ _ hne]
              exact ih

theorem hOut_fullGen
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (w : AspisRR.Witness)
    (coins : Bytes) (H : Bytes → State) :
    output (byteOutputFull slicer) pub
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2 =
    (eval H (honestEventsFullGen slicer ms gs pub w coins)).2.result := by
  simp only [output, byteOutputFull, honestEventsFullGen, eval_bind, eval]
  refine retryLoopProg_fromLastDelim_f H _ ?_
    (fun es => (reconstructInputW17 slicer pub coins es).map Prod.fst)
    ?_ attemptCap 0 (by decide)
  · exact wAttemptFullGen_prefix_shape slicer ms gs pub w coins H
  · intro k
    exact (wAttemptFullGen_shape_and_out slicer ms gs pub w coins H k).2

/-! ### 3. `failure_iff_all_eight_refused_fullGen` -/

private theorem retryLoopProg_result_none_iff_f
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)) :
    ∀ fuel k,
      (eval H (retryLoopProg runAttempt fuel k)).2.2.2 = none ↔
      ∀ j < fuel, match (eval H (runAttempt (k + j))).2 with
        | .accepted _ _ _ => False
        | .rejected _ _ => True
  | 0, _ => by simp [retryLoopProg, eval]
  | fuel + 1, k => by
      simp only [retryLoopProg, eval_bind]
      cases hk : (eval H (runAttempt k)).2 with
      | accepted evs a inp =>
          simp only [eval, reduceCtorEq, false_iff]
          intro hall
          have h0 := hall 0 (by omega)
          simp [hk] at h0
      | rejected evs a =>
          simp only [eval_bind, eval]
          rw [retryLoopProg_result_none_iff_f H runAttempt fuel (k + 1)]
          constructor
          · intro hall j hj
            cases j with
            | zero => simp [hk]
            | succ j' =>
                have h := hall j' (by omega)
                simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h
          · intro hall j hj
            have h := hall (j + 1) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using h

private theorem retryLoopProg_len_le_f
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)) :
    ∀ fuel k, (eval H (retryLoopProg runAttempt fuel k)).2.2.1.length ≤ fuel
  | 0, _ => by simp [retryLoopProg, eval]
  | fuel + 1, k => by
      simp only [retryLoopProg, eval_bind]
      cases (eval H (runAttempt k)).2 with
      | accepted _ _ _ => simp [eval]
      | rejected _ _ =>
          simp only [eval_bind, eval, List.length_cons]
          have ih := retryLoopProg_len_le_f H runAttempt fuel (k + 1)
          omega

private theorem retryLoopProg_len_pos_f
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)) :
    ∀ fuel k, 0 < fuel → 0 < (eval H (retryLoopProg runAttempt fuel k)).2.2.1.length
  | 0, _, h => by omega
  | fuel + 1, k, _ => by
      simp only [retryLoopProg, eval_bind]
      cases (eval H (runAttempt k)).2 with
      | accepted _ _ _ => simp [eval]
      | rejected _ _ => simp [eval_bind, eval]

theorem failure_iff_all_eight_refused_fullGen
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes) (H : Bytes → State) :
    let run := (eval H (honestEventsFullGen slicer ms gs pub w coins)).2
    Failure refusingW17 (auditW15 decodeAttempt run) run.result ↔
      ∀ k : Fin 8, attemptRefusedFullGen slicer ms gs pub w coins H k.val := by
  dsimp only
  have hlenEq : (auditW15 decodeAttempt
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2).length =
      (eval H (retryLoopProg (wAttemptFullGen slicer ms gs pub w coins) 8 0)).2.2.1.length := by
    rw [provider_audit_length_w15]
    simp only [honestEventsFullGen, eval_bind, eval, SRun.erase, attemptCap]
    refine retryLoopProg_count_eq H
      (fun evs => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length)
      (by simp [PVSim.Round23.attempts])
      (fun a b => by simp [PVSim.Round23.attempts, List.flatMap_append, List.filterMap_append, List.length_append])
      _ (fun k => by
        have h := wAttemptFullGen_one_prefix slicer ms gs pub w coins H k
        cases hres : (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2 <;>
          simpa [hres] using h)
      8 0
  have hlenPos : 0 < (auditW15 decodeAttempt
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2).length := by
    rw [hlenEq]; exact retryLoopProg_len_pos_f H _ 8 0 (by decide)
  have hlenLe : (auditW15 decodeAttempt
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2).length ≤ 8 := by
    rw [hlenEq]; exact retryLoopProg_len_le_f H _ 8 0
  have hnoneIff :
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2.result = none ↔
      ∀ k : Fin 8, attemptRefusedFullGen slicer ms gs pub w coins H k.val := by
    simp only [honestEventsFullGen, eval_bind, eval, attemptCap, attemptRefusedFullGen]
    rw [retryLoopProg_result_none_iff_f H _ 8 0]
    exact ⟨fun h k => by
        have hk := h k.val k.isLt
        cases hres : (eval H (wAttemptFullGen slicer ms gs pub w coins k.val)).2 <;>
          simpa [hres] using hk,
      fun h j hj => by
        have hk := h ⟨j, hj⟩
        cases hres : (eval H (wAttemptFullGen slicer ms gs pub w coins j)).2 <;>
          simpa [hres] using hk⟩
  have hne : auditW15 decodeAttempt
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2 ≠ [] := by
    intro hnil; rw [hnil] at hlenPos; simp at hlenPos
  have hnotGt : ¬ (8 < (auditW15 decodeAttempt
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2).length) := by
    omega
  simp only [Failure, refusingW17, Finset.notMem_empty, and_false, exists_false, hne, hnotGt, false_or]
  constructor
  · rintro ⟨_, hnone⟩
    exact hnoneIff.mp hnone
  · intro hall
    have hnone := hnoneIff.mpr hall
    have hnone' : (eval H (retryLoopProg (wAttemptFullGen slicer ms gs pub w coins) 8 0)).2.2.2 = none := by
      simpa only [honestEventsFullGen, eval_bind, eval, attemptCap] using hnone
    have hlen8 : (eval H (retryLoopProg (wAttemptFullGen slicer ms gs pub w coins) 8 0)).2.2.1.length = 8 :=
      retryLoopProg_none_implies_aud_length_eq H _ 8 0 hnone'
    exact ⟨hlenEq.trans hlen8, hnone⟩

end AspisRefine.HonestConcreteFullG32
end
