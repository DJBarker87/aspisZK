import AspisHonestConcreteAttemptW17

/-! W17, part 4a (2 December 2026): Provider coherence (`ProviderPropertiesNode AspisRR.RoundKS23.node`)
for `honestEventsW17` via `EvSound` step-composition lemmas. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestConcreteProviderW17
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
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings
attribute [local instance] Classical.propDecidable

/-! ### Step-composition shape lemmas (prevents `2^18` unfolding in `isDefEq`) -/

private def EvSound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (H : Bytes → State)
    (log : List (Bytes × State)) (evs : List SEvent) (s : PVSim.Round23.Acc) : Prop :=
  TableSound H ((evs.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
  ((evs.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ log

private theorem evSound_append (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (H : Bytes → State)
    (l1 l2 : List (Bytes × State)) (e1 e2 : List SEvent) (s : PVSim.Round23.Acc)
    (h1 : EvSound node pub H l1 e1 s)
    (h2 : EvSound node pub H l2 e2 ((e1.flatMap SEvent.erase).foldl (stepNode node pub) s)) :
    EvSound node pub H (l1 ++ l2) (e1 ++ e2) s := by
  refine ⟨?_, ?_⟩
  · simpa only [List.flatMap_append, List.foldl_append] using h2.1
  · simp only [List.flatMap_append, List.foldl_append]
    rw [h2.2, h1.2, List.append_assoc]

private theorem evSound_bind_next (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (H : Bytes → State)
    (l1 l2 : List (Bytes × State)) (e1 e2 : List SEvent) (s : PVSim.Round23.Acc)
    (h1 : EvSound node pub H l1 e1 s)
    (h2 : TableSound H ((e1.flatMap SEvent.erase).foldl (stepNode node pub) s).table →
      EvSound node pub H l2 e2 ((e1.flatMap SEvent.erase).foldl (stepNode node pub) s)) :
    EvSound node pub H (l1 ++ l2) (e1 ++ e2) s :=
  evSound_append node pub H l1 l2 e1 e2 s h1 (h2 h1.1)

theorem commitFullTreeProg_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)
    EvSound node pub H r.1 r.2.2 s := by
  dsimp only [EvSound]
  simpa only [commitFullTreeProg, eval_bind, eval, List.append_nil, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, SEvent.erase] using
    commitTreeProg_sound node pub H iid tree tag payloadFn saltFn 18 0 s hs

theorem wAttemptPhase1_sound
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table)
    (r : View Bytes State (State × LiteralTranscript.Prefix × QM31Exact × QM31Exact × List SEvent))
    (hr : r = eval H (wAttemptPhase1 pub k sw checks C gCol dCol reg sorted padQ salts)) :
    EvSound AspisRR.RoundKS23.node pub H r.1 r.2.2.2.2.2 s := by
  rw [hr]
  unfold wAttemptPhase1
  simp only [eval_bind, eval, List.append_nil, List.append_assoc]
  have h1 := commitFullTreeProg_sound AspisRR.RoundKS23.node pub H ⟨k, 0⟩ .C1 0x71
    (fun i => encodeC1 (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol)) i)) (salts 0) s hs
  generalize eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 0⟩ .C1 0x71
    (fun i => encodeC1 (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol)) i)) (salts 0)) = t0 at h1 ⊢
  refine evSound_bind_next _ _ _ _ _ _ _ s h1 fun hs1 => ?_
  refine evSound_bind_next _ _ _ _ _ _ _ _ (row0Prog_sound AspisRR.RoundKS23.node pub H t0.2.1 _ hs1) fun hs2 => ?_
  exact plainSemRowProg_sound _ _ _ _ _ _ _ _ hs2

theorem wAttemptPhase2a_sound
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table)
    (r : View Bytes State (State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent))
    (hr : r = eval H (wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 P2)) :
    EvSound AspisRR.RoundKS23.node pub H r.1 r.2.2.2.2 s := by
  rw [hr]
  unfold wAttemptPhase2a
  simp only [eval_bind, eval, List.append_nil, List.append_assoc]
  have h1 := commitFullTreeProg_sound AspisRR.RoundKS23.node pub H ⟨k, 1⟩ .C2 0xf1
    (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1) s hs
  generalize eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
    (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1)) = t1 at h1 ⊢
  refine evSound_bind_next _ _ _ _ _ _ _ s h1 fun hs1 => ?_
  refine evSound_bind_next _ _ _ _ _ _ _ _ (semRowsProg_sound _ _ _ _ _ H 2 23 P2 _ hs1) fun hs2 => ?_
  refine evSound_bind_next _ _ _ _ _ _ _ _ (plainSemRowProg_sound _ _ _ _ _ _ _ _ hs2) fun hs3 => ?_
  refine evSound_bind_next _ _ _ _ _ _ _ _ (reseedSemRowProg_sound _ _ _ _ _ _ _ hs3) fun hs4 => ?_
  refine evSound_bind_next _ _ _ _ _ _ _ _ (plainOpenRowProg_sound _ _ _ _ _ _ _ hs4) fun hs5 => ?_
  refine evSound_bind_next _ _ _ _ _ _ _ _ (plainOpenRowProg_sound _ _ _ _ _ _ _ hs5) fun hs6 => ?_
  exact plainOpenRowProg_sound _ _ _ _ _ _ _ hs6

theorem wAttemptPhase2b_sound
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (P30 : LiteralTranscript.Prefix)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table)
    (r : View Bytes State (State × LiteralTranscript.VWord × LiteralTranscript.Prefix × LiteralTranscript.Challenge × List SEvent))
    (hr : r = eval H (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30)) :
    EvSound AspisRR.RoundKS23.node pub H r.1 r.2.2.2.2.2 s := by
  rw [hr]
  unfold wAttemptPhase2b
  simp only [eval_bind, eval, List.append_nil, List.append_assoc]
  have h1 := commitFullTreeProg_sound AspisRR.RoundKS23.node pub H ⟨k, 2⟩ .folded 0x72
    (fun i => encodeFolded (HonestFoldedPadded.foldedPadded (vRuleOfR C gCol dCol reg sorted padQ P30) i)) (salts 2) s hs
  generalize eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 2⟩ .folded 0x72
    (fun i => encodeFolded (HonestFoldedPadded.foldedPadded (vRuleOfR C gCol dCol reg sorted padQ P30) i)) (salts 2)) = t2 at h1 ⊢
  refine evSound_bind_next _ _ _ _ _ _ _ s h1 fun hs1 => ?_
  refine evSound_bind_next _ _ _ _ _ _ _ _ (plainOpenRowProg_sound _ _ _ _ _ _ _ hs1) fun hs2 => ?_
  exact queryRow31Prog_sound _ _ _ _ _ _ hs2

private theorem evSound_reconstruct_tail (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (l : List (Bytes × State)) (evsAll : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15) (s0 : PVSim.Round23.Acc)
    (opt : Option (Input × RawCutTranscriptRun.ErasedPrefix × Parsed × (Fin 22 → Fin 262144)))
    (h : EvSound node pub H l evsAll s0) :
    let prog : Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :=
      match opt with
      | none => Program.done (.rejected evsAll aud)
      | some (inp, tr, p, q') =>
          if quickGuardsW17 tr p q' then Program.done (.accepted evsAll aud inp)
          else Program.done (.rejected evsAll aud)
    let evs := match (eval H prog).2 with | .accepted es _ _ => es | .rejected es _ => es
    EvSound node pub H (l ++ (eval H prog).1) evs s0 := by
  cases opt with
  | none => simpa [eval] using h
  | some r =>
      rcases r with ⟨inp, tr, p, q'⟩
      by_cases hg : quickGuardsW17 tr p q' = true <;> simpa [hg, eval] using h

theorem wAttemptPhase3_sound
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 r2 : State) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (P32 : LiteralTranscript.Prefix) (evsSoFar : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15)
    (s0 : PVSim.Round23.Acc) (l0 : List (Bytes × State))
    (hpre : EvSound AspisRR.RoundKS23.node pub H l0 evsSoFar s0) :
    let r := eval H (wAttemptPhase3 slicer pub coins sw checks C gCol dCol
      reg sorted padQ salts r0 r1 r2 c2w vw P32 evsSoFar aud)
    let evs := match r.2 with | .accepted es _ _ => es | .rejected es _ => es
    EvSound AspisRR.RoundKS23.node pub H (l0 ++ r.1) evs s0 := by
  dsimp only
  unfold wAttemptPhase3
  simp only [eval_bind]
  have h32 := plainOpenRowProg_sound AspisRR.RoundKS23.node pub H
    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P32))
    32 (OpeningRecordCodec.encodePayload .rho ()) _ hpre.1
  have hpre32 := evSound_append AspisRR.RoundKS23.node pub H _ _ _ _ s0 hpre h32
  generalize eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P32))
    32 (OpeningRecordCodec.encodePayload .rho ())) = res32 at hpre32 ⊢
  cases OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (P32.ext (.payload rhoMsg) res32.2.1))) with
  | none =>
      simpa only [eval, List.append_nil, List.append_assoc] using hpre32
  | some q =>
      simp only [eval_bind]
      rw [← List.append_assoc l0 res32.1]
      rw [← List.append_assoc (l0 ++ res32.1)]
      rw [← List.append_assoc ((l0 ++ res32.1) ++ _)]
      refine evSound_reconstruct_tail AspisRR.RoundKS23.node pub H _ _ aud s0 _ ?_
      simp only [List.append_assoc]
      rw [← List.append_assoc l0 res32.1, ← List.append_assoc evsSoFar res32.2.2]
      refine evSound_bind_next _ _ _ _ _ _ _ s0 hpre32 fun hs32 => ?_
      refine evSound_bind_next _ _ _ _ _ _ _ _ (plainOpenRowProg_sound _ _ _ _ _ _ _ hs32) fun hs33 => ?_
      exact finalRowsProg_sound _ _ _ H 34 6 _ _ hs33

private def AttemptEvSound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (l0 : List (Bytes × State))
    (prog : Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input))
    (s : PVSim.Round23.Acc) : Prop :=
  let r := eval H prog
  let evs := match r.2 with | .accepted es _ _ => es | .rejected es _ => es
  EvSound node pub H (l0 ++ r.1) evs s

private theorem attemptEvSound_bind {α : Type} (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (l0 : List (Bytes × State)) (p : Program Bytes State α)
    (k : α → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input))
    (s : PVSim.Round23.Acc)
    (h : ∀ v : View Bytes State α, v = eval H p →
      AttemptEvSound node pub H (l0 ++ v.1) (k v.2) s) :
    AttemptEvSound node pub H l0 (bind p k) s := by
  simpa only [AttemptEvSound, eval_bind, List.append_assoc] using h (eval H p) rfl

theorem wAttempt_sound
    (slicer : CoinSlicer) (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat) (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (wAttempt slicer pub w coins k)
    let evs := match r.2 with | .accepted es _ _ => es | .rejected es _ => es
    TableSound H ((evs.flatMap SEvent.erase).foldl (stepNode AspisRR.RoundKS23.node pub) s).table ∧
    ((evs.flatMap SEvent.erase).foldl (stepNode AspisRR.RoundKS23.node pub) s).log = s.log ++ r.1 := by
  change EvSound AspisRR.RoundKS23.node pub H _ _ s
  rw [← List.nil_append (eval H _).1]
  change AttemptEvSound AspisRR.RoundKS23.node pub H [] (wAttempt slicer pub w coins k) s
  unfold wAttempt
  refine attemptEvSound_bind AspisRR.RoundKS23.node pub H [] _ _ s fun preRes hpreEq => ?_
  have hpre : EvSound AspisRR.RoundKS23.node pub H ([] ++ preRes.1) [preRes.2.2.2] s := by
    rw [List.nil_append, hpreEq]
    simpa only [EvSound, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      prefixProg_sound AspisRR.RoundKS23.node pub H k _ s hs
  by_cases hvalid : pub.tag = 2 ∧ ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x ∧ WalletHonest20 x w
  · rw [dite_eq_left hvalid]
    refine attemptEvSound_bind AspisRR.RoundKS23.node pub H ([] ++ preRes.1) _ _ s fun p1 hp1Eq => ?_
    have hp1 := wAttemptPhase1_sound _ _ _ _ _ _ _ _ _ _ _ _ _ hpre.1 p1 hp1Eq
    have h01 := evSound_append AspisRR.RoundKS23.node pub H _ _ _ _ s hpre hp1
    by_cases hpole : ¬ HonestCopyHelper.OffPole p1.2.2.2.1 p1.2.2.2.2.1
        (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ
          (honestTrace (Classical.choose hvalid.2) w (Classical.choose_spec hvalid.2).2.1))
    · rw [ite_eq_left hpole]
      simpa only [AttemptEvSound, eval, List.append_nil, List.singleton_append] using h01
    · rw [ite_eq_right hpole]
      refine attemptEvSound_bind AspisRR.RoundKS23.node pub H _ _ _ s fun p2a hp2aEq => ?_
      have hp2a := wAttemptPhase2a_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h01.1 p2a hp2aEq
      have h02a := evSound_append AspisRR.RoundKS23.node pub H _ _ _ _ s h01 hp2a
      refine attemptEvSound_bind AspisRR.RoundKS23.node pub H _ _ _ s fun p2b hp2bEq => ?_
      have hp2b := wAttemptPhase2b_sound _ _ _ _ _ _ _ _ _ _ _ _ h02a.1 p2b hp2bEq
      have h02b := evSound_append AspisRR.RoundKS23.node pub H _ _ _ _ s h02a hp2b
      by_cases href : CompleteV2Row8.Row31Refused p2b.2.2.2.2.1.1
      · rw [ite_eq_left href]
        simpa only [AttemptEvSound, eval, List.append_nil, List.singleton_append, List.append_assoc] using h02b
      · rw [ite_eq_right href]
        unfold AttemptEvSound
        apply wAttemptPhase3_sound
        simpa only [List.singleton_append, List.append_assoc] using h02b
  · rw [dite_eq_right hvalid]
    simpa only [AttemptEvSound, eval, List.append_nil] using hpre

/-- All three clauses of `ProviderPropertiesNode AspisRR.RoundKS23.node` hold for `honestEventsW17`. -/
theorem provider_properties_node_w17
    (slicer : CoinSlicer)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15) :
    ProviderPropertiesNode AspisRR.RoundKS23.node
      (honestEventsW17 slicer) (auditW15 decodeAttempt) := by
  intro pub w coins H
  refine ⟨?_, ?_, ?_⟩
  · simp [honestEventsW17, eval_bind, eval]
  · simp only [honestEventsW17, eval_bind, eval, List.append_nil, executeNode, SRun.erase]
    have h0 : TableSound H (⟨PVSim.Round23.Provenance.empty.history.table, [], [], [], false⟩ : PVSim.Round23.Acc).table :=
      fun _ _ h => nomatch h
    have hlog := (retryLoopProg_log_match AspisRR.RoundKS23.node pub H
      (wAttempt slicer pub w coins)
      (fun k s hs => wAttempt_sound slicer pub w coins H k s hs)
      attemptCap 0 ⟨PVSim.Round23.Provenance.empty.history.table, [], [], [], false⟩ h0).2
    simpa using hlog
  · exact provider_audit_length_w15 decodeAttempt _

end AspisRefine.HonestConcreteProviderW17
end
