import AspisHonestConcreteSoundW17

/-! W17, part 4b (2 December 2026): Generic `wAttempt_elim`, single-prefix invariant (`hOnePrefix`),
and Goal 4 (`Failure refusingW17` ↔ all 8 attempts refused, with 8-refusal probability bound). -/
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

def ProgSatisfies (H : Bytes → State)
    (P : AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input → Prop)
    (prog : Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)) : Prop :=
  P (eval H prog).2

theorem progSatisfies_bind {α : Type} (H : Bytes → State)
    (P : AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input → Prop)
    (p : Program Bytes State α)
    (k : α → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input))
    (h : ∀ a, a = (eval H p).2 → ProgSatisfies H P (k a)) :
    ProgSatisfies H P (bind p k) := by
  simpa only [ProgSatisfies, eval_bind] using h (eval H p).2 rfl

/-- Generic eliminator for `wAttempt` avoiding repeated unfolding/defEq of `wAttempt` phases. -/
theorem wAttempt_elim
    (slicer : CoinSlicer) (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat)
    (P : AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input → Prop)
    (hInv : ∀ preRes, preRes = (eval H (prefixProg pub k
        (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).maskNonce)).2 →
      ¬ (pub.tag = 2 ∧ ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x ∧ WalletHonest20 x w) →
      ∀ aud, P (.rejected [preRes.2.2] aud))
    (hValid : ∀ (hvalid : pub.tag = 2 ∧ ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x ∧ WalletHonest20 x w),
      let rand := slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
      let x := Classical.choose hvalid.2
      let hw := (Classical.choose_spec hvalid.2).2
      let sw := chooseSourcePub x w hw
      let T := honestTrace x w hw.1
      let reg := honestReg x T
      let sched := reg.map HelperColumnW8.RLink.row
      let sorted := ActiveW10.schedRows sched
      let checks := PublicW12.publicChecks_of_wallet_w12
        sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
      let C := rustMaskedTrace T rand.m
      let dCol := balancedD rand.dRaw
      let padQ := HonestHelperW2.samplePad rand.padDraws
      ∀ preRes, preRes = (eval H (prefixProg pub k rand.maskNonce)).2 →
      ∀ p1, p1 = (eval H (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts)).2 →
      let aud : CompleteV2.Attempt CompilationW15 :=
        ⟨(x, w), R0P.SemSource.qm31Rank.symm p1.2.2.1, R0P.SemSource.qm31Rank.symm p1.2.2.2.1⟩
      (¬ HonestCopyHelper.OffPole p1.2.2.1 p1.2.2.2.1
          (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
        P (.rejected (preRes.2.2 :: p1.2.2.2.2) aud)) ∧
      (HonestCopyHelper.OffPole p1.2.2.1 p1.2.2.2.1
          (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
        ∀ p2a, p2a = (eval H (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts p1.1 p1.2.1)).2 →
        ∀ p2b, p2b = (eval H (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts p2a.2.2.1)).2 →
        (CompleteV2Row8.Row31Refused p2b.2.2.2.1.1 →
          P (.rejected (preRes.2.2 :: p1.2.2.2.2 ++ p2a.2.2.2 ++ p2b.2.2.2.2) aud)) ∧
        (¬ CompleteV2Row8.Row31Refused p2b.2.2.2.1.1 →
          ProgSatisfies H P (wAttemptPhase3 slicer pub coins sw checks C
            rand.gCol dCol reg sorted padQ rand.salts p1.1 p2a.1 p2b.1 p2a.2.1 p2b.2.1 p2b.2.2.1
            (preRes.2.2 :: p1.2.2.2.2 ++ p2a.2.2.2 ++ p2b.2.2.2.2) aud)))) :
    ProgSatisfies H P (wAttempt slicer pub w coins k) := by
  unfold wAttempt
  refine progSatisfies_bind H P _ _ fun preRes hpreEq => ?_
  by_cases hvalid : pub.tag = 2 ∧ ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x ∧ WalletHonest20 x w
  · rw [dite_eq_left hvalid]
    refine progSatisfies_bind H P _ _ fun p1 hp1Eq => ?_
    have hv := hValid hvalid preRes hpreEq p1 hp1Eq
    by_cases hpole : ¬ HonestCopyHelper.OffPole p1.2.2.1 p1.2.2.2.1
        (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ
          (honestTrace (Classical.choose hvalid.2) w (Classical.choose_spec hvalid.2).2.1))
    · rw [ite_eq_left hpole]
      exact hv.1 hpole
    · rw [ite_eq_right hpole]
      refine progSatisfies_bind H P _ _ fun p2a hp2aEq => ?_
      refine progSatisfies_bind H P _ _ fun p2b hp2bEq => ?_
      have hv2 := hv.2 (Classical.not_not.mp hpole) p2a hp2aEq p2b hp2bEq
      by_cases href : CompleteV2Row8.Row31Refused p2b.2.2.2.1.1
      · rw [ite_eq_left href]
        exact hv2.1 href
      · rw [ite_eq_right href]
        exact hv2.2 href
  · rw [dite_eq_right hvalid]
    exact hInv preRes hpreEq hvalid _

/-! ### 1. Single-prefix invariant (`hOnePrefix`) -/

private theorem attempts_eq_zero_of_no_prefix (evs : List PVSim.Round23.Event)
    (h : ∀ e ∈ evs, isPrefixEvent e = false) :
    (PVSim.Round23.attempts evs).length = 0 := by
  induction evs with
  | nil => rfl
  | cons e t ih =>
      have he := h e (List.mem_cons_self ..)
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases e with
      | «prefix» _ _ _ => simp [isPrefixEvent] at he
      | save _ | query _ _ _ _ _ | opening _ =>
          simpa [PVSim.Round23.attempts] using ht

private theorem noPrefix_append {l1 l2 : List SEvent}
    (h1 : ∀ e ∈ l1.flatMap SEvent.erase, isPrefixEvent e = false)
    (h2 : ∀ e ∈ l2.flatMap SEvent.erase, isPrefixEvent e = false) :
    ∀ e ∈ (l1 ++ l2).flatMap SEvent.erase, isPrefixEvent e = false := by
  intro e he
  rw [List.flatMap_append, List.mem_append] at he
  exact he.elim (h1 e) (h2 e)

private theorem commitFullTreeProg_no_prefix (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ e ∈ (eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap SEvent.erase,
      isPrefixEvent e = false := by
  intro e he
  simp only [commitFullTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, SEvent.erase] at he
  exact commitTreeProg_no_prefix node pub H iid tree tag payloadFn saltFn 18 0 e he

private theorem row0Prog_no_prefix (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (r0 : State) :
    ∀ e ∈ (eval H (row0Prog node pub r0)).2.2.flatMap SEvent.erase, isPrefixEvent e = false := by
  intro e he
  simp only [row0Prog, eval_bind, eval, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, SEvent.erase, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

private theorem plainSemRowProg_no_prefix (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (i : Nat) (tag : Fin 256) (payload : Bytes) :
    ∀ e ∈ (eval H (plainSemRowProg node pub st i tag payload)).2.2.flatMap SEvent.erase,
      isPrefixEvent e = false := by
  intro e he
  simp only [plainSemRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, SEvent.erase, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

private theorem reseedSemRowProg_no_prefix (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (tag : Fin 256) (payload : Bytes) :
    ∀ e ∈ (eval H (reseedSemRowProg node pub st tag payload)).2.2.flatMap SEvent.erase,
      isPrefixEvent e = false := by
  intro e he
  simp only [reseedSemRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, SEvent.erase, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

private theorem plainOpenRowProg_no_prefix (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (i : Nat) (payload : Bytes) :
    ∀ e ∈ (eval H (plainOpenRowProg node pub st i payload)).2.2.flatMap SEvent.erase,
      isPrefixEvent e = false := by
  intro e he
  simp only [plainOpenRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, SEvent.erase, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

private theorem queryChainProg_no_prefix (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) :
    ∀ n s bs xs, ∀ e ∈ (eval H (queryChainProg node pub n s bs xs)).2.2.2.flatMap SEvent.erase,
      isPrefixEvent e = false
  | 0, _, _, _ => by intro e he; cases he
  | n + 1, s, bs, xs => by
      intro e he
      simp only [queryChainProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
        List.cons_append, List.nil_append, SEvent.erase, List.mem_cons] at he
      rcases he with rfl | rfl | ht
      · rfl
      · rfl
      · exact queryChainProg_no_prefix node pub H n _ _ _ e ht

private theorem queryRow31Prog_no_prefix (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (payload : Bytes) :
    ∀ e ∈ (eval H (queryRow31Prog node pub st payload)).2.2.flatMap SEvent.erase,
      isPrefixEvent e = false := by
  intro e he
  simp only [queryRow31Prog, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
    List.cons_append, List.nil_append, SEvent.erase, List.mem_cons] at he
  rcases he with rfl | ht
  · rfl
  · exact queryChainProg_no_prefix node pub H 8 _ [] [] e ht

private theorem wAttemptPhase1_no_prefix
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (a : State × LiteralTranscript.Prefix × QM31Exact × QM31Exact × List SEvent)
    (ha : a = (eval H (wAttemptPhase1 pub k sw checks C gCol dCol reg sorted padQ salts)).2) :
    ∀ e ∈ a.2.2.2.2.flatMap SEvent.erase, isPrefixEvent e = false := by
  rw [ha]
  unfold wAttemptPhase1
  simp only [eval_bind, eval]
  exact noPrefix_append (noPrefix_append (commitFullTreeProg_no_prefix _ _ _ _ _ _ _ _)
    (row0Prog_no_prefix _ _ _ _)) (plainSemRowProg_no_prefix _ _ _ _ _ _ _)

private theorem wAttemptPhase2a_no_prefix
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix)
    (a : State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent)
    (ha : a = (eval H (wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 P2)).2) :
    ∀ e ∈ a.2.2.2.flatMap SEvent.erase, isPrefixEvent e = false := by
  rw [ha]
  unfold wAttemptPhase2a
  simp only [eval_bind, eval]
  exact noPrefix_append (noPrefix_append (noPrefix_append (noPrefix_append
    (noPrefix_append (noPrefix_append (commitFullTreeProg_no_prefix _ _ _ _ _ _ _ _)
      (semRowsProg_no_prefix _ _ _ _ _ _ _ _ _))
      (plainSemRowProg_no_prefix _ _ _ _ _ _ _))
      (reseedSemRowProg_no_prefix _ _ _ _ _ _))
      (plainOpenRowProg_no_prefix _ _ _ _ _ _))
      (plainOpenRowProg_no_prefix _ _ _ _ _ _))
      (plainOpenRowProg_no_prefix _ _ _ _ _ _)

private theorem wAttemptPhase2b_no_prefix
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (P30 : LiteralTranscript.Prefix)
    (a : State × LiteralTranscript.VWord × LiteralTranscript.Prefix × LiteralTranscript.Challenge × List SEvent)
    (ha : a = (eval H (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30)).2) :
    ∀ e ∈ a.2.2.2.2.flatMap SEvent.erase, isPrefixEvent e = false := by
  rw [ha]
  unfold wAttemptPhase2b
  simp only [eval_bind, eval]
  exact noPrefix_append (noPrefix_append (commitFullTreeProg_no_prefix _ _ _ _ _ _ _ _)
    (plainOpenRowProg_no_prefix _ _ _ _ _ _)) (queryRow31Prog_no_prefix _ _ _ _ _)

private theorem prefixShape_reconstruct_tail (H : Bytes → State)
    (evsAll : List SEvent) (aud : CompleteV2.Attempt CompilationW15)
    (p : PVSim.Round23.Event) (rest : List PVSim.Round23.Event)
    (hpTrue : isPrefixEvent p = true)
    (heq : evsAll.flatMap SEvent.erase = p :: rest)
    (hrest : ∀ e ∈ rest, isPrefixEvent e = false)
    (opt : Option (Input × RawCutTranscriptRun.ErasedPrefix × Parsed × (Fin 22 → Fin 262144))) :
    ProgSatisfies H
      (fun out =>
        let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
        ∃ p' rest', evs.flatMap SEvent.erase = p' :: rest' ∧
          isPrefixEvent p' = true ∧ ∀ e ∈ rest', isPrefixEvent e = false)
      (match opt with
       | none => Program.done (.rejected evsAll aud)
       | some (inp, tr, pr, q') =>
           if quickGuardsW17 tr pr q' then Program.done (.accepted evsAll aud inp)
           else Program.done (.rejected evsAll aud)) := by
  cases opt with
  | none => exact ⟨p, rest, heq, hpTrue, hrest⟩
  | some r =>
      rcases r with ⟨inp, tr, pr, q'⟩
      by_cases hg : quickGuardsW17 tr pr q' = true <;>
        simpa only [ProgSatisfies, hg, ↓reduceIte, Bool.false_eq_true, eval] using ⟨p, rest, heq, hpTrue, hrest⟩

private theorem wAttemptPhase3_prefix_shape
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 r2 : State) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (P32 : LiteralTranscript.Prefix) (evsSoFar : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15)
    (p : PVSim.Round23.Event) (rest0 : List PVSim.Round23.Event)
    (hpTrue : isPrefixEvent p = true)
    (hsoFar : evsSoFar.flatMap SEvent.erase = p :: rest0)
    (hrest0 : ∀ e ∈ rest0, isPrefixEvent e = false) :
    ProgSatisfies H
      (fun out =>
        let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
        ∃ p' rest', evs.flatMap SEvent.erase = p' :: rest' ∧
          isPrefixEvent p' = true ∧ ∀ e ∈ rest', isPrefixEvent e = false)
      (wAttemptPhase3 slicer pub coins sw checks C gCol dCol
        reg sorted padQ salts r0 r1 r2 c2w vw P32 evsSoFar aud) := by
  unfold wAttemptPhase3
  refine progSatisfies_bind H _ _ _ fun res32 hres32 => ?_
  have hno32 : ∀ e ∈ res32.2.flatMap SEvent.erase, isPrefixEvent e = false := by
    rw [hres32]; exact plainOpenRowProg_no_prefix _ _ _ _ _ _
  cases hq : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (P32.ext (.payload rhoMsg) res32.1))) with
  | none =>
      simp only [ProgSatisfies, hq, eval]
      refine ⟨p, rest0 ++ res32.2.flatMap SEvent.erase, ?_, hpTrue, ?_⟩
      · simp only [List.flatMap_append, hsoFar, List.cons_append]
      · intro e he
        rcases List.mem_append.mp he with h | h
        · exact hrest0 e h
        · exact hno32 e h
  | some q =>
      simp only [hq]
      refine progSatisfies_bind H _ _ _ fun res33 hres33 => ?_
      have hno33 : ∀ e ∈ res33.2.flatMap SEvent.erase, isPrefixEvent e = false := by
        rw [hres33]; exact plainOpenRowProg_no_prefix _ _ _ _ _ _
      refine progSatisfies_bind H _ _ _ fun finRes hfinRes => ?_
      have hnofin : ∀ e ∈ finRes.2.flatMap SEvent.erase, isPrefixEvent e = false := by
        rw [hfinRes]; exact finalRowsProg_no_prefix _ _ _ _ _ _ _
      refine prefixShape_reconstruct_tail H _ aud p
        (rest0 ++ res32.2.flatMap SEvent.erase ++ res33.2.flatMap SEvent.erase ++ finRes.2.flatMap SEvent.erase)
        hpTrue ?_ ?_ _
      · simp only [List.flatMap_append, hsoFar, List.cons_append]
      · intro e he
        simp only [List.mem_append] at he
        rcases he with ((h | h) | h) | h
        · exact hrest0 e h
        · exact hno32 e h
        · exact hno33 e h
        · exact hnofin e h

/-- Every attempt of `wAttempt` begins with one `.prefix` event and emits zero `.prefix` events
in its body. -/
theorem wAttempt_prefix_shape
    (slicer : CoinSlicer) (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat) :
    let out := (eval H (wAttempt slicer pub w coins k)).2
    let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
    ∃ p rest, evs.flatMap SEvent.erase = p :: rest ∧
      isPrefixEvent p = true ∧ ∀ e ∈ rest, isPrefixEvent e = false := by
  refine wAttempt_elim slicer pub w coins H k
    (fun out =>
      let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
      ∃ p rest, evs.flatMap SEvent.erase = p :: rest ∧
        isPrefixEvent p = true ∧ ∀ e ∈ rest, isPrefixEvent e = false) ?_ ?_
  · intro preRes hpreEq _ _
    have hp0 : ∃ p, preRes.2.2.erase = [p] ∧ isPrefixEvent p = true := by rw [hpreEq]; exact ⟨_, rfl, rfl⟩
    rcases hp0 with ⟨p, hpErase, hpTrue⟩
    exact ⟨p, [], by simp [hpErase], hpTrue, fun _ h => nomatch h⟩
  · intro hvalid
    dsimp only
    intro preRes hpreEq p1 hp1Eq
    have hp0 : ∃ p, preRes.2.2.erase = [p] ∧ isPrefixEvent p = true := by rw [hpreEq]; exact ⟨_, rfl, rfl⟩
    rcases hp0 with ⟨p, hpErase, hpTrue⟩
    have hno1 := wAttemptPhase1_no_prefix _ _ _ _ _ _ _ _ _ _ _ _ p1 hp1Eq
    refine ⟨fun _ => ⟨p, p1.2.2.2.2.flatMap SEvent.erase, by simp [hpErase], hpTrue, hno1⟩,
      fun _ p2a hp2aEq p2b hp2bEq => ?_⟩
    have hno2a := wAttemptPhase2a_no_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ p2a hp2aEq
    have hno2b := wAttemptPhase2b_no_prefix _ _ _ _ _ _ _ _ _ _ _ p2b hp2bEq
    have hrest2b : ∀ e ∈ (p1.2.2.2.2 ++ p2a.2.2.2 ++ p2b.2.2.2.2).flatMap SEvent.erase,
        isPrefixEvent e = false :=
      noPrefix_append (noPrefix_append hno1 hno2a) hno2b
    have hsoFar : (preRes.2.2 :: p1.2.2.2.2 ++ p2a.2.2.2 ++ p2b.2.2.2.2).flatMap SEvent.erase =
        p :: (p1.2.2.2.2 ++ p2a.2.2.2 ++ p2b.2.2.2.2).flatMap SEvent.erase := by
      simp [hpErase]
    exact ⟨fun _ => ⟨p, _, hsoFar, hpTrue, hrest2b⟩,
      fun _ => wAttemptPhase3_prefix_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ hpTrue hsoFar hrest2b⟩

/-- `hOnePrefix` for `wAttempt` (discharged with NO hypothesis). -/
theorem wAttempt_one_prefix
    (slicer : CoinSlicer) (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat) :
    match (eval H (wAttempt slicer pub w coins k)).2 with
    | .accepted evs _ _ => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length = 1
    | .rejected evs _ => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length = 1 := by
  have h := wAttempt_prefix_shape slicer pub w coins H k
  dsimp only at h
  cases hres : (eval H (wAttempt slicer pub w coins k)).2 with
  | accepted evs a inp =>
      simp only [hres] at h ⊢
      rcases h with ⟨p, rest, heq, hp, hrest⟩
      rw [heq]
      cases p with
      | «prefix» a d b =>
          have h0 := attempts_eq_zero_of_no_prefix rest hrest
          simp only [PVSim.Round23.attempts, List.filterMap_cons, List.length_cons] at h0 ⊢
          omega
      | save _ | query _ _ _ _ _ | opening _ => simp [isPrefixEvent] at hp
  | rejected evs a =>
      simp only [hres] at h ⊢
      rcases h with ⟨p, rest, heq, hp, hrest⟩
      rw [heq]
      cases p with
      | «prefix» a d b =>
          have h0 := attempts_eq_zero_of_no_prefix rest hrest
          simp only [PVSim.Round23.attempts, List.filterMap_cons, List.length_cons] at h0 ⊢
          omega
      | save _ | query _ _ _ _ _ | opening _ => simp [isPrefixEvent] at hp

/-! ### 2. Goal 4: `Failure refusingW17` ↔ all 8 attempts refused, plus 8-refusal bound -/

/-- Attempt `k` of `wAttempt` is refused (returns `.rejected`). -/
def attemptRefusedW17
    (slicer : CoinSlicer) (pub : AspisRR.Public) (w : AspisRR.Witness)
    (coins : Bytes) (H : Bytes → State) (k : Nat) : Prop :=
  match (eval H (wAttempt slicer pub w coins k)).2 with
  | .accepted _ _ _ => False
  | .rejected _ _ => True

private theorem retryLoopProg_result_none_iff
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
          rw [retryLoopProg_result_none_iff H runAttempt fuel (k + 1)]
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

private theorem retryLoopProg_len_le
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)) :
    ∀ fuel k, (eval H (retryLoopProg runAttempt fuel k)).2.2.1.length ≤ fuel
  | 0, _ => by simp [retryLoopProg, eval]
  | fuel + 1, k => by
      simp only [retryLoopProg, eval_bind]
      cases (eval H (runAttempt k)).2 with
      | accepted evs a inp => simp [eval]
      | rejected evs a =>
          simp only [eval_bind, eval, List.length_cons]
          have ih := retryLoopProg_len_le H runAttempt fuel (k + 1)
          omega

private theorem retryLoopProg_len_pos
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)) :
    ∀ fuel k, 0 < fuel → 0 < (eval H (retryLoopProg runAttempt fuel k)).2.2.1.length
  | 0, _, h => by omega
  | fuel + 1, k, _ => by
      simp only [retryLoopProg, eval_bind]
      cases (eval H (runAttempt k)).2 with
      | accepted evs a inp => simp [eval]
      | rejected evs a => simp [eval_bind, eval]

/-- Goal 4 (exact equivalence): `Failure refusingW17` on the concrete 8-attempt provider
holds if and only if all 8 attempts `k ∈ Fin 8` are refused by `wAttempt`. -/
theorem failure_iff_all_eight_refused
    (slicer : CoinSlicer)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes) (H : Bytes → State) :
    let run := (eval H (honestEventsW17 slicer pub w coins)).2
    Failure refusingW17 (auditW15 decodeAttempt run) run.result ↔
      ∀ k : Fin 8, attemptRefusedW17 slicer pub w coins H k.val := by
  dsimp only
  have hlenEq : (auditW15 decodeAttempt
      (eval H (honestEventsW17 slicer pub w coins)).2).length =
      (eval H (retryLoopProg (wAttempt slicer pub w coins) 8 0)).2.2.1.length := by
    rw [provider_audit_length_w15]
    simp only [honestEventsW17, eval_bind, eval, SRun.erase, attemptCap]
    refine retryLoopProg_count_eq H
      (fun evs => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length)
      (by simp [PVSim.Round23.attempts])
      (fun a b => by simp [PVSim.Round23.attempts, List.flatMap_append, List.filterMap_append, List.length_append])
      _ ?_ 8 0
    intro j
    have hj := wAttempt_one_prefix slicer pub w coins H j
    generalize (eval H (wAttempt slicer pub w coins j)).2 = out at hj ⊢
    cases out <;> exact hj
  have hle8 : (auditW15 decodeAttempt
      (eval H (honestEventsW17 slicer pub w coins)).2).length ≤ 8 := by
    rw [hlenEq]
    exact retryLoopProg_len_le H _ 8 0
  have hpos : 0 < (auditW15 decodeAttempt
      (eval H (honestEventsW17 slicer pub w coins)).2).length := by
    rw [hlenEq]
    exact retryLoopProg_len_pos H _ 8 0 (by decide)
  have hne : auditW15 decodeAttempt
      (eval H (honestEventsW17 slicer pub w coins)).2 ≠ [] := by
    intro hnil; rw [hnil] at hpos; simp at hpos
  have hnotGt : ¬ (8 < (auditW15 decodeAttempt
      (eval H (honestEventsW17 slicer pub w coins)).2).length) := by
    omega
  simp only [Failure, refusingW17, Finset.notMem_empty, and_false, exists_false, hne, hnotGt, false_or]
  constructor
  · rintro ⟨_, hnone⟩ k
    simp only [honestEventsW17, eval_bind, eval, attemptCap] at hnone
    have hall := (retryLoopProg_result_none_iff H _ 8 0).mp hnone k.val k.isLt
    simpa [attemptRefusedW17] using hall
  · intro hall
    have hnone : (eval H (retryLoopProg (wAttempt slicer pub w coins) 8 0)).2.2.2 = none :=
      (retryLoopProg_result_none_iff H _ 8 0).mpr (fun j hj => by
        simpa [attemptRefusedW17] using hall ⟨j, hj⟩)
    have hlen8 : (eval H (retryLoopProg (wAttempt slicer pub w coins) 8 0)).2.2.1.length = 8 :=
      retryLoopProg_none_implies_aud_length_eq H _ 8 0 hnone
    exact ⟨hlenEq.trans hlen8, by simpa [honestEventsW17, eval_bind, eval, attemptCap] using hnone⟩

/-- Goal 4 (8-refusal probability bound): under any independent per-attempt uniform space `X`
where each attempt's refusal event has mass `≤ ρ`, the 8-attempt exhaustion probability is
at most `ρ ^ 8`. -/
theorem failure_prob_le_pow8 {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
    (f : Nat → X → O) (refused : O → Prop) (ρ : ℚ)
    (hper : ∀ j < 8, PTOP.PrivacyGame.mass (PTOP.PrivacyGame.uniform : X → ℚ)
      (fun x => refused (f j x)) ≤ ρ) :
    PTOP.PrivacyGame.mass (PTOP.PrivacyGame.uniform : (Fin 8 → X) → ℚ)
      (fun t => PTOP.ComposeTerminal31P.call31 f refused 8 0 t = none) ≤ ρ ^ 8 := by
  exact AspisRefine.CompleteV2Refusal.exhaust_le_pow f refused 8 0 ρ (fun j hj => by simpa using hper j hj)

end AspisRefine.HonestConcreteProviderW17
end
