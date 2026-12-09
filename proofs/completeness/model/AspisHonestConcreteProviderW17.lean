import AspisHonestConcretePrefixW17

/-! W17, part 4c (2 December 2026): Concrete byte-output reconstruction (`hOut_w17`)
for `byteOutputW17` on `honestEventsW17`. -/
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

private theorem commitTreeProg_no_row39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i, findRowBytes 39
      ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.2.flatMap SEvent.erase) = none
  | 0, i => rfl
  | n + 1, i => by
      simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, SEvent.erase]
      rw [findRowBytes_append_none _ _ _ (by
        rw [findRowBytes_append_none _ _ _ (commitTreeProg_no_row39 node pub H iid tree tag payloadFn saltFn n (2 * i))]
        exact commitTreeProg_no_row39 node pub H iid tree tag payloadFn saltFn n (2 * i + 1))]
      rfl

private theorem commitFullTreeProg_no_row39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    findRowBytes 39 ((eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap SEvent.erase) = none := by
  simp only [commitFullTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, SEvent.erase]
  exact commitTreeProg_no_row39 node pub H iid tree tag payloadFn saltFn 18 0

private theorem semRowsProg_no_row39 (pub : AspisRR.Public) (r0 : State)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (H : Bytes → State) :
    ∀ start count P,
      findRowBytes 39 ((eval H (semRowsProg pub r0 c1w c2w semRule start count P)).2.2.flatMap SEvent.erase) = none
  | _, 0, _ => rfl
  | start, count + 1, P => by
      unfold semRowsProg
      by_cases h : start < 25
      · rw [dite_eq_left h]
        simp only [eval_bind, eval, List.flatMap_append]
        have h1 : findRowBytes 39 ((eval H (plainSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) start
            (SemanticRecordCodec.payloadTag (semRule P ⟨start, h⟩))
            (SemanticRecordCodec.payloadBytes (semRule P ⟨start, h⟩)))).2.2.flatMap SEvent.erase) = none := by
          simp [plainSemRowProg, eval_bind, eval, askFrameNode_eval, SEvent.erase, findRowBytes, show start ≠ 39 by omega]
        rw [findRowBytes_append_none _ _ _ h1]
        exact semRowsProg_no_row39 pub r0 c1w c2w semRule H (start + 1) count _
      · rw [dite_eq_right h]; rfl

private theorem queryChainProg_no_row39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) :
    ∀ n s bs xs, findRowBytes 39 ((eval H (queryChainProg node pub n s bs xs)).2.2.2.flatMap SEvent.erase) = none
  | 0, _, _, _ => rfl
  | n + 1, s, bs, xs => by
      simp only [queryChainProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
        List.cons_append, List.nil_append, SEvent.erase, findRowBytes]
      exact queryChainProg_no_row39 node pub H n _ _ _

private theorem queryRow31Prog_no_row39 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (payload : Bytes) :
    findRowBytes 39 ((eval H (queryRow31Prog node pub st payload)).2.2.flatMap SEvent.erase) = none := by
  unfold queryRow31Prog
  simp only [eval_bind, eval, askFrameNode_eval, List.flatMap_cons, List.cons_append, List.nil_append, SEvent.erase]
  simp only [findRowBytes, show (31 : Nat) ≠ 39 by decide, ↓reduceIte]
  exact queryChainProg_no_row39 node pub H 8 _ [] []

private theorem wAttemptPhase1_no_row39
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (a : State × LiteralTranscript.Prefix × QM31Exact × QM31Exact × List SEvent)
    (ha : a = (eval H (wAttemptPhase1 pub k sw checks C gCol dCol reg sorted padQ salts)).2) :
    findRowBytes 39 (a.2.2.2.2.flatMap SEvent.erase) = none := by
  rw [ha]
  unfold wAttemptPhase1
  simp only [eval_bind, eval]
  exact noRow39_append (noRow39_append (commitFullTreeProg_no_row39 _ _ _ _ _ _ _ _) rfl) rfl

private theorem wAttemptPhase2a_no_row39
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix)
    (a : State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent)
    (ha : a = (eval H (wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 P2)).2) :
    findRowBytes 39 (a.2.2.2.flatMap SEvent.erase) = none := by
  rw [ha]
  unfold wAttemptPhase2a
  simp only [eval_bind, eval]
  exact noRow39_append (noRow39_append (noRow39_append (noRow39_append
    (noRow39_append (noRow39_append (commitFullTreeProg_no_row39 _ _ _ _ _ _ _ _)
      (semRowsProg_no_row39 _ _ _ _ _ _ _ _ _)) rfl) rfl) rfl) rfl) rfl

private theorem wAttemptPhase2b_no_row39
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (P30 : LiteralTranscript.Prefix)
    (a : State × LiteralTranscript.VWord × LiteralTranscript.Prefix × LiteralTranscript.Challenge × List SEvent)
    (ha : a = (eval H (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30)).2) :
    findRowBytes 39 (a.2.2.2.2.flatMap SEvent.erase) = none := by
  rw [ha]
  unfold wAttemptPhase2b
  simp only [eval_bind, eval]
  exact noRow39_append (noRow39_append (commitFullTreeProg_no_row39 _ _ _ _ _ _ _ _) rfl)
    (queryRow31Prog_no_row39 _ _ _ _ _)

private theorem reconstructInputW17_none_of_no_row39 (slicer : CoinSlicer) (pub : AspisRR.Public)
    (coins : Bytes) (evs : List PVSim.Round23.Event) (h39 : findRowBytes 39 evs = none) :
    reconstructInputW17 slicer pub coins evs = none := by
  unfold reconstructInputW17
  cases h1 : findAttemptIndex evs with
  | none => simp only [h1, Option.bind_none]; rfl
  | some k =>
      cases h2 : findStartRoot evs with
      | none => simp only [h1, h2, Option.bind_some, Option.bind_none]; rfl
      | some r0 => simp only [h1, h2, h39, Option.bind_some, Option.bind_none]; rfl

def ByteOutProp (slicer : CoinSlicer) (pub : AspisRR.Public) (coins : Bytes)
    (out : AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) : Prop :=
  match out with
  | .accepted evs _ inp =>
      (match reconstructInputW17 slicer pub coins (evs.flatMap SEvent.erase) with
       | none => none
       | some (i, tr, p, q) => if quickGuardsW17 tr p q then some i else none) = some inp
  | .rejected evs _ =>
      (match reconstructInputW17 slicer pub coins (evs.flatMap SEvent.erase) with
       | none => none
       | some (i, tr, p, q) => if quickGuardsW17 tr p q then some i else none) = none

private theorem byteOutput_tail_generic (H : Bytes → State)
    (evsAll : List SEvent) (aud : CompleteV2.Attempt CompilationW15)
    (rec : List PVSim.Round23.Event → Option (Input × RawCutTranscriptRun.ErasedPrefix × Parsed × (Fin 22 → Fin 262144))) :
    ProgSatisfies H
      (fun out =>
        match out with
        | .accepted evs _ inp =>
            (match rec (evs.flatMap SEvent.erase) with
             | none => none
             | some (i, tr, p, q) => if quickGuardsW17 tr p q then some i else none) = some inp
        | .rejected evs _ =>
            (match rec (evs.flatMap SEvent.erase) with
             | none => none
             | some (i, tr, p, q) => if quickGuardsW17 tr p q then some i else none) = none)
      (match rec (evsAll.flatMap SEvent.erase) with
       | none => Program.done (.rejected evsAll aud)
       | some (inp, tr, p, q') =>
           if quickGuardsW17 tr p q' then Program.done (.accepted evsAll aud inp)
           else Program.done (.rejected evsAll aud)) := by
  unfold ProgSatisfies
  cases h : rec (evsAll.flatMap SEvent.erase) with
  | none => simp only [eval, h]
  | some r =>
      rcases r with ⟨inp, tr, p, q'⟩
      cases hg : quickGuardsW17 tr p q' <;> simp only [eval, h, hg, ↓reduceIte, Bool.false_eq_true]

private theorem wAttemptPhase3_byteOutput_single
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 r2 : State) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (P32 : LiteralTranscript.Prefix) (evsSoFar : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15)
    (h39 : findRowBytes 39 (evsSoFar.flatMap SEvent.erase) = none) :
    ProgSatisfies H (ByteOutProp slicer pub coins)
      (wAttemptPhase3 slicer pub coins sw checks C gCol dCol
        reg sorted padQ salts r0 r1 r2 c2w vw P32 evsSoFar aud) := by
  unfold wAttemptPhase3
  refine progSatisfies_bind H (ByteOutProp slicer pub coins) _ _ fun res32 hres32 => ?_
  have hno39_32 : findRowBytes 39 (res32.2.flatMap SEvent.erase) = none := by
    rw [hres32]; rfl
  cases hq : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (P32.ext (.payload rhoMsg) res32.1))) with
  | none =>
      simp only [ProgSatisfies, ByteOutProp, hq, eval]
      rw [reconstructInputW17_none_of_no_row39 slicer pub coins _ (noRow39_append h39 hno39_32)]
  | some q =>
      simp only [hq]
      refine progSatisfies_bind H (ByteOutProp slicer pub coins) _ _ fun res33 _ => ?_
      refine progSatisfies_bind H (ByteOutProp slicer pub coins) _ _ fun finRes _ => ?_
      exact byteOutput_tail_generic H (evsSoFar ++ res32.2 ++ res33.2 ++ finRes.2) aud
        (reconstructInputW17 slicer pub coins)

/-- On any single attempt `k`, evaluating `byteOutputW17` on that attempt's erased events recovers
`some inp` if `.accepted` and `none` if `.rejected`. -/
theorem wAttempt_byteOutput_single
    (slicer : CoinSlicer) (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat) :
    ProgSatisfies H (ByteOutProp slicer pub coins)
      (wAttempt slicer pub w coins k) := by
  refine wAttempt_elim slicer pub w coins H k
    (ByteOutProp slicer pub coins) ?_ ?_
  · intro preRes hpreEq _ _
    have hno39_pre : findRowBytes 39 ([preRes.2.2].flatMap SEvent.erase) = none := by rw [hpreEq]; rfl
    simp only [ByteOutProp]
    rw [reconstructInputW17_none_of_no_row39 slicer pub coins _ hno39_pre]
  · intro hvalid
    dsimp only
    intro preRes hpreEq p1 hp1Eq
    have hno39_pre : findRowBytes 39 ([preRes.2.2].flatMap SEvent.erase) = none := by rw [hpreEq]; rfl
    have hno39_p1 := wAttemptPhase1_no_row39 _ _ _ _ _ _ _ _ _ _ _ _ p1 hp1Eq
    have h39_1 : findRowBytes 39 ((preRes.2.2 :: p1.2.2.2.2).flatMap SEvent.erase) = none := by
      simpa only [List.singleton_append] using noRow39_append hno39_pre hno39_p1
    refine ⟨fun _ => ?_, fun _ p2a hp2aEq p2b hp2bEq => ?_⟩
    · simp only [ByteOutProp]
      rw [reconstructInputW17_none_of_no_row39 slicer pub coins _ h39_1]
    · have hno39_p2a := wAttemptPhase2a_no_row39 _ _ _ _ _ _ _ _ _ _ _ _ _ _ p2a hp2aEq
      have hno39_p2b := wAttemptPhase2b_no_row39 _ _ _ _ _ _ _ _ _ _ _ p2b hp2bEq
      have h39_2b : findRowBytes 39 ((preRes.2.2 :: p1.2.2.2.2 ++ p2a.2.2.2 ++ p2b.2.2.2.2).flatMap SEvent.erase) = none :=
        noRow39_append (noRow39_append h39_1 hno39_p2a) hno39_p2b
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [ByteOutProp]
        rw [reconstructInputW17_none_of_no_row39 slicer pub coins _ h39_2b]
      · apply wAttemptPhase3_byteOutput_single
        exact h39_2b

private theorem retryLoopProg_fromLastDelim_nonempty
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input))
    (hshape : ∀ k,
      let out := (eval H (runAttempt k)).2
      let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
      ∃ p rest, evs.flatMap SEvent.erase = p :: rest ∧
        isPrefixEvent p = true ∧ ∀ e ∈ rest, isPrefixEvent e = false) :
    ∀ fuel k,
      (fromLastDelim isPrefixEvent
        (((eval H (retryLoopProg runAttempt (fuel + 1) k)).2.1).flatMap SEvent.erase)).isEmpty = false
  | 0, k => by
      have hs1 := hshape k
      dsimp only at hs1
      simp only [retryLoopProg, eval_bind]
      cases hk1 : (eval H (runAttempt k)).2 <;> rw [hk1] at hs1
      · rcases hs1 with ⟨p1, r1, heq1, hp1, hr1⟩
        simp [eval, heq1, fromLastDelim_single isPrefixEvent p1 r1 hp1 hr1]
      · rcases hs1 with ⟨p1, r1, heq1, hp1, hr1⟩
        simp [eval_bind, eval, List.append_nil, heq1,
          fromLastDelim_single isPrefixEvent p1 r1 hp1 hr1]
  | fuel + 1, k => by
      have hs1 := hshape k
      dsimp only at hs1
      rw [retryLoopProg, eval_bind]
      dsimp only
      cases hk1 : (eval H (runAttempt k)).2 <;> rw [hk1] at hs1
      · rcases hs1 with ⟨p1, r1, heq1, hp1, hr1⟩
        simp [eval, heq1, fromLastDelim_single isPrefixEvent p1 r1 hp1 hr1]
      · simp only [eval_bind, eval, List.flatMap_append]
        have htail := retryLoopProg_fromLastDelim_nonempty H runAttempt hshape fuel (k + 1)
        rw [fromLastDelim_append_delim isPrefixEvent _ _ htail]
        exact htail

/-- Helper: `fromLastDelim isPrefixEvent` on a `retryLoopProg` run extracts the last attempt's erased events. -/
private theorem retryLoopProg_fromLastDelim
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
              have ih := retryLoopProg_fromLastDelim H runAttempt hshape f hsingle (fuel' + 1) (k + 1) (by omega)
              dsimp only at ih
              have hnonempty := retryLoopProg_fromLastDelim_nonempty H runAttempt hshape fuel' (k + 1)
              simp only [eval_bind, eval, List.flatMap_append]
              rw [fromLastDelim_append_delim isPrefixEvent _ _ hnonempty]
              exact ih

/-- Concrete `hOut_w17` for `byteOutputW17`: discharged with NO hypothesis. -/
theorem hOut_w17
    (slicer : CoinSlicer) (pub : AspisRR.Public) (w : AspisRR.Witness)
    (coins : Bytes) (H : Bytes → State) :
    output (byteOutputW17 slicer) pub
      (eval H (honestEventsW17 slicer pub w coins)).2 =
    (eval H (honestEventsW17 slicer pub w coins)).2.result := by
  simp only [output, byteOutputW17, honestEventsW17, eval_bind, eval]
  refine retryLoopProg_fromLastDelim H _ ?_
    (fun es => match reconstructInputW17 slicer pub coins es with
      | none => none
      | some (i, tr, p, q) => if quickGuardsW17 tr p q then some i else none)
    ?_ attemptCap 0 (by decide)
  · exact wAttempt_prefix_shape slicer pub w coins H
  · exact wAttempt_byteOutput_single slicer pub w coins H

end AspisRefine.HonestConcreteProviderW17
end
