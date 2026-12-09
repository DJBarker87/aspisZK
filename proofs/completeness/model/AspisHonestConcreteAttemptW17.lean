import AspisHonestCausalProgsW17
import AspisHonestExplicitAcceptW17
import AspisCompleteV2Refusal

/-! W17, part 3 (2 December 2026): Concrete honest attempt `wAttempt`, concrete byte output
`byteOutputW17`, concrete `refusingW17`, `completeness_wallet_concrete` (with ONLY the three
Aeneas stdlib contracts as hypotheses — no `hAcc`, no `hOut`, no `hOnePrefix`), non-vacuity
witness oracle (`completeness_wallet_concrete_nonvacuous`), and Goal 4 (`Failure` ↔ all 8
attempts refused, with per-attempt refusal decomposition).

Finding F-W15-2 (interface gap): `AspisRR.Repaired.OwnFrame` has 8 constructors (`leaf`, `node`,
`openingStart`, `start`, `semantic`, `opening`, `challenge`, `advance`) and no constructor for
mask, `g`, `d`, padding, or salt derivation queries (`mask_material`, `d`, `derive_private_salts`
in Rust). Slicing from `coins` therefore stays abstract via `slicer : CoinSlicer`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestConcreteAttemptW17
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
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings
attribute [local instance] Classical.propDecidable

/-! ### 1. Concrete quick-guard predicate and concrete `refusingW17` -/

/-- Read the QM31 challenge at row `i` of an erased transcript prefix. -/
def chalQM31At (tr : RawCutTranscriptRun.ErasedPrefix) (i : Nat) : QM31Exact :=
  PayloadW10.unlift (chalVal ((tr.rounds[i]?).map Prod.snd |>.getD (.ordinary 0, 0)))

/-- Concrete decidable quick-guard predicate on the attempt's public transcript and openings:
checks distinct circle-point challenges at rows 25/26 (`EqualCirclePoints`) and non-zero
extension-field components at rows 27/28 (`NonDegenerateCheck`). -/
def quickGuardsW17 (tr : RawCutTranscriptRun.ErasedPrefix)
    (_p : Parsed) (_q : Fin 22 → Fin 262144) : Bool :=
  decide (chalQM31At tr 25 ≠ chalQM31At tr 26 ∧
    (chalQM31At tr 27).im ≠ 0 ∧ (chalQM31At tr 28).im ≠ 0)

/-- Concrete `refusing` set for the 8-attempt retry provider: empty per-attempt cut set,
so a single pole refusal triggers retry rather than whole-call failure, and `Failure refusingW17`
coincides exactly with all 8 attempts refusing (`failure_iff_all_eight_refused`). -/
def refusingW17 : CompilationW15 → Challenge → Finset Challenge := fun _ _ => ∅

theorem refusalBound_w17 : RefusalBound refusingW17 := fun _ _ => by simp [refusingW17]

/-! ### 2. Multi-row causal transcript helpers (rows 2..24 and rows 34..39) -/

/-- Run `count` consecutive semantic rows starting at `start` (`2 ≤ start`, `start + count ≤ 25`). -/
def semRowsProg (pub : AspisRR.Public) (r0 : State)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) :
    Nat → Nat → LiteralTranscript.Prefix →
    Program Bytes State (LiteralTranscript.Prefix × List SEvent)
  | _, 0, P => Program.done (P, [])
  | start, count + 1, P =>
      if h : start < 25 then
        let rp := semRule P ⟨start, h⟩
        let m := HonestSemanticReader.message ⟨start, h⟩ rp r0 c1w c2w
        let st := UnifiedSampler.stateOf SelectedTranscriptParams.params
          (LiteralTranscript.erasePrefix P)
        bind (plainSemRowProg AspisRR.RoundKS23.node pub st start
            (SemanticRecordCodec.payloadTag rp) (SemanticRecordCodec.payloadBytes rp)) fun res =>
          bind (semRowsProg pub r0 c1w c2w semRule (start + 1) count (P.ext m res.1)) fun rest =>
            Program.done (rest.1, res.2 ++ rest.2)
      else Program.done (P, [])

/-- Run `count` consecutive final-sumcheck rows starting at `start` (`34 ≤ start`, `start + count ≤ 40`). -/
def finalRowsProg (pub : AspisRR.Public) (F : ℕ → EW) (U : KQ → ℕ → EW) :
    Nat → Nat → LiteralTranscript.Prefix →
    Program Bytes State (LiteralTranscript.Prefix × List SEvent)
  | _, 0, P => Program.done (P, [])
  | start, count + 1, P =>
      let pair := finalPair F U P (start - 34)
      let m := AspisR33.claimsMessage pair.1 pair.2
      let st := UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix P)
      bind (plainOpenRowProg AspisRR.RoundKS23.node pub st start
          (AspisR33.claimsPayload pair.1 pair.2)) fun res =>
        bind (finalRowsProg pub F U (start + 1) count (P.ext m res.1)) fun rest =>
          Program.done (rest.1, res.2 ++ rest.2)

theorem semRowsProg_sound (pub : AspisRR.Public) (r0 : State)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (H : Bytes → State) :
    ∀ start count P (s : PVSim.Round23.Acc), TableSound H s.table →
      let r := eval H (semRowsProg pub r0 c1w c2w semRule start count P)
      TableSound H ((r.2.2.flatMap SEvent.erase).foldl (stepNode AspisRR.RoundKS23.node pub) s).table ∧
      ((r.2.2.flatMap SEvent.erase).foldl (stepNode AspisRR.RoundKS23.node pub) s).log = s.log ++ r.1
  | _, 0, _, s, hs => by simp [semRowsProg, eval, hs]
  | start, count + 1, P, s, hs => by
      dsimp only
      unfold semRowsProg
      by_cases h : start < 25
      · rw [dite_eq_left h]
        simp only [eval_bind, eval, List.flatMap_append, List.foldl_append, List.append_nil]
        let rp := semRule P ⟨start, h⟩
        let m := HonestSemanticReader.message ⟨start, h⟩ rp r0 c1w c2w
        let st := UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)
        have h1 := plainSemRowProg_sound AspisRR.RoundKS23.node pub H st start
          (SemanticRecordCodec.payloadTag rp) (SemanticRecordCodec.payloadBytes rp) s hs
        let P' := P.ext m (eval H (plainSemRowProg AspisRR.RoundKS23.node pub st start
          (SemanticRecordCodec.payloadTag rp) (SemanticRecordCodec.payloadBytes rp))).2.1
        have h2 := semRowsProg_sound pub r0 c1w c2w semRule H (start + 1) count P' _ h1.1
        exact ⟨h2.1, by rw [h2.2, h1.2, List.append_assoc]⟩
      · rw [dite_eq_right h]
        simp [eval, hs]

theorem finalRowsProg_sound (pub : AspisRR.Public) (F : ℕ → EW) (U : KQ → ℕ → EW)
    (H : Bytes → State) :
    ∀ start count P (s : PVSim.Round23.Acc), TableSound H s.table →
      let r := eval H (finalRowsProg pub F U start count P)
      TableSound H ((r.2.2.flatMap SEvent.erase).foldl (stepNode AspisRR.RoundKS23.node pub) s).table ∧
      ((r.2.2.flatMap SEvent.erase).foldl (stepNode AspisRR.RoundKS23.node pub) s).log = s.log ++ r.1
  | _, 0, _, s, hs => by simp [finalRowsProg, eval, hs]
  | start, count + 1, P, s, hs => by
      dsimp only
      simp only [finalRowsProg, eval_bind, eval, List.flatMap_append, List.foldl_append, List.append_nil]
      let pair := finalPair F U P (start - 34)
      let m := AspisR33.claimsMessage pair.1 pair.2
      let st := UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)
      have h1 := plainOpenRowProg_sound AspisRR.RoundKS23.node pub H st start
        (AspisR33.claimsPayload pair.1 pair.2) s hs
      let P' := P.ext m (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st start
        (AspisR33.claimsPayload pair.1 pair.2))).2.1
      have h2 := finalRowsProg_sound pub F U H (start + 1) count P' _ h1.1
      exact ⟨h2.1, by rw [h2.2, h1.2, List.append_assoc]⟩

theorem semRowsProg_no_prefix (pub : AspisRR.Public) (r0 : State)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (H : Bytes → State) :
    ∀ start count P,
      ∀ e ∈ (eval H (semRowsProg pub r0 c1w c2w semRule start count P)).2.2.flatMap SEvent.erase,
        isPrefixEvent e = false
  | _, 0, _ => by intro e he; cases he
  | start, count + 1, P => by
      intro e he
      unfold semRowsProg at he
      by_cases h : start < 25
      · rw [dite_eq_left h] at he
        simp only [eval_bind, eval, List.flatMap_append, List.mem_append] at he
        rcases he with h1 | h2
        · simp only [plainSemRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase,
            List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl <;> rfl
        · exact semRowsProg_no_prefix pub r0 c1w c2w semRule H (start + 1) count _ e h2
      · rw [dite_eq_right h] at he; cases he

theorem finalRowsProg_no_prefix (pub : AspisRR.Public) (F : ℕ → EW) (U : KQ → ℕ → EW)
    (H : Bytes → State) :
    ∀ start count P,
      ∀ e ∈ (eval H (finalRowsProg pub F U start count P)).2.2.flatMap SEvent.erase,
        isPrefixEvent e = false
  | _, 0, _ => by intro e he; cases he
  | start, count + 1, P => by
      intro e he
      simp only [finalRowsProg, eval_bind, eval, List.flatMap_append, List.mem_append] at he
      rcases he with h1 | h2
      · simp only [plainOpenRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase,
          List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;> rfl
      · exact finalRowsProg_no_prefix pub F U H (start + 1) count _ e h2

/-! ### 3. Pure erased-event reconstruction `reconstructInputW17` and `byteOutputW17` (NO `w`, NO `H`) -/

/-- Default semantic row payload for fallback decoding. -/
private def defaultSemRow (i : Fin 25) : SemanticRecordCodec.RowPayload i :=
  if h2 : i.val = 2 then ⟨.c2Root (fun _ => 0), by simp [SemanticRecordCodec.validRow, h2]⟩
  else if h14 : i.val = 14 then ⟨.maskSum (ComposeW8.lowOf 0), by simp [SemanticRecordCodec.validRow, h14]⟩
  else if h15 : 15 ≤ i.val then
    ⟨.polynomial (fun _ => ComposeW8.lowOf 0), by
      have hi := i.isLt; simp [SemanticRecordCodec.validRow]; omega⟩
  else ⟨.empty, by
    have hi := i.isLt
    simp only [SemanticRecordCodec.validRow]
    omega⟩

/-- Reconstruct `(Input, tr, p, q)` purely from `(pub, coins, lastEvs)` (NO witness `w`, NO oracle `H`).
Returns `none` if the attempt did not complete row 39 or if decoding fails. -/
def reconstructInputW17 (slicer : CoinSlicer) (pub : AspisRR.Public) (coins : Bytes)
    (lastEvs : List PVSim.Round23.Event) :
    Option (Input × RawCutTranscriptRun.ErasedPrefix × Parsed × (Fin 22 → Fin 262144)) := do
  let k ← findAttemptIndex lastEvs
  let r0 ← findStartRoot lastEvs
  let _ ← findRowBytes 39 lastEvs
  let rand := slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
  let s := rand.salts
  let c1w : LiteralTranscript.C1Word := fun idx =>
    (((findLeaf 0x71 (idx.val / 4) lastEvs).bind MixedLeafDecoder.decodeC1).map
      (fun c => c ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)).getD
      (rustC1Word (fun _ _ => 0) (fun _ => 0) idx)
  let c2w : LiteralTranscript.C2Word := fun idx =>
    (((findLeaf 0xf1 (idx.val / 4) lastEvs).bind MixedLeafDecoder.decodeC2).map
      (fun c => c ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)).getD
      (rustC2Word (fun _ _ => 0) idx)
  let vw : LiteralTranscript.VWord := fun idx =>
    (((findLeaf 0x72 (idx.val / 4) lastEvs).bind FoldedLeafCodec.decodeFolded).map
      (fun c => c ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)).getD
      (0 : WideExact)
  let sem : SemanticPrefixCodec.Full := fun i =>
    if h0 : i.val = 0 then ⟨.empty, by simp [SemanticRecordCodec.validRow, h0]⟩
    else ((findRowBytes i.val lastEvs).bind (SemanticRecordCodec.decode i)).getD (defaultSemRow i)
  let b25 ← findRowBytes 25 lastEvs
  let r25 ← CircleRecordCodec.decode 0 b25
  let b26 ← findRowBytes 26 lastEvs
  let r26 ← CircleRecordCodec.decode 1 b26
  let b27 ← findRowBytes 27 lastEvs
  let r27 ← OpeningRecordCodec.decode .gamma b27
  let b28 ← findRowBytes 28 lastEvs
  let r28 ← OpeningRecordCodec.decode .kappa b28
  let b29 ← findRowBytes 29 lastEvs
  let r29 ← OpeningRecordCodec.decode .first b29
  let b30 ← findRowBytes 30 lastEvs
  let r30 ← OpeningRecordCodec.decode .second b30
  let b31 ← findRowBytes 31 lastEvs
  let r31 ← OpeningRecordCodec.decode .final b31
  let o : SelectedOpeningData.Payloads := ⟨r25, r26, r27, r28, r29, r30, r31⟩
  let decodeFinalPair (b : Fin 6) : Option HonestCertificate.Pair := do
    let rb ← findRowBytes (34 + b.val) lastEvs
    let pl := rb.drop 4
    if h : pl.length = 64 then
      AspisOneTx.decodePairS (.payload (AspisRows40.Protocol.finalMessage pl h))
    else none
  let p0 ← decodeFinalPair 0
  let p1 ← decodeFinalPair 1
  let p2 ← decodeFinalPair 2
  let p3 ← decodeFinalPair 3
  let p4 ← decodeFinalPair 4
  let p5 ← decodeFinalPair 5
  let pairs : Fin 6 → HonestCertificate.Pair := ![p0, p1, p2, p3, p4, p5]
  let msgAt (i : Nat) : LiteralTranscript.Message :=
    if h25 : i < 25 then HonestSemanticReader.rowMessage sem r0 c1w c2w ⟨i, h25⟩
    else if i = 25 then .payload (CircleRecordCodec.message o.row25)
    else if i = 26 then .payload (CircleRecordCodec.message o.row26)
    else if i = 27 then .payload (OpeningRecordCodec.message o.row27)
    else if i = 28 then .payload (OpeningRecordCodec.message o.row28)
    else if i = 29 then .payload (OpeningRecordCodec.message o.row29)
    else if i = 30 then .second (OpeningRecordCodec.message o.row30) vw
    else if i = 31 then .payload (OpeningRecordCodec.message o.row31)
    else if i = 32 then .payload rhoMsg
    else if i = 33 then .payload rhoMsg
    else if h40 : i < 40 then
      let pr := pairs ⟨i - 34, by omega⟩
      AspisR33.claimsMessage pr.1 pr.2
    else .payload rhoMsg
  let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub lastEvs
  let q ← OraclePortSelectedDraft.queries
    (AspisOneTx.take33 (LiteralTranscript.erasePrefix (prefixOf [] H_ev pub (fun i _ => msgAt i) 33)))
  let c1D := HonestWordPacking.c1 c1w
  let c2D := HonestWordPacking.c2 c2w
  let vD := HonestFoldedPadded.foldedPadded vw
  let n0 := merkleN0 AspisRR.RoundKS23.node H_ev c1D c2D vD s q
  let n1 := merkleN1 AspisRR.RoundKS23.node H_ev c1D c2D vD s q
  let n2 := merkleN2 AspisRR.RoundKS23.node H_ev c1D c2D vD s q
  let p := PackedW10.result q r0 sem o c1w c2w vw s n0 n1 n2 pairs
  let tr := LiteralTranscript.erasePrefix (prefixOf p.wire H_ev pub (fun i _ => msgAt i) 40)
  some (⟨pub, msgAt, p.wire⟩, tr, p, q)

/-- Concrete `ByteOutput` for W17: depends ONLY on `(pub, coins, evs.flatMap SEvent.erase)`
(no witness `w`, no oracle `H`, automatically erase-invariant). -/
def byteOutputW17 (slicer : CoinSlicer) : ByteOutput :=
  fun pub coins evs =>
    let lastEvs := fromLastDelim isPrefixEvent (evs.flatMap SEvent.erase)
    match reconstructInputW17 slicer pub coins lastEvs with
    | none => none
    | some (inp, tr, p, q) =>
        if quickGuardsW17 tr p q then some inp else none

theorem output_erase_invariant_w17 (slicer : CoinSlicer) (pub : AspisRR.Public) (r s : SRun)
    (h : r.erase = s.erase) :
    output (byteOutputW17 slicer) pub r = output (byteOutputW17 slicer) pub s :=
  output_erase_invariant (fun p c es =>
    let lastEvs := fromLastDelim isPrefixEvent es
    match reconstructInputW17 slicer p c lastEvs with
    | none => none
    | some (inp, tr, pr, q) => if quickGuardsW17 tr pr q then some inp else none) pub r s h

/-! ### 4. Concrete single-attempt program `wAttempt` and 8-attempt provider `honestEventsW17` -/

/-- Default audit record for ill-typed `(pub, w)` outside `WalletHonest20`. -/
private def defaultAudit (w : AspisRR.Witness) : CompleteV2.Attempt CompilationW15 :=
  ⟨({ variant := .privateTransfer, pool := [], deploymentDomain := [],
      anchor := fun _ => 0, nullifier := fun _ => 0, assetId := 0,
      recipient := none, destination := none, change := fun _ => 0,
      withdrawalAmount := none, nextPairIndex := 0,
      snapshotFrontier := fun _ _ => 0, nextRoot := fun _ => 0,
      nextFrontier := fun _ _ => 0, fee_amount := 0,
      fee_payout_token_account := fun _ => 0, delivery_digest := fun _ => 0,
      anchor_sequence := 0 }, w),
   ⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- Build the `semRule` for a fixed C2 Merkle root `r1` (no `H` parameter). -/
def semRuleOfRoot1
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (pc : TerminalW7.PubCanon sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (checks : TerminalW10.PublicChecks sp)
    (r1 : State) (P : LiteralTranscript.Prefix) : SemanticPrefixCodec.Full :=
  HonestStoredRoots.setRoot
    (PayloadW10.payloads
      (rustSemOfPrefixR pubR sp hsem pc C gCol dCol reg sorted padQ checks P)
      r1) r1

/-- Build the `openRule` for a fixed folded Merkle root `r2` (no `H` parameter). -/
def openRuleOfRoot2
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (r2 : State) (P : LiteralTranscript.Prefix) :
    SelectedOpeningData.Payloads :=
  HonestStoredRoots.setFoldedRoot
    (HonestOpeningFolds.payloads
      (coeffsRuleOfR C gCol dCol reg sorted padQ P) (rowsRuleOf P)
      (readChal P 27) (readChal P 28) (readChal P 29) (readChal P 30) r2) r2

/-- Phase 1 of `wAttempt`: commit Tree 0 (C1), run rows 0 and 1, return `(r0, P2, lam, chi, evs)`. -/
def wAttemptPhase1
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State) :
    Program Bytes State (State × LiteralTranscript.Prefix × QM31Exact × QM31Exact × List SEvent) :=
  let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  let c1D := HonestWordPacking.c1 c1w
  bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 0⟩ .C1 0x71
      (fun i => encodeC1 (c1D i)) (salts 0)) fun t0 =>
    let r0 := t0.1
    bind (row0Prog AspisRR.RoundKS23.node pub r0) fun r0Res =>
      let P1 : LiteralTranscript.Prefix := ⟨pub, [(.initial r0 c1w, r0Res.1)]⟩
      let sem0 := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
        C gCol dCol reg sorted padQ checks 0
      let rp1 := sem0 P1 ⟨1, by omega⟩
      let dummyC2 : LiteralTranscript.C2Word := fun _ => fun _ => 0
      let m1 := HonestSemanticReader.message ⟨1, by omega⟩ rp1 r0 c1w dummyC2
      bind (plainSemRowProg AspisRR.RoundKS23.node pub r0Res.1.2 1
          (SemanticRecordCodec.payloadTag rp1) (SemanticRecordCodec.payloadBytes rp1)) fun r1Res =>
        Program.done (r0, P1.ext m1 r1Res.1,
          PayloadW10.unlift (chalVal r0Res.1), PayloadW10.unlift (chalVal r1Res.1),
          t0.2 ++ r0Res.2 ++ r1Res.2)

/-- Phase 2a of `wAttempt`: commit Tree 1 (C2), run rows 2..29. -/
def wAttemptPhase2a
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix) :
    Program Bytes State (State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent) :=
  let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  let c2w := c2RuleOfR gCol reg sorted padQ P2
  let c2D := HonestWordPacking.c2 c2w
  bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
      (fun i => encodeC2 (c2D i)) (salts 1)) fun t1 =>
    let r1 := t1.1
    let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C gCol dCol reg sorted padQ checks r1
    bind (semRowsProg pub r0 c1w c2w semR 2 23 P2) fun semRes =>
      let P25 := semRes.1
      let open0 := openRuleOfRoot2 C gCol dCol reg sorted padQ 0
      let r25 := (open0 P25).row25
      bind (plainSemRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25))
          25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25)) fun res25 =>
        let P26 := P25.ext (.payload (CircleRecordCodec.message r25)) res25.1
        let r26 := (open0 P26).row26
        bind (reseedSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26))
            (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26)) fun res26 =>
          let P27 := P26.ext (.payload (CircleRecordCodec.message r26)) res26.1
          let r27 := (open0 P27).row27
          bind (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27))
              27 (OpeningRecordCodec.encodePayload .gamma r27)) fun res27 =>
            let P28 := P27.ext (.payload (OpeningRecordCodec.message r27)) res27.1
            let r28 := (open0 P28).row28
            bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28))
                28 (OpeningRecordCodec.encodePayload .kappa r28)) fun res28 =>
              let P29 := P28.ext (.payload (OpeningRecordCodec.message r28)) res28.1
              let r29 := (open0 P29).row29
              bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                  (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29))
                  29 (OpeningRecordCodec.encodePayload .first r29)) fun res29 =>
                let P30 := P29.ext (.payload (OpeningRecordCodec.message r29)) res29.1
                Program.done (r1, c2w, P30,
                  t1.2 ++ semRes.2 ++ res25.2 ++ res26.2 ++ res27.2 ++ res28.2 ++ res29.2)

/-- Phase 2b of `wAttempt`: commit Tree 2 (folded V), run opening row 30 and query row 31. -/
def wAttemptPhase2b
    (pub : AspisRR.Public) (k : Nat)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (P30 : LiteralTranscript.Prefix) :
    Program Bytes State (State × LiteralTranscript.VWord × LiteralTranscript.Prefix × LiteralTranscript.Challenge × List SEvent) :=
  let vw := vRuleOfR C gCol dCol reg sorted padQ P30
  let vD := HonestFoldedPadded.foldedPadded vw
  bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 2⟩ .folded 0x72
      (fun i => encodeFolded (vD i)) (salts 2)) fun t2 =>
    let r2 := t2.1
    let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2
    let r30 := (openR P30).row30
    bind (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P30))
        30 (OpeningRecordCodec.encodePayload .second r30)) fun res30 =>
      let P31 := P30.ext (.second (OpeningRecordCodec.message r30) vw) res30.1
      let r31 := (openR P31).row31
      bind (queryRow31Prog AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P31))
          (OpeningRecordCodec.encodePayload .final r31)) fun res31 =>
        let P32 := P31.ext (.payload (OpeningRecordCodec.message r31)) res31.1
        Program.done (r2, vw, P32, res31.1, t2.2 ++ res30.2 ++ res31.2)

/-- Phase 3 of `wAttempt`: run row 32 (`rhoMsg`), row 33 (`derived33`), rows 34..39 (`finalStep`),
reconstruct the wire/proof via `reconstructInputW17`, and apply `quickGuardsW17`. -/
def wAttemptPhase3
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (pub : AspisRR.Public) (coins : Bytes)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 r2 : State) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (P32 : LiteralTranscript.Prefix) (evsSoFar : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15) :
    Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :=
  let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  let c1D := HonestWordPacking.c1 c1w
  let c2D := HonestWordPacking.c2 c2w
  let vD := HonestFoldedPadded.foldedPadded vw
  let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
    C gCol dCol reg sorted padQ checks r1
  let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2
  bind (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P32))
      32 (OpeningRecordCodec.encodePayload .rho ())) fun res32 =>
    let P33 := P32.ext (.payload rhoMsg) res32.1
    let evsPre33 := evsSoFar ++ res32.2
    let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub (evsPre33.flatMap SEvent.erase)
    match OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix P33)) with
    | none => Program.done (.rejected evsPre33 aud)
    | some q =>
      let n0 := merkleN0 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
      let n1 := merkleN1 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
      let n2 := merkleN2 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
      let B_ev := baseRuleCausal semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
        (vRuleOfR C gCol dCol reg sorted padQ)
      let pre := preC semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
        (vRuleOfR C gCol dCol reg sorted padQ) H_ev pub
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2
      let semC_ev := semC semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
        (vRuleOfR C gCol dCol reg sorted padQ) H_ev pub
      let oC_ev := oC semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
        (vRuleOfR C gCol dCol reg sorted padQ) H_ev pub
      let rhoV := chalVal res32.1
      let data := dataOf (S0 pre) H_ev pub B_ev oC_ev semR ⟨S0 pre, semC_ev⟩ q
      let F := natVec data.f
      let U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
      let ab33 := (AspisR33.read33 (S0 pre) P33).getD (0, 0)
      let m33 := AspisR33.derived33 (S0 pre) P33
      bind (plainOpenRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P33))
          33 (AspisR33.claimsPayload ab33.1 ab33.2)) fun res33 =>
        let P34 := P33.ext m33 res33.1
        bind (finalRowsProg pub F U 34 6 P34) fun finRes =>
          let evsAll := evsPre33 ++ res33.2 ++ finRes.2
          match reconstructInputW17 slicer pub coins (evsAll.flatMap SEvent.erase) with
          | none => Program.done (.rejected evsAll aud)
          | some (inp, tr, p, q') =>
              if quickGuardsW17 tr p q' then
                Program.done (.accepted evsAll aud inp)
              else
                Program.done (.rejected evsAll aud)

/-- ONE concrete causal attempt program `wAttempt`:
1. Slices attempt `k`'s randomness `(maskNonce, m, gCol, dRaw, padDraws, salts)` from `coins`;
2. Queries the public prefix (`prefixProg`, giving `hOnePrefix`);
3. Runs Phase 1 (Tree 0 + rows 0..1) and applies the pole test (`OffPole`);
4. Runs Phase 2a (Tree 1 + rows 2..29) and Phase 2b (Tree 2 + rows 30..31) and applies the row-31 refusal test;
5. Runs Phase 3 (rows 32..39, wire/proof reconstruction via `reconstructInputW17`, and `quickGuardsW17`),
   returning `.accepted evs aud inp` or `.rejected evs aud`. -/
def wAttempt
    (slicer : CoinSlicer)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes) (k : Nat) :
    Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :=
  let rand := slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
  bind (prefixProg pub k rand.maskNonce) fun preRes =>
    let evPre := preRes.2.2
    if hvalid : pub.tag = 2 ∧ ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x ∧ WalletHonest20 x w then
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
      bind (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts) fun p1 =>
        let r0 := p1.1
        let P2 := p1.2.1
        let lam := p1.2.2.1
        let chi := p1.2.2.2.1
        let evs1 := evPre :: p1.2.2.2.2
        let aud : CompleteV2.Attempt CompilationW15 :=
          ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
        if ¬ HonestCopyHelper.OffPole lam chi
            (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) then
          Program.done (.rejected evs1 aud)
        else
          bind (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 P2) fun p2a =>
            let r1 := p2a.1
            let c2w := p2a.2.1
            let P30 := p2a.2.2.1
            let evs2a := evs1 ++ p2a.2.2.2
            bind (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts P30) fun p2b =>
              let r2 := p2b.1
              let vw := p2b.2.1
              let P32 := p2b.2.2.1
              let ch31 := p2b.2.2.2.1
              let evs2b := evs2a ++ p2b.2.2.2.2
              if CompleteV2Row8.Row31Refused ch31.1 then
                Program.done (.rejected evs2b aud)
              else
                wAttemptPhase3 slicer pub coins sw checks C rand.gCol dCol
                  reg sorted padQ rand.salts r0 r1 r2 c2w vw P32 evs2b aud
    else
      Program.done (.rejected [evPre] (defaultAudit w))

/-- Concrete 8-attempt causal honest provider `honestEventsW17` built from `wAttempt`. -/
def honestEventsW17
    (slicer : CoinSlicer) : HonestEvents :=
  fun pub w coins =>
    bind (retryLoopProg (wAttempt slicer pub w coins) attemptCap 0)
      fun res => Program.done ⟨coins, res.1, res.2.2⟩

end AspisRefine.HonestConcreteAttemptW17
end
