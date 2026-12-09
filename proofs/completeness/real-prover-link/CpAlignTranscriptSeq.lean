import PlatformWord
import CpAlignHelperC2
import CpAlignTranscript

/-!
# CpAlign Stages 8 & 13: Semantic Transcript Sequence Assembly (`CpAlignTranscriptSeq`)

Model-to-model transcript assembly for **Stage 8** (rows 0–1: `lambda`, `chi`) and **Stage 13**
(rows 2–13: C2 root `r1` at row 2, empty rows 3–13, and `later[0..11]`), plus the row-14
stepping lemma parameterized by `maskSum` equality (ready for Stage 14).

Imports only `PlatformWord`, `CpAlignHelperC2`, and `CpAlignTranscript` (no direct `ProverAspis`
code).
-/

set_option autoImplicit false
noncomputable section

namespace CpAlign

open AspisV8R15.ExactTowerBase AspisWideTower
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open AspisR1 hiding childIndex
open AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFinalRowsW5
open AspisRefine.HonestFrontCausalW13 AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestConcreteCompleteW17 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32 AspisRefine.OpeningRustW12
open AspisRefine.HonestOpeningCausalW13 AspisRefine.HonestOpeningCausalW14
open AspisRefine.HonestWordPacking AspisRefine.HonestStoredRoots
open AspisRefine.PayloadW10 AspisRefine.IdentifyW6 AspisRefine.ComposeW8
open AspisRefine.G37 AspisRefine.TraceLink AspisRefine.PublicWitnessW14
open AspisRefine.HonestProviderW15
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick PTOP.ComposeArithmetic23P
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local irreducible] NonVacuityW12.honestTrace honestReg

/-! ## 1. Generic Prefix, State, and Row-Step Bridges -/

theorem stateOf_prefix_succ (H : Bytes → State) (pub : AspisRR.Public)
    (B : HonestTranscriptW5.Step) (n : Nat) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B (n + 1))) =
      (chalAt [] H pub B n).2 := by
  change UnifiedSampler.stateOf SelectedTranscriptParams.params
    (LiteralTranscript.erasePrefix
      ((prefixOf [] H pub B n).ext (msgAt [] H pub B n) (chalAt [] H pub B n))) = _
  rw [LiteralTranscript.erasePrefix_ext, UnifiedSampler.stateOf_ext]

theorem prefixQ_eq_chalAt (H : Bytes → State) (pub : AspisRR.Public)
    (B : HonestTranscriptW5.Step) (n : Nat) (i : Fin 25) (hi : i.val < n) :
    PayloadW10.prefixQ (prefixOf [] H pub B n) i =
      PayloadW10.unlift (chalVal (chalAt [] H pub B i.val)) := by
  unfold PayloadW10.prefixQ
  rw [readChal_prefix [] H pub B n i.val hi]

/-- Row 0 (`lambda`) on any `baseRuleCausal`: PVSim's `Semantic.first` matches `chalAt ... 0`
whenever PVSim's C1 Merkle root equals `r0`. -/
theorem row0_eq_chalAt_0
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (a : Nat) (r : PVSim.Prelude.Ready)
    (hr0 : PVSim.PModel.foldRow pub H ⟨a, r.payload, r.c1Salt⟩ 18 0 = r0) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    (PVSim.Semantic.first pub H a r 18).state = (chalAt [] H pub B 0).2 ∧
    (PVSim.Semantic.first pub H a r 18).value =
      q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 0))) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hmsg0 : msgAt [] H pub B 0 = .initial r0 c1w := by
    simp [msgAt, rowMsg, B, baseRuleCausal, HonestSemanticReader.rowMessage,
      HonestSemanticReader.message]
  have hrep0 : (eval H (row0Prog AspisRR.RoundKS23.node pub r0)).2.1 = chalAt [] H pub B 0 := by
    rw [chalAt, hmsg0, show prefixOf [] H pub B 0 = ⟨pub, []⟩ from rfl]
    exact row0Prog_reply_eq AspisRR.RoundKS23.node pub H r0 c1w
  have hstep := row0_step_eq pub H r0
  dsimp only at hstep
  rw [hrep0] at hstep
  unfold PVSim.Semantic.first PVSim.Semantic.initialState PVSim.PreludeJoin.input
  rw [hr0]
  exact hstep

/-- Plain semantic row `i` (`1 ≤ i < 25`) on any `baseRuleCausal`: given identical input state
and matching `(tag, payload)`, PVSim's `Semantic.step` matches `chalAt ... i`. -/
theorem semRow_step_eq_chalAt
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (i : Nat) (hi1 : 1 ≤ i) (hi25 : i < 25)
    (st : State)
    (hst : st = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) (i - 1)).2)
    (tag : Fin 256) (payload : Bytes)
    (htag : tag = SemanticRecordCodec.payloadTag
      (semRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) i) ⟨i, hi25⟩))
    (hpay : payload = SemanticRecordCodec.payloadBytes
      (semRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) i) ⟨i, hi25⟩)) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    (PVSim.Semantic.step pub H st i tag payload).state = (chalAt [] H pub B i).2 ∧
    (PVSim.Semantic.step pub H st i tag payload).value =
      q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B i))) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  set Pf := prefixOf [] H pub B
  set rp := semRule (Pf i) ⟨i, hi25⟩
  have hst' : st = UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (Pf i)) := by
    have hi_succ : (i - 1) + 1 = i := by omega
    rw [hst, ← stateOf_prefix_succ H pub B (i - 1), hi_succ]
  have hmsg : msgAt [] H pub B i =
      HonestSemanticReader.message ⟨i, hi25⟩ rp r0 c1w (c2Rule (Pf i)) := by
    simp [msgAt, rowMsg, show i ≠ 33 by omega, B, baseRuleCausal, hi25,
      HonestSemanticReader.rowMessage, Pf, rp]
  have herase : LiteralTranscript.erase (msgAt [] H pub B i) =
      .payload (HonestSemanticReader.rowBytes ⟨i, hi25⟩ rp) := by
    rw [hmsg]
    unfold HonestSemanticReader.message
    rw [ite_eq_right (show i ≠ 0 by omega)]
    by_cases h2 : i = 2 <;> simp [h2, LiteralTranscript.erase]
  have hrep : (eval H (plainSemRowProg AspisRR.RoundKS23.node pub st i tag payload)).2.1 =
      chalAt [] H pub B i := by
    rw [hst', htag, hpay]
    have h := plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf i)
      (prefix_statement [] H pub B i) i (by omega) (by omega) (by omega) (by omega)
      (msgAt [] H pub B i) (HonestSemanticReader.rowBytes ⟨i, hi25⟩ rp) herase
      (SemanticRecordCodec.payloadTag rp) (SemanticRecordCodec.payloadBytes rp)
      (semRow_frame_bytes ⟨i, hi25⟩ rp)
    exact h
  have hstep := plainSemRow_step_eq pub H st i (by omega) tag payload
  dsimp only at hstep
  rw [hrep] at hstep
  exact hstep

/-- Exact byte equality between PVSim's `Semantic.wide (q4OfQM31Exact q)` and G32's
`SemanticCoefficientCodec.encodeLow (IdentifyW6.lowOf q)` (32 bytes = 16 B low + 16 zero B). -/
theorem wide_q4OfQM31Exact_eq_encodeLow (q : QM31Exact) :
    PVSim.Semantic.wide (q4OfQM31Exact q) =
      SemanticCoefficientCodec.encodeLow (ComposeW8.lowOf q) := by
  have hraw := rawQ23_eq_encodeQM31 q
  rw [← q4OfQM31Exact_eq_mrep_symm q] at hraw
  rw [← HonestCompactValues.compactLow_pad (ComposeW8.lowOf q)]
  unfold PVSim.Semantic.wide
  congr 1

/-! ## 2. Stage 8: Rows 0 & 1 (`lambda`, `chi`, and `prefixQ (Pf n) 0/1`) -/

/-- **Stage 8 — Row 0 (`lambda`) & Row 1 (`chi`) Equality**:
From Stage 7 (`root0_eq_of_slicerOfPVSim`) and the empty row-1 payload of `semRuleOfRoot1`
(or any `semRule` that is `.empty` at row 1), PVSim's `Semantic.first` and `Semantic.second`
have the EXACT same transcript states and challenges as G32's `chalAt 0` and `chalAt 1`. -/
theorem stage8_row0_row1_eq
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (pub : AspisRR.Public) (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (store : PVSim.Prelude.Store) (coins : Bytes) (k8 : Fin 8)
    (readyRaw : PVSim.Prelude.Ready)
    (hmat : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
      ((rowOf c realModelGuard4).data k8.val).witness
      (runOf k8).1 (runOf k8).2 store).outcome = .Accepted readyRaw)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (hsem1 : ∀ P, (semRule P ⟨1, by omega⟩).val = .empty)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let rand := (slicerOfPVSim H runOf).slice coins k8
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let r0 := AspisRefine.NodeMerkleW14.root0OfN AspisRR.RoundKS23.node H
      (AspisRefine.HonestWordPacking.c1 c1w) rand.salts
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    (PVSim.Semantic.first pub H k8.val readyRaw 18).state = (chalAt [] H pub B 0).2 ∧
    (PVSim.Semantic.first pub H k8.val readyRaw 18).value =
      q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 0))) ∧
    (PVSim.Semantic.second pub H k8.val readyRaw 18).state = (chalAt [] H pub B 1).2 ∧
    (PVSim.Semantic.second pub H k8.val readyRaw 18).value =
      q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 1))) := by
  dsimp only
  set T := NonVacuityW12.honestTrace x w hwh.1
  set rand := (slicerOfPVSim H runOf).slice coins k8
  set C := rustMaskedTrace T rand.m
  set dCol := balancedD rand.dRaw
  set c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  set r0 := AspisRefine.NodeMerkleW14.root0OfN AspisRR.RoundKS23.node H
    (AspisRefine.HonestWordPacking.c1 c1w) rand.salts
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hr0 : PVSim.PModel.foldRow pub H ⟨k8.val, readyRaw.payload, readyRaw.c1Salt⟩ 18 0 = r0 :=
    root0_eq_of_slicerOfPVSim c x w hwh htrace pub H runOf store coins k8 readyRaw hmat
  have h0 := row0_eq_chalAt_0 pub H semRule r0 c1w c2Rule openRule vRule
    k8.val readyRaw hr0
  dsimp only at h0
  have htag1 : (0 : Fin 256) =
      SemanticRecordCodec.payloadTag (semRule (prefixOf [] H pub B 1) ⟨1, by omega⟩) := by
    unfold SemanticRecordCodec.payloadTag
    rw [hsem1]
  have hpay1 : ([] : Bytes) =
      SemanticRecordCodec.payloadBytes (semRule (prefixOf [] H pub B 1) ⟨1, by omega⟩) := by
    unfold SemanticRecordCodec.payloadBytes
    rw [hsem1]
  have h1 := semRow_step_eq_chalAt pub H semRule r0 c1w c2Rule openRule vRule
    1 (by omega) (by omega) (PVSim.Semantic.first pub H k8.val readyRaw 18).state
    h0.1 0 [] htag1 hpay1
  dsimp only at h1
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

/-- `semRuleOfRoot1` always has `.empty` at row 1 and at rows `3..13`, `.c2Root r1` at row 2,
and `.maskSum (lowOf r.maskSum)` at row 14. -/
theorem semRuleOfRoot1_row1
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (pc : TerminalW7.PubCanon sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (checks : TerminalW10.PublicChecks sp)
    (r1 : State) (P : LiteralTranscript.Prefix) :
    (semRuleOfRoot1 pubR sp hsem pc C gCol dCol reg sorted padQ checks r1 P
      ⟨1, by omega⟩).val = .empty := by
  simp [semRuleOfRoot1, HonestStoredRoots.setRoot, PayloadW10.payloads]

theorem semRuleOfRoot1_row2
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (pc : TerminalW7.PubCanon sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (checks : TerminalW10.PublicChecks sp)
    (r1 : State) (P : LiteralTranscript.Prefix) :
    (semRuleOfRoot1 pubR sp hsem pc C gCol dCol reg sorted padQ checks r1 P
      ⟨2, by omega⟩).val = .c2Root r1 := by
  simp [semRuleOfRoot1, HonestStoredRoots.setRoot]

theorem semRuleOfRoot1_empty_3_13
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (pc : TerminalW7.PubCanon sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (checks : TerminalW10.PublicChecks sp)
    (r1 : State) (P : LiteralTranscript.Prefix) (i : Nat) (h3 : 3 ≤ i) (h13 : i ≤ 13) :
    (semRuleOfRoot1 pubR sp hsem pc C gCol dCol reg sorted padQ checks r1 P
      ⟨i, by omega⟩).val = .empty := by
  simp [semRuleOfRoot1, HonestStoredRoots.setRoot, PayloadW10.payloads,
    show i ≠ 2 by omega, show i ≠ 14 by omega, show ¬ (15 ≤ i) by omega]

theorem semRuleOfRoot1_row14
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (pc : TerminalW7.PubCanon sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (checks : TerminalW10.PublicChecks sp)
    (r1 : State) (P : LiteralTranscript.Prefix) :
    (semRuleOfRoot1 pubR sp hsem pc C gCol dCol reg sorted padQ checks r1 P
      ⟨14, by omega⟩).val =
      .maskSum (lowOf (rustSemOfPrefixR pubR sp hsem pc
        C gCol dCol reg sorted padQ checks P).maskSum) := by
  simp [semRuleOfRoot1, HonestStoredRoots.setRoot, PayloadW10.payloads]

/-! ## 3. Stage 13: Rows 2–13 (`r1`, empty rows 3–13, `later[0..11]`, and state entering row 14) -/

/-- Helper relating `PVSim.Semantic.rows` values and states to `PVSim.Semantic.chain`. -/
theorem semantic_rows_state_eq_chain (pub : AspisRR.Public) (H : Bytes → State)
    (p : Nat → Fin 256 × Bytes) (row n : Nat) (s : State) :
    (PVSim.Semantic.rows pub H p row n s).state = PVSim.Semantic.chain pub H p row s n := by
  induction n generalizing row s with
  | zero => rfl
  | succ n ih =>
    unfold PVSim.Semantic.rows
    rw [ih, PVSim.Semantic.chain_shift]

theorem semantic_rows_values_length (pub : AspisRR.Public) (H : Bytes → State)
    (p : Nat → Fin 256 × Bytes) (row n : Nat) (s : State) :
    (PVSim.Semantic.rows pub H p row n s).values.length = n := by
  induction n generalizing row s with
  | zero => rfl
  | succ n ih =>
    unfold PVSim.Semantic.rows
    simp [ih]

theorem semantic_rows_values_getElem? (pub : AspisRR.Public) (H : Bytes → State)
    (p : Nat → Fin 256 × Bytes) (row n : Nat) (s : State) (j : Nat) (hj : j < n) :
    (PVSim.Semantic.rows pub H p row n s).values[j]? =
      some (PVSim.Semantic.step pub H (PVSim.Semantic.chain pub H p row s j) (row + j)
        (p (row + j)).1 (p (row + j)).2).value := by
  induction n generalizing row s j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp [PVSim.Semantic.rows, PVSim.Semantic.chain]
    | succ j =>
      simp only [PVSim.Semantic.rows, List.getElem?_cons_succ]
      rw [ih (row + 1) _ j (by omega), PVSim.Semantic.chain_shift]
      simp only [Nat.add_assoc, Nat.add_comm 1 j]

/-- Generic chain step alignment for rows `start .. start + count - 1` inside `1..24`. -/
theorem semantic_chain_eq_chalAt
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (p : Nat → Fin 256 × Bytes) (start count : Nat) (s : State)
    (hstart : 1 ≤ start) (hhi : start + count ≤ 25)
    (hs : s = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) (start - 1)).2)
    (hp : ∀ j (hj : j < count),
      let r := start + j
      let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
      (p r).1 = SemanticRecordCodec.payloadTag (semRule (prefixOf [] H pub B r) ⟨r, by omega⟩) ∧
      (p r).2 = SemanticRecordCodec.payloadBytes (semRule (prefixOf [] H pub B r) ⟨r, by omega⟩)) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    (∀ m, m ≤ count →
      PVSim.Semantic.chain pub H p start s m = (chalAt [] H pub B (start + m - 1)).2) ∧
    (∀ j, j < count →
      (PVSim.Semantic.step pub H (PVSim.Semantic.chain pub H p start s j) (start + j)
        (p (start + j)).1 (p (start + j)).2).value =
        q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (start + j))))) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hchain : ∀ m, m ≤ count →
      PVSim.Semantic.chain pub H p start s m = (chalAt [] H pub B (start + m - 1)).2 := by
    intro m hm
    induction m with
    | zero => simpa only [PVSim.Semantic.chain, Nat.add_zero] using hs
    | succ m ih =>
      unfold PVSim.Semantic.chain
      have hprev : PVSim.Semantic.chain pub H p start s m =
          (chalAt [] H pub B ((start + m) - 1)).2 := by
        simpa [Nat.add_sub_assoc (by omega : 1 ≤ start)] using ih (by omega)
      have hpm := hp m (by omega)
      have hstep := semRow_step_eq_chalAt pub H semRule r0 c1w c2Rule openRule vRule
        (start + m) (by omega) (by omega)
        (PVSim.Semantic.chain pub H p start s m) hprev
        (p (start + m)).1 (p (start + m)).2 hpm.1 hpm.2
      dsimp only at hstep
      have hidx : start + (m + 1) - 1 = start + m := by omega
      rw [hidx]
      exact hstep.1
  refine ⟨hchain, ?_⟩
  intro j hj
  have hprev : PVSim.Semantic.chain pub H p start s j =
      (chalAt [] H pub B ((start + j) - 1)).2 := by
    simpa [Nat.add_sub_assoc (by omega : 1 ≤ start)] using hchain j (by omega)
  have hpj := hp j hj
  have hstep := semRow_step_eq_chalAt pub H semRule r0 c1w c2Rule openRule vRule
    (start + j) (by omega) (by omega)
    (PVSim.Semantic.chain pub H p start s j) hprev
    (p (start + j)).1 (p (start + j)).2 hpj.1 hpj.2
  exact hstep.2

/-- **Stage 13 — Rows 2–13 Equality (`r1`, empty rows 3–13, `later[0..11]`, and state entering row 14)**:
Combines Stage 8 (`stage8_row0_row1_eq`) and Stage 11 (`root1_eq_of_slicerOfPVSim`) to prove
that for ANY `mask_pv : Q4`, the first 12 steps (`j = 0..11`, rows `2..13`) of PVSim's
`PVSim.Semantic.rows pub H (payloads r1_pv mask_pv) 2 13 (second ...).state` match G32's
`chalAt 2 .. chalAt 13` cell-for-cell, and the transcript state entering row 14 equals
`(chalAt ... 13).2`. -/
theorem stage13_rows2_to_13_eq
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (pub : AspisRR.Public) (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (store : PVSim.Prelude.Store) (coins : Bytes) (k8 : Fin 8)
    (readyRaw : PVSim.Prelude.Ready)
    (hmat : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
      ((rowOf c realModelGuard4).data k8.val).witness
      (runOf k8).1 (runOf k8).2 store).outcome = .Accepted readyRaw)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (hsem1 : ∀ P, (semRule P ⟨1, by omega⟩).val = .empty)
    (hsem2 : ∀ P,
      let T := NonVacuityW12.honestTrace x w hwh.1
      let reg := honestReg x T
      let sorted := ActiveW10.schedRows (reg.map HelperColumnW8.RLink.row)
      let rand := (slicerOfPVSim H runOf).slice coins k8
      let padQ := HonestHelperW2.samplePad rand.padDraws
      let r1 := AspisRefine.NodeMerkleW14.root1OfN AspisRR.RoundKS23.node H
        (AspisRefine.HonestWordPacking.c2 (c2RuleOfR rand.gCol reg sorted padQ P)) rand.salts
      (semRule P ⟨2, by omega⟩).val = .c2Root r1)
    (hsem3_13 : ∀ P (i : Nat) (_ : 3 ≤ i) (_ : i ≤ 13), (semRule P ⟨i, by omega⟩).val = .empty)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (raw hs : List Q4) (mask_pv : Q4)
    (hraw : helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (WR c).pre (WR c).index (WR c).variant
      (PVSim.Semantic.first pub H k8.val readyRaw 18).value
      (PVSim.Semantic.second pub H k8.val readyRaw 18).value = .ok raw)
    (hpad : PVSim.Semantic.applyPadding
      (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (restrictReady21 readyRaw)) raw = .ok hs) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let reg := honestReg x T
    let sorted := ActiveW10.schedRows (reg.map HelperColumnW8.RLink.row)
    let rand := (slicerOfPVSim H runOf).slice coins k8
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let r0 := AspisRefine.NodeMerkleW14.root0OfN AspisRR.RoundKS23.node H
      (AspisRefine.HonestWordPacking.c1 c1w) rand.salts
    let c2Rule := c2RuleOfR rand.gCol reg sorted padQ
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let d2 : PVSim.PModel.Input :=
      ⟨k8.val,
       encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
         (WR c).pre (WR c).index (WR c).variant Native.domain (restrictReady21 readyRaw) hs,
       readyRaw.c2Salt⟩
    let r1_pv := PVSim.PModel.foldRow pub (PVSim.Semantic.c2Hash H) d2 18 0
    let p := PVSim.Semantic.payloads r1_pv mask_pv
    let s2 := (PVSim.Semantic.second pub H k8.val readyRaw 18).state
    r1_pv = AspisRefine.NodeMerkleW14.root1OfN AspisRR.RoundKS23.node H
      (AspisRefine.HonestWordPacking.c2 (c2Rule (prefixOf [] H pub B 2))) rand.salts ∧
    (∀ m, m ≤ 12 → PVSim.Semantic.chain pub H p 2 s2 m = (chalAt [] H pub B (1 + m)).2) ∧
    (∀ j : Fin 12,
      (PVSim.Semantic.rows pub H p 2 13 s2).values[j.val]? =
        some (q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (2 + j.val)))))) := by
  dsimp only
  set T := NonVacuityW12.honestTrace x w hwh.1
  set reg := honestReg x T
  set sorted := ActiveW10.schedRows (reg.map HelperColumnW8.RLink.row)
  set rand := (slicerOfPVSim H runOf).slice coins k8
  set C := rustMaskedTrace T rand.m
  set dCol := balancedD rand.dRaw
  set padQ := HonestHelperW2.samplePad rand.padDraws
  set c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  set r0 := AspisRefine.NodeMerkleW14.root0OfN AspisRR.RoundKS23.node H
    (AspisRefine.HonestWordPacking.c1 c1w) rand.salts
  set c2Rule := c2RuleOfR rand.gCol reg sorted padQ
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  set d2 : PVSim.PModel.Input :=
    ⟨k8.val,
     encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
       (WR c).pre (WR c).index (WR c).variant Native.domain (restrictReady21 readyRaw) hs,
     readyRaw.c2Salt⟩
  set r1_pv := PVSim.PModel.foldRow pub (PVSim.Semantic.c2Hash H) d2 18 0
  set p := PVSim.Semantic.payloads r1_pv mask_pv
  set s2 := (PVSim.Semantic.second pub H k8.val readyRaw 18).state
  have h8 := stage8_row0_row1_eq c x w hwh htrace pub H runOf store coins k8 readyRaw hmat
    semRule hsem1 c2Rule openRule vRule
  dsimp only at h8
  set P2 := prefixOf [] H pub B 2
  set lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
  set chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
  have hP20 : PayloadW10.prefixQ P2 0 = lam :=
    prefixQ_eq_chalAt H pub B 2 0 (by omega)
  have hP21 : PayloadW10.prefixQ P2 1 = chi :=
    prefixQ_eq_chalAt H pub B 2 1 (by omega)
  have hr1 : r1_pv = AspisRefine.NodeMerkleW14.root1OfN AspisRR.RoundKS23.node H
      (AspisRefine.HonestWordPacking.c2 (c2Rule P2)) rand.salts :=
    root1_eq_of_slicerOfPVSim c x w hwh htrace hidx hvar pub H runOf store coins k8 readyRaw hmat
      P2 lam chi hP20 hP21
      (PVSim.Semantic.first pub H k8.val readyRaw 18).value
      (PVSim.Semantic.second pub H k8.val readyRaw 18).value
      h8.2.1.symm h8.2.2.2.symm raw hs hraw hpad
  have hchain := semantic_chain_eq_chalAt pub H semRule r0 c1w c2Rule openRule vRule
    p 2 12 s2 (by omega) (by omega) h8.2.2.1 (by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.add_zero, p, PVSim.Semantic.payloads, ↓reduceIte]
        have h2 := hsem2 P2
        dsimp only at h2
        unfold SemanticRecordCodec.payloadTag SemanticRecordCodec.payloadBytes
        rw [h2]
        exact ⟨rfl, congrArg bytes hr1⟩
      · have h3 : 3 ≤ 2 + j := by omega
        have h13 : 2 + j ≤ 13 := by omega
        simp only [p, PVSim.Semantic.payloads, show 2 + j ≠ 2 by omega,
          show 2 + j ≠ 14 by omega, ↓reduceIte]
        have he := hsem3_13 (prefixOf [] H pub B (2 + j)) (2 + j) h3 h13
        unfold SemanticRecordCodec.payloadTag SemanticRecordCodec.payloadBytes
        rw [he]
        exact ⟨rfl, rfl⟩)
  dsimp only at hchain
  refine ⟨hr1, ?_, ?_⟩
  · intro m hm
    simpa [show 2 + m - 1 = 1 + m by omega] using hchain.1 m hm
  · intro j
    rw [semantic_rows_values_getElem? pub H p 2 13 s2 j.val (by omega)]
    exact congrArg some (hchain.2 j.val j.isLt)

/-- **Row 14 hook (ready for Stage 14)**: once `mask_pv = q4OfQM31Exact r14_g32`, the final
row of `PVSim.Semantic.rows ... 2 13 s2` (row 14, `later[12] = eta`) and its post-state
`sem.state` equal `chalAt [] H pub B 14`. -/
theorem stage14_row14_step_of_mask_eq
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (r1_pv : State) (mask_pv : Q4) (s2 : State)
    (hs13 : PVSim.Semantic.chain pub H (PVSim.Semantic.payloads r1_pv mask_pv) 2 s2 12 =
      (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 13).2)
    (m14 : QM31Exact)
    (hsem14 : (semRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 14)
      ⟨14, by omega⟩).val = .maskSum (ComposeW8.lowOf m14))
    (hmask : mask_pv = q4OfQM31Exact m14) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let p := PVSim.Semantic.payloads r1_pv mask_pv
    (PVSim.Semantic.rows pub H p 2 13 s2).state = (chalAt [] H pub B 14).2 ∧
    (PVSim.Semantic.rows pub H p 2 13 s2).values[12]? =
      some (q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 14)))) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  set p := PVSim.Semantic.payloads r1_pv mask_pv
  have htag14 : (p 14).1 =
      SemanticRecordCodec.payloadTag (semRule (prefixOf [] H pub B 14) ⟨14, by omega⟩) := by
    simp only [p, PVSim.Semantic.payloads, show (14 : Nat) ≠ 2 by omega, ↓reduceIte]
    unfold SemanticRecordCodec.payloadTag
    rw [hsem14]
  have hpay14 : (p 14).2 =
      SemanticRecordCodec.payloadBytes (semRule (prefixOf [] H pub B 14) ⟨14, by omega⟩) := by
    simp only [p, PVSim.Semantic.payloads, show (14 : Nat) ≠ 2 by omega, ↓reduceIte]
    unfold SemanticRecordCodec.payloadBytes
    rw [hsem14, hmask]
    exact wide_q4OfQM31Exact_eq_encodeLow m14
  have hstep := semRow_step_eq_chalAt pub H semRule r0 c1w c2Rule openRule vRule
    14 (by omega) (by omega) (PVSim.Semantic.chain pub H p 2 s2 12) hs13
    (p 14).1 (p 14).2 htag14 hpay14
  dsimp only at hstep
  constructor
  · rw [semantic_rows_state_eq_chain]
    change (PVSim.Semantic.step pub H (PVSim.Semantic.chain pub H p 2 s2 12) 14
      (p 14).1 (p 14).2).state = _
    exact hstep.1
  · rw [semantic_rows_values_getElem? pub H p 2 13 s2 12 (by omega)]
    exact congrArg some hstep.2

end CpAlign
