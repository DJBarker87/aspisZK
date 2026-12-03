import RplPremGrammar
import V1DecodedQueryBounds

/-! Coin-only patch labels and empty-patch-on-failure for `ManySpend.Rpl.provider`.

1. Coin-only labels:
   For a publishing call with attempt index `j : Fin K` (`K = 8`), every patch
   answer (the second component of each of the 120 entries) is a named
   coordinate of `tape j` alone, with NO dependence on the oracle `H`, the
   public statement `x`, or the store `st`:
   - entries `0..114`: `transcriptAnswersX (publicTCReader (tape j).tc)`
   - entries `115..116`: `(tape j).tr` at `(.precommit, 0)` and `(.sourceBinding, 1)`
   - entries `117..119`: `(tape j).tr` at `treeSlot t treeHeightX 0` (`t : Fin 3`)
   What DOES depend on `H`: the patch addresses (first components) and the
   choice of attempt index `j` (via `dig = H x.pubBytes` and `callDraw`).
   Corollary: every patch answer a call can publish lies in
   `allAttemptLabels tape` (length `8 * 120 = 960`).

2. No patch on a failed call:
   When `callDraw` returns `.inl _` (terminal error) or `.inr none`
   (refusal / exhaustion), `outputReads62` is `[]`, the reply is `none`, and
   the output patch is `[]`.
-/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.Labels
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl
open ManySpend.RplPrem ManySpend.RplPrem.Grammar
open PTOP.AspisPrivacyCertificate62
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

section Definitions

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)

/-- Coin-only label list for attempt `j` of a call's simulator tape:
115 transcript answers + 2 head answers + 3 root answers.
Does not mention the oracle `H`, the public statement `x`, or the store. -/
def attemptLabels
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) : List State :=
  let tc := publicTCReader (tape j).tc
  let tr := finiteReader (publicTRPositions (decodePublic40 tc).queries) (tape j).tr
  transcriptAnswersX tc ++
    [tr .precommit 0, tr .sourceBinding 1] ++
    (List.finRange 3).map (fun t =>
      let root := treeSlot t treeHeightX 0
      tr root.1 root.2)

/-- Coin-only list of all `K = 8` attempts' labels for a call's tape. -/
def allAttemptLabels
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    List State :=
  (List.finRange PTOP.CallLawPivot.K).flatMap
    (attemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape)

theorem attemptLabels_length
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) :
    (attemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape j).length = 120 := by
  simp [attemptLabels, transcriptAnswersX]

theorem allAttemptLabels_length
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape).length = 8 * 120 := by
  unfold allAttemptLabels
  rw [flatMap_const_lengthX _ _ 120 (attemptLabels_length pivot g base words layout tower ext terminal queryPoint foldPoint tape)]
  simp [PTOP.CallLawPivot.K]

theorem mem_allAttemptLabels
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) {s : State}
    (hs : s ∈ attemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape j) :
    s ∈ allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape :=
  List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hs⟩

end Definitions

/-! ### 1. Transcript answers and readTasks slot preservation -/

private def idxList115 : List Nat :=
  [0] ++
  (List.range 27).flatMap (fun r => [1+3*r, 2+3*r, 3+3*r]) ++
  [82] ++
  (List.range' 27 4).flatMap (fun r => [3*r+2, 3*r+3, 3*r+4]) ++
  [95] ++
  (List.range 8).flatMap (fun i => [96+2*i, 97+2*i]) ++
  [112, 113, 114]

private theorem idxList115_eq_range : idxList115 = List.range 115 := by decide

private theorem transcriptLogX_snd (x : AspisRR.Public) (p : PVSim.Causal.Publication)
    (tc : Reader40) :
    (transcriptLogX x p tc).map Prod.snd = transcriptAnswersX tc := by
  let g : GamePublication := ⟨p, transcriptAnswersX tc⟩
  have h1 : (transcriptLogX x p tc).map Prod.snd = idxList115.map g.answer10 := by
    simp only [transcriptLogX, transcriptReads10, List.map_append, List.map_cons, List.map_nil,
      List.map_flatMap, List.map_map, Function.comp_def,
      Row4.reads, Block5.reads, Pair5.reads, QueryReceipt5.reads,
      semanticRow10, openingRow10, scanner10, scannerPair10, rhoRow10, idxList115]
    rfl
  rw [h1, idxList115_eq_range]
  apply List.ext_getElem
  · simp [transcriptAnswersX]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hlen : (transcriptAnswersX tc).length = 115 := by simp [transcriptAnswersX]
    have hi : i < (transcriptAnswersX tc).length := by omega
    simp only [g, GamePublication.answer10, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem readTasks_bind_preserves_slots {R : Type} (tasks : List Task) (S : List Slot)
    (hs : ∀ t ∈ tasks, t.target ∉ S) (next : TreeReader → Program Bytes State R)
    (P : R → Prop) (tr : TreeReader)
    (hnext : ∀ tr', (∀ s ∈ S, tr' s.1 s.2 = tr s.1 s.2) →
      ∀ r, AspisRR.RealDelivered.returns (next tr') r → P r)
    (r : R) (hr : AspisRR.RealDelivered.returns ((readTasks tasks tr).bind next) r) : P r := by
  induction tasks generalizing tr with
  | nil => exact hnext tr (fun _ _ => rfl) r hr
  | cons task rest ih =>
    obtain ⟨ans, hans⟩ := hr
    have hrest : ∀ t ∈ rest, t.target ∉ S := fun t ht => hs t (List.mem_cons_of_mem task ht)
    have htask : task.target ∉ S := hs task (List.mem_cons_self)
    refine ih hrest (setLabel tr task.target ans) (fun tr' htr' r' hr' => ?_) hans
    refine hnext tr' (fun s hsS => ?_) r' hr'
    rw [htr' s hsS]
    simp only [setLabel]
    have hne : (s.1, s.2) ≠ task.target := fun heq => htask (heq ▸ hsS)
    simp [hne]

private theorem offset_mono : ∀ {a b : Nat}, a ≤ b → PModel.offset 18 a ≤ PModel.offset 18 b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

private theorem offset_add_lt (l pos : Nat) (hl : l < 18) (hpos : pos < 2 ^ (18 - l)) :
    PModel.offset 18 l + pos < PModel.offset 18 18 := by
  have h1 : PModel.offset 18 l + pos < PModel.offset 18 (l + 1) := by
    simpa [PModel.offset, PModel.width] using Nat.add_lt_add_left hpos (PModel.offset 18 l)
  exact lt_of_lt_of_le h1 (offset_mono hl)

private theorem offset_18_18_eq : PModel.offset 18 18 = 524286 := by decide

private theorem treeSlot_ne_precommit (u : Fin 3) (l pos : Nat) :
    treeSlot u l pos ≠ (.precommit, 0) := by
  fin_cases u <;> simp [treeSlot, rootValueSlots]

private theorem treeSlot_ne_sourceBinding (u : Fin 3) (l pos : Nat) :
    treeSlot u l pos ≠ (.sourceBinding, 1) := by
  fin_cases u <;> simp [treeSlot, rootValueSlots]

private theorem treeSlot_lt_ne_root (u t : Fin 3) (l pos : Nat)
    (hl : l < 18) (hpos : pos < 2 ^ (18 - l)) :
    treeSlot u l pos ≠ treeSlot t treeHeightX 0 := by
  have hlt := offset_add_lt l pos hl hpos
  have h18 := offset_18_18_eq
  fin_cases u <;> fin_cases t <;>
    simp [treeSlot, rootValueSlots, treeHeightX] <;> omega

private theorem treeTasks_target_not_mem (pub : PVSim.Causal.Publication)
    (hpos : ∀ q ∈ pub.openings, q.c1.position < 2^18 ∧ q.c2.position < 2^18 ∧ q.folded.position < 2^18) :
    ∀ task ∈ treeTasks pub,
      task.target ∉ [(.precommit, 0), (.sourceBinding, 1),
        treeSlot 0 treeHeightX 0, treeSlot 1 treeHeightX 0, treeSlot 2 treeHeightX 0] := by
  intro task htask
  simp only [treeTasks, leafTasks, levelTasks, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at htask
  rcases htask with ⟨q, hq, t, _, htask⟩ | ⟨l, hl, q, hq, t, _, htask⟩
  · subst htask
    have hqp : (opening q t).position < 2^18 := by
      rcases hpos q hq with ⟨h1, h2, h3⟩
      fin_cases t <;> simp [opening] <;> assumption
    simp only [Task.target, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or]
    exact ⟨treeSlot_ne_precommit t 0 _,
           treeSlot_ne_sourceBinding t 0 _,
           treeSlot_lt_ne_root t 0 0 _ (by decide) hqp,
           treeSlot_lt_ne_root t 1 0 _ (by decide) hqp,
           treeSlot_lt_ne_root t 2 0 _ (by decide) hqp⟩
  · subst htask
    have hqp : (opening q t).position < 2^18 := by
      rcases hpos q hq with ⟨h1, h2, h3⟩
      fin_cases t <;> simp [opening] <;> assumption
    have hl18 : l + 1 < 18 := by
      have : treeHeightX = 18 := rfl
      omega
    have hdiv : (opening q t).position / 2 ^ (l + 1) < 2 ^ (18 - (l + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc (opening q t).position < 2 ^ 18 := hqp
        _ = 2 ^ (18 - (l + 1)) * 2 ^ (l + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
    simp only [Task.target, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or]
    exact ⟨treeSlot_ne_precommit t (l+1) _,
           treeSlot_ne_sourceBinding t (l+1) _,
           treeSlot_lt_ne_root t 0 (l+1) _ hl18 hdiv,
           treeSlot_lt_ne_root t 1 (l+1) _ hl18 hdiv,
           treeSlot_lt_ne_root t 2 (l+1) _ hl18 hdiv⟩

/-! ### 2. Query position bounds from `callDraw` -/

section ProviderLemmas
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] callDraw callStore tapeExpect simLaw
attribute [local irreducible] publicTRPositions finiteReader publicTCReader

private theorem attemptDraw_opening_positions_lt (v : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id k seed = .inr (some (pub, replay))) :
    ∀ q ∈ pub.openings, q.c1.position < 2^18 ∧ q.c2.position < 2^18 ∧ q.folded.position < 2^18 := by
  unfold attemptDraw at h
  obtain ⟨_, fields, he⟩ := SimFresh.render_published _ _ _ _ _ _ _ (pub, replay) h
  have hp := congrArg Prod.fst he
  dsimp only at hp
  intro q hq
  rw [hp] at hq
  simp only [publicPublication, publicPublish, pubOf50, openingsOf50] at hq
  obtain ⟨idx, hidx⟩ := List.mem_ofFn.mp hq
  rw [← hidx]
  have hqb := decoded_query_bounds (publicTCReader seed.tc) idx.val
  refine ⟨hqb, hqb, ?_⟩
  exact lt_of_le_of_lt (Nat.div_le_self _ 4) hqb

private theorem callDraw_opening_positions_lt (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    ∀ q ∈ pub.openings, q.c1.position < 2^18 ∧ q.c2.position < 2^18 ∧ q.folded.position < 2^18 := by
  unfold callDraw callOutcome at h
  cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some r =>
    obtain ⟨i, out⟩ := r
    rw [ho] at h
    have hstep := SimFresh.runRetry_at _ _ _ _ _ i out ho
    rw [Nat.zero_add] at hstep
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr op =>
      cases op with
      | none => simp [modelOutput31] at h
      | some o =>
        obtain ⟨p, log⟩ := o
        simp only [modelOutput31, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hij, hpub, _⟩ := h
        subst j pub
        exact attemptDraw_opening_positions_lt pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig i.val (tape i) p log hstep

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

/-! ### 3. Main theorems: coin-only labels on publication, empty patch on failure -/

private theorem headReadsX_snd (x : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (tr : TreeReader) :
    (headReadsX x variant pv nonce tr).map Prod.snd = [tr .precommit 0, tr .sourceBinding 1] := rfl

private theorem topPatches_snd (tr : TreeReader) :
    (topPatches tr).map Prod.snd =
      (List.finRange 3).map (fun t => let root := treeSlot t treeHeightX 0; tr root.1 root.2) := rfl

theorem adapter_publish_labels (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (hobs : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape = .inr (some (j, pub, replay)))
    (result : (Reply Wire × Patch Bytes State) × WalletStore)
    (hret : AspisRR.RealDelivered.returns
      (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) result) :
    result.1.1.isSome = true ∧
    result.1.2.map Prod.snd =
      attemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape j := by
  unfold adapterProgram at hret
  dsimp only at hret
  rw [hobs] at hret
  have hpos := callDraw_opening_positions_lt pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig tape j pub replay hobs
  refine readTasks_bind_preserves_slots (treeTasks pub)
    [(.precommit, 0), (.sourceBinding, 1), treeSlot 0 treeHeightX 0, treeSlot 1 treeHeightX 0, treeSlot 2 treeHeightX 0]
    (treeTasks_target_not_mem pub hpos) _
    (fun r => r.1.1.isSome = true ∧ r.1.2.map Prod.snd =
      attemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape j)
    _ (fun tr' htr' r hr => ?_) result hret
  cases hr
  constructor
  · rfl
  · change (transcriptLogX x (replacePublication tr' pub) (publicTCReader (tape j).tc) ++
      headReadsX x (adapterView variant available x st).variant dig (publicCoins pc j.val).1 tr' ++
      topPatches tr').map Prod.snd =
      attemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape j
    rw [List.map_append, List.map_append, transcriptLogX_snd, headReadsX_snd, topPatches_snd]
    have hpre : tr' .precommit 0 = (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr) .precommit 0 :=
      htr' (.precommit, 0) (by simp)
    have hsb : tr' .sourceBinding 1 = (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr) .sourceBinding 1 :=
      htr' (.sourceBinding, 1) (by simp)
    have hroot : ∀ t : Fin 3,
        tr' (treeSlot t treeHeightX 0).1 (treeSlot t treeHeightX 0).2 =
        (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr)
          (treeSlot t treeHeightX 0).1 (treeSlot t treeHeightX 0).2 := by
      intro t
      fin_cases t
      · exact htr' (treeSlot 0 treeHeightX 0) (by simp)
      · exact htr' (treeSlot 1 treeHeightX 0) (by simp)
      · exact htr' (treeSlot 2 treeHeightX 0) (by simp)
    unfold attemptLabels
    dsimp only
    rw [hpre, hsb]
    congr 1
    apply List.map_congr_left
    intro t _
    exact hroot t

theorem adapter_failed_empty_patch (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (hfail : ∀ j pub replay, callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape ≠ .inr (some (j, pub, replay)))
    (result : (Reply Wire × Patch Bytes State) × WalletStore)
    (hret : AspisRR.RealDelivered.returns
      (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) result) :
    result.1.1 = none ∧ result.1.2 = [] := by
  unfold adapterProgram at hret
  dsimp only at hret
  split at hret
  · rename_i j pub replay heq
    exact False.elim (hfail j pub replay heq)
  · rename_i hobs
    cases hret
    simp only [adapterResult]
    cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape with
    | inl tag => simp [wireReply, outputReads62]
    | inr op =>
      cases op with
      | none => simp [wireReply, outputReads62]
      | some z => exact False.elim (hobs z.1 z.2.1 z.2.2 ho)

private theorem allOut_iff_returns {Q A R : Type} (P : R → Prop) (p : Program Q A R) :
    AllOut P p ↔ ∀ r, AspisRR.RealDelivered.returns p r → P r := by
  induction p with
  | done r =>
    constructor
    · intro h r' hr'; cases hr'; exact h
    · intro h; exact h r rfl
  | ask q k ih =>
    constructor
    · intro h r hr; obtain ⟨a, ha⟩ := hr; exact (ih a).mp (h a) r ha
    · intro h a; exact (ih a).mpr (fun r hr => h r ⟨a, hr⟩)

/-- For `ManySpend.Rpl.provider`, every publishing call with attempt index `j`
has patch answers equal to `attemptLabels m.2 j` (a function of the call's
simulator tape alone, not mentioning `H`, `x`, or the store). -/
theorem provider_publish_labels (exposed : Wire → List Bytes)
    (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public)
    (m : SS pivot g base words layout tower ext terminal queryPoint foldPoint)
    (ss : WalletStore)
    (cc : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    AllOut (fun w : (Reply Wire × Patch Bytes State) × WalletStore =>
      ∀ pub, w.1.1 = some pub →
        ∃ j : Fin PTOP.CallLawPivot.K,
          w.1.2.map Prod.snd =
            attemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint m.2 j)
      ((RP exposed).simulateP.code i c r x m ss cc) := by
  intro dig
  rw [allOut_iff_returns]
  intro w hw pub hpub
  cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x ss) m.1 dig id m.2 with
  | inl tag =>
    have hfail := (adapter_failed_empty_patch pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available x ss m.1 m.2 dig
      (fun j p l h => by rw [ho] at h; cases h) w hw).1
    rw [hfail] at hpub; cases hpub
  | inr op =>
    cases op with
    | none =>
      have hfail := (adapter_failed_empty_patch pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x ss m.1 m.2 dig
        (fun j p l h => by rw [ho] at h; cases h) w hw).1
      rw [hfail] at hpub; cases hpub
    | some z =>
      exact ⟨z.1, (adapter_publish_labels pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x ss m.1 m.2 dig z.1 z.2.1 z.2.2 ho w hw).2⟩

/-- Corollary: the set of all patch answers `ManySpend.Rpl.provider` can publish
in a call is contained in the coin-only list `allAttemptLabels m.2` of length `8 * 120`. -/
theorem provider_publish_labels_coin_only (exposed : Wire → List Bytes)
    (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public)
    (m : SS pivot g base words layout tower ext terminal queryPoint foldPoint)
    (ss : WalletStore)
    (cc : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    AllOut (fun w : (Reply Wire × Patch Bytes State) × WalletStore =>
      ∀ pub, w.1.1 = some pub →
        ∀ qa ∈ w.1.2, qa.2 ∈
          allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint m.2)
      ((RP exposed).simulateP.code i c r x m ss cc) := by
  intro dig
  rw [allOut_iff_returns]
  intro w hw pub hpub qa hqa
  have hall := (allOut_iff_returns _ _).mp
    (provider_publish_labels pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      i c r x m ss cc dig) w hw pub hpub
  obtain ⟨j, hj⟩ := hall
  apply mem_allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint m.2 j
  rw [← hj]
  exact List.mem_map.mpr ⟨qa, hqa, rfl⟩

/-- No patch on a failed call (refusal, terminal error, or exhaustion) for
`ManySpend.Rpl.provider`, in the provider's own `simulateP.code` terms. -/
theorem provider_failed_empty_patch (exposed : Wire → List Bytes)
    (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public)
    (m : SS pivot g base words layout tower ext terminal queryPoint foldPoint)
    (ss : WalletStore)
    (cc : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    AllOut (fun w : (Reply Wire × Patch Bytes State) × WalletStore =>
      w.1.1 = none → w.1.2 = [])
      ((RP exposed).simulateP.code i c r x m ss cc) := by
  intro dig
  rw [allOut_iff_returns]
  intro w hw hnone
  cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x ss) m.1 dig id m.2 with
  | inl tag =>
    exact (adapter_failed_empty_patch pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available x ss m.1 m.2 dig
      (fun j p l h => by rw [ho] at h; cases h) w hw).2
  | inr op =>
    cases op with
    | none =>
      exact (adapter_failed_empty_patch pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x ss m.1 m.2 dig
        (fun j p l h => by rw [ho] at h; cases h) w hw).2
    | some z =>
      have hsome := (adapter_publish_labels pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x ss m.1 m.2 dig z.1 z.2.1 z.2.2 ho w hw).1
      rw [hnone] at hsome; cases hsome

end ProviderLemmas
end ManySpend.RplPrem.Labels
end

#print axioms ManySpend.RplPrem.Labels.attemptLabels_length
#print axioms ManySpend.RplPrem.Labels.allAttemptLabels_length
#print axioms ManySpend.RplPrem.Labels.provider_publish_labels
#print axioms ManySpend.RplPrem.Labels.provider_publish_labels_coin_only
#print axioms ManySpend.RplPrem.Labels.provider_failed_empty_patch
