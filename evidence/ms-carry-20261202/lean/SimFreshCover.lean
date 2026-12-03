import PublicCallSampler
import V1ReplayFootprint
import AspisPrivacyCertificate56aP
import AspisPrivacyCertificate62b

/-! Public replay COVER (item 1 of the 1 December continuation, simFresh).

Every entry of the replay list released by the public simulator carries, at one
of seven FIXED byte windows of its address, either the attempt's nonce (two
nonce windows: the precommit and attempt-binding frames) or a value that is a
coordinate of that attempt's own seed (five coordinate windows):
a transcript-challenge coordinate `seed.tc c` or a tree coordinate `seed.tr c`.

Two conditions are proved here, not assumed:
(i)  `transcript_tc`: all 115 transcript coordinates are transcript-challenge
     positions, so the public reader returns the seed coordinate there;
(ii) `published_accepted` / `scanner_accepted`: an attempt that publishes has
     passed the `queryAccepted` gate, whose scan is the replay's scanner scan;
     hence the rho row starts from an earlier answer, never from `zero`.
Nothing here is a probability statement. -/
noncomputable section
open Classical
namespace ManySpend.SimFresh
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Repaired AspisRR.Fixed
open ManySpend.PublicSampler
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### Windows -/

/-- The two nonce windows (precommit, attempt binding); `P` is the public length. -/
def nonceWin (P : Nat) (a : Bytes) : List State :=
  [stateAt56 a (precommitNonceOff56 P), stateAt56 a bindingNonceOff56]

/-- The five coordinate windows: running state (offset 0), parent left child,
last 32 bytes (leaf salt), semantic-start root, opening-start state. -/
def coordWin (P : Nat) (a : Bytes) : List State :=
  [stateAt56 a 0, stateAt56 a parentLeftOff56, stateAt56 a (a.length - 32),
   stateAt56 a (semanticRootOff56 P), stateAt56 a openingStateOff56]

theorem nonceWin_length (P : Nat) (a : Bytes) : (nonceWin P a).length = 2 := rfl
theorem coordWin_length (P : Nat) (a : Bytes) : (coordWin P a).length = 5 := rfl

/-- An address is covered by the nonce `n` and the value set `V`. -/
def Covered (P : Nat) (n : State) (V : State → Prop) (a : Bytes) : Prop :=
  (∃ w ∈ nonceWin P a, w = n) ∨ (∃ w ∈ coordWin P a, V w)

theorem cov_zero {P : Nat} {n : State} {V : State → Prop} (a : Bytes) (h : V (stateAt56 a 0)) :
    Covered P n V a := Or.inr ⟨_, by simp [coordWin], h⟩
theorem cov_left {P : Nat} {n : State} {V : State → Prop} (a : Bytes)
    (h : V (stateAt56 a parentLeftOff56)) : Covered P n V a := Or.inr ⟨_, by simp [coordWin], h⟩
theorem cov_tail {P : Nat} {n : State} {V : State → Prop} (a : Bytes)
    (h : V (stateAt56 a (a.length - 32))) : Covered P n V a := Or.inr ⟨_, by simp [coordWin], h⟩
theorem cov_root {P : Nat} {n : State} {V : State → Prop} (a : Bytes)
    (h : V (stateAt56 a (semanticRootOff56 P))) : Covered P n V a := Or.inr ⟨_, by simp [coordWin], h⟩
theorem cov_open {P : Nat} {n : State} {V : State → Prop} (a : Bytes)
    (h : V (stateAt56 a openingStateOff56)) : Covered P n V a := Or.inr ⟨_, by simp [coordWin], h⟩
theorem cov_pre {P : Nat} {n : State} {V : State → Prop} (a : Bytes)
    (h : stateAt56 a (precommitNonceOff56 P) = n) : Covered P n V a := Or.inl ⟨_, by simp [nonceWin], h⟩
theorem cov_bind {P : Nat} {n : State} {V : State → Prop} (a : Bytes)
    (h : stateAt56 a bindingNonceOff56 = n) : Covered P n V a := Or.inl ⟨_, by simp [nonceWin], h⟩

theorem leaf_tail (tag : Fin 256) (p : Bytes) (salt : State) :
    stateAt56 (saltedLeafAddress tag p salt) ((saltedLeafAddress tag p salt).length - 32) = salt := by
  rw [leaf_eq56]
  have e : (([0x10, tag] ++ p) ++ bytes salt ++ ([] : Bytes)).length - 32 = ([0x10, tag] ++ p).length := by
    simp only [List.length_append, bytes_length, List.length_nil]
    omega
  rw [e]
  exact stateAt_embed56 _ _ _

theorem open_absorb_read (s : State) (r : Nat) (p : Bytes) :
    stateAt56 (OpeningFrame5.absorb s r p).address 0 = s := by
  simp only [OpeningFrame5.address, List.append_assoc]
  exact state_first56 _ _

/-! ### Condition (i): the 115 transcript coordinates are TC positions -/

theorem transcript_tc (i : Nat) (hi : i < 115) : tcIndex33 (transcriptCoordinateX i) := by
  interval_cases i <;>
    simp [transcriptCoordinateX, tcIndex33, site33, prefixSite33, openingSite33, posPrefix40,
      A40_eq, B40_eq, treeSite33, saltSite33]

theorem transcript_mem (i : Nat) (hi : i < 115) : transcriptCoordinateX i ∈ replayTCPositions := by
  unfold replayTCPositions replayTCReads
  refine Finset.mem_filter.mpr ⟨?_, transcript_tc i hi⟩
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)

theorem answer_eq (p : Publication) (tc : Reader40) (i : Nat) (hi : i < 115) :
    (⟨p, transcriptAnswersX tc⟩ : GamePublication).answer10 i =
      tc (transcriptCoordinateX i).1 (transcriptCoordinateX i).2 := by
  simp [GamePublication.answer10, transcriptAnswersX, List.getElem?_map, List.getElem?_range, hi]

theorem answer_coord (p : Publication) (t : ReplayTC → State) (i : Nat) (hi : i < 115) :
    ∃ c : ReplayTC, t c =
      (⟨p, transcriptAnswersX (publicTCReader t)⟩ : GamePublication).answer10 i := by
  refine ⟨⟨transcriptCoordinateX i, transcript_mem i hi⟩, ?_⟩
  rw [answer_eq p _ i hi]
  simp only [publicTCReader, Prod.mk.eta, dif_pos (transcript_mem i hi)]

/-! ### Condition (ii): a published attempt's scan was accepted -/

theorem scanPairs5_congr : ∀ (ps ps' : List Pair5),
    ps.map (fun p => (p.squeezed, p.advanced)) = ps'.map (fun p => (p.squeezed, p.advanced)) →
    ∀ (qs : List Nat) (last : State), scanPairs5 ps qs last = scanPairs5 ps' qs last := by
  intro ps
  induction ps with
  | nil =>
    intro ps' h qs last
    cases ps' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons p ps ih =>
    intro ps' h qs last
    cases ps' with
    | nil => simp at h
    | cons p' ps' =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [scanPairs5, h1, h2, ih ps' h3]

theorem scan_state : ∀ (ps : List Pair5) (qs : List Nat) (last : State) (ps' : List Nat) (s : State),
    scanPairs5 ps qs last = .accepted ps' s → s = last ∨ ∃ p ∈ ps, s = p.advanced := by
  intro ps
  induction ps with
  | nil =>
    intro qs last ps' s h
    simp only [scanPairs5] at h
    split_ifs at h
    · cases h; exact Or.inl rfl
  | cons p ps ih =>
    intro qs last ps' s h
    simp only [scanPairs5] at h
    split_ifs at h
    · cases h; exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
    · rcases ih _ _ _ _ h with e | ⟨q, hq, e⟩
      · exact Or.inr ⟨p, List.mem_cons_self, e⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem scanner_outcome (p : Publication) (tc : Reader40) :
    (scanner10 ⟨p, transcriptAnswersX tc⟩).outcome = queryOut40 tc := by
  unfold QueryReceipt5.outcome scanner10 queryOut40
  have h95 : (⟨p, transcriptAnswersX tc⟩ : GamePublication).answer10 95 = tc .opening (B40+12) := by
    rw [answer_eq p tc 95 (by omega)]
    simp [transcriptCoordinateX]
  simp only [h95]
  apply scanPairs5_congr
  simp only [List.map_map, pairs40]
  apply List.map_congr_left
  intro b hb
  have hb8 : b < 8 := List.mem_range.mp hb
  simp only [Function.comp_apply, scannerPair10, Prod.mk.injEq]
  rw [answer_eq p tc _ (by omega), answer_eq p tc _ (by omega)]
  interval_cases b <;> simp [transcriptCoordinateX]

/-- The gate tested before publication: the published value exists only when
`queryAccepted` holds at the received challenge. -/
theorem render_published {PC C Y R Pi : Type} (e : Environment32 PC) (gs : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R) (sampled : Option (Option Y)) (w : Pi)
    (h : render32 e gs publish pc c r sampled = .inr (some w)) :
    gs.queryAccepted c = true ∧ ∃ y, w = publish y r := by
  unfold render32 at h
  cases hp : e.prelude pc with
  | some t => simp [hp] at h
  | none =>
    simp only [hp, Option.elim] at h
    cases sampled with
    | none => simp at h
    | some y =>
      simp only [Option.elim] at h
      cases hl : lateControl32 e gs pc c with
      | some o =>
        rw [hl] at h
        simp only [Option.getD_some] at h
        subst h
        unfold lateControl32 at hl
        split_ifs at hl <;> simp at hl
      | none =>
        rw [hl] at h
        simp only [Option.getD_none] at h
        constructor
        · by_contra hq
          unfold lateControl32 at hl
          split_ifs at hl <;> simp_all
        · cases y with
          | none => simp at h
          | some v =>
            simp only [Option.elim, Sum.inr.injEq, Option.some.injEq] at h
            exact ⟨v, h.symm⟩

theorem accepted_some (tc : Reader40) (h : accepted40 tc = true) :
    ∃ ps s, queryOut40 tc = .accepted ps s := by
  unfold accepted40 at h
  cases hq : queryOut40 tc with
  | accepted ps s => exact ⟨ps, s, rfl⟩
  | exhausted ps => rw [hq] at h; simp at h

/-! ### Transcript cover -/

theorem transcript_cover (x : AspisRR.Public) (gp : GamePublication) (n : State) (V : State → Prop)
    (hans : ∀ i < 115, V (gp.answer10 i)) (hroot : V gp.pub.roots.1)
    (hacc : ∃ ps s, (scanner10 gp).outcome = .accepted ps s) :
    ∀ z ∈ transcriptReads10 x gp, Covered x.pubBytes.length n V z.1 := by
  intro z hz
  unfold transcriptReads10 at hz
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range,
    List.mem_range'] at hz
  rcases hz with ((((hz | ⟨r, hr, hz⟩) | hz) | ⟨r, hr, hz⟩) | hz) | hz
  · subst hz
    apply cov_root
    simp only [AspisRR.Repaired.frameAddress]
    rw [semantic_root_read56]
    exact hroot
  · simp only [semanticRow10, Row4.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with hz | hz | hz <;> subst hz <;> apply cov_zero <;> simp only [AspisRR.Repaired.frameAddress]
    · rw [semantic_state_read56]; exact hans _ (by omega)
    · rw [squeeze_state_read56]; exact hans _ (by omega)
    · rw [advance_state_read56]; exact hans _ (by omega)
  · subst hz
    apply cov_open
    rw [opening_start_read56]
    exact hans _ (by omega)
  · simp only [openingRow10, Block5.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with hz | hz | hz <;> subst hz <;> apply cov_zero
    · rw [open_absorb_read]
      split_ifs
      · exact hans _ (by omega)
      · exact hans _ (by omega)
    · rw [source_squeeze_state_read56]; exact hans _ (by omega)
    · rw [source_advance_state_read56]; exact hans _ (by omega)
  · simp only [scanner10, QueryReceipt5.reads, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.mem_range] at hz
    rcases hz with hz | ⟨pr, ⟨b, hb, rfl⟩, hz⟩
    · subst hz
      apply cov_zero
      rw [open_absorb_read]
      exact hans _ (by omega)
    · simp only [scannerPair10, Pair5.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with hz | hz <;> subst hz <;> apply cov_zero
      · rw [source_squeeze_state_read56]; exact hans _ (by omega)
      · rw [source_advance_state_read56]; exact hans _ (by omega)
  · obtain ⟨ps, s, hs⟩ := hacc
    have hVs : V s := by
      have h' := hs
      unfold QueryReceipt5.outcome at h'
      rcases scan_state _ _ _ _ _ h' with e | ⟨pr, hpr, e⟩
      · subst e
        simp only [scanner10]
        exact hans _ (by omega)
      · simp only [scanner10, List.mem_map, List.mem_range] at hpr
        obtain ⟨b, hb, rfl⟩ := hpr
        subst e
        simp only [scannerPair10]
        exact hans _ (by omega)
    simp only [rhoRow10, hs, Block5.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with hz | hz | hz <;> subst hz <;> apply cov_zero
    · rw [open_absorb_read]; exact hVs
    · rw [source_squeeze_state_read56]; exact hans _ (by omega)
    · rw [source_advance_state_read56]; exact hans _ (by omega)

/-! ### Forest and leaf cover -/

theorem parent_cover (x : AspisRR.Public) (tr : Block33 → Nat → State) (b : Block33) (base : Nat) :
    ∀ (ss : List State) (level pos : Nat) (current : State),
    ∀ z ∈ parentReadsX x tr b base level pos current ss,
      stateAt56 z.1 parentLeftOff56 = current ∨ stateAt56 z.1 parentLeftOff56 ∈ ss ∨
        ∃ s ∈ parentSlots b base level pos ss.length, stateAt56 z.1 parentLeftOff56 = tr s.1 s.2 := by
  intro ss
  induction ss with
  | nil => intro level pos current z hz; simp [parentReadsX] at hz
  | cons sib rest ih =>
    intro level pos current z hz
    simp only [parentReadsX, List.mem_cons] at hz
    rcases hz with hz | hz
    · subst hz
      by_cases h : pos % 2 = 0
      · left; simp only [h, ite_true, AspisRR.Repaired.frameAddress]; exact parent_left_read56 _ _
      · right; left
        simp only [h, ite_false, AspisRR.Repaired.frameAddress]
        rw [parent_left_read56]
        exact List.mem_cons_self
    · rcases ih _ _ _ z hz with e | e | ⟨s, hs, e⟩
      · right; right
        exact ⟨(b, base + PModel.offset treeHeightX (level + 1) + pos / 2),
          by simp only [List.length_cons, parentSlots]; exact List.mem_cons_self, e⟩
      · right; left; exact List.mem_cons_of_mem _ e
      · right; right
        exact ⟨s, by simp only [List.length_cons, parentSlots]; exact List.mem_cons_of_mem _ hs, e⟩

/-- The tree values of one opened path (leaf salt, leaf digest, siblings). -/
def PathVals (V : State → Prop) (o : TreeOpening8) : Prop :=
  V o.leaf.salt ∧ V o.leaf.digest ∧ ∀ w ∈ o.siblings, V w

theorem path_cover (x : AspisRR.Public) (tr : Block33 → Nat → State) (b : Block33) (base : Nat)
    (o : TreeOpening8) (n : State) (V : State → Prop) (hv : PathVals V o)
    (hs : ∀ s ∈ pathReplaySlots b base o, V (tr s.1 s.2)) :
    ∀ z ∈ pathReadsX x tr b base o, Covered x.pubBytes.length n V z.1 := by
  intro z hz
  simp only [pathReadsX, List.mem_cons] at hz
  rcases hz with hz | hz
  · subst hz
    apply cov_tail
    simp only [AspisRR.Repaired.frameAddress]
    rw [leaf_tail]
    exact hv.1
  · apply cov_left
    rcases parent_cover x tr b base o.siblings 0 o.position o.leaf.digest z hz with e | e | ⟨s, hm, e⟩
    · rw [e]; exact hv.2.1
    · exact hv.2.2 _ e
    · rw [e]; exact hs s hm

/-- Values of every opened path of a publication. -/
def OpeningVals (V : State → Prop) (p : Publication) : Prop :=
  ∀ q ∈ p.openings, PathVals V q.c1 ∧ PathVals V q.c2 ∧ PathVals V q.folded

theorem forest_cover (x : AspisRR.Public) (tr : Block33 → Nat → State) (p : Publication)
    (n : State) (V : State → Prop) (hv : OpeningVals V p)
    (hs : ∀ s ∈ forestReplaySlots p, V (tr s.1 s.2)) :
    ∀ z ∈ forestReadsX x tr p, Covered x.pubBytes.length n V z.1 := by
  intro z hz
  unfold forestReadsX at hz
  obtain ⟨q, hq, hz⟩ := List.mem_flatMap.mp hz
  have hsq : ∀ s ∈ queryReplaySlots q, V (tr s.1 s.2) :=
    fun s h => hs s (List.mem_flatMap.mpr ⟨q, hq, h⟩)
  obtain ⟨h1, h2, h3⟩ := hv q hq
  simp only [queryPathsX, List.mem_append] at hz
  rcases hz with (hz | hz) | hz
  · exact path_cover x tr _ _ _ n V h1
      (fun s h => hsq s (by simp only [queryReplaySlots, List.mem_append]; exact Or.inl (Or.inl h))) z hz
  · exact path_cover x tr _ _ _ n V h2
      (fun s h => hsq s (by simp only [queryReplaySlots, List.mem_append]; exact Or.inl (Or.inr h))) z hz
  · exact path_cover x tr _ _ _ n V h3
      (fun s h => hsq s (by simp only [queryReplaySlots, List.mem_append]; exact Or.inr h)) z hz

theorem leaf_cover (x : AspisRR.Public) (gp : GamePublication) (n : State) (V : State → Prop)
    (hv : OpeningVals V gp.pub) :
    ∀ z ∈ leafReads10 x gp, Covered x.pubBytes.length n V z.1 := by
  intro z hz
  unfold leafReads10 at hz
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hz
  unfold openedLeaves10 at hl
  obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
  apply cov_tail
  simp only [AspisRR.Repaired.frameAddress]
  rw [leaf_tail]
  obtain ⟨h1, h2, h3⟩ := hv q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact h1.1
  · exact h2.1
  · exact h3.1

theorem head_cover (x : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv n : State)
    (tr : Block33 → Nat → State) (V : State → Prop) :
    ∀ z ∈ headReadsX x variant pv n tr, Covered x.pubBytes.length n V z.1 := by
  intro z hz
  simp only [headReadsX, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with hz | hz <;> subst hz
  · apply cov_pre; exact precommit_nonce_read56 _ _ _ _
  · apply cov_bind; exact binding_nonce_read56 _ _ _

/-! ### The whole replay list -/

theorem replay_cover (x : AspisRR.Public) (p : Publication) (variant : PVSim.Prelude.Byte)
    (pv n : State) (tc : Reader40) (tr : Block33 → Nat → State) (V : State → Prop)
    (hans : ∀ i < 115, V ((⟨p, transcriptAnswersX tc⟩ : GamePublication).answer10 i))
    (hroot : V p.roots.1) (hacc : accepted40 tc = true)
    (hv : OpeningVals V p) (hs : ∀ s ∈ forestReplaySlots p, V (tr s.1 s.2)) :
    ∀ z ∈ replayLogX x p variant pv n tc tr, Covered x.pubBytes.length n V z.1 := by
  intro z hz
  simp only [replayLogX, transcriptLogX, List.mem_append] at hz
  rcases hz with ((hz | hz) | hz) | hz
  · apply transcript_cover x _ n V hans hroot _ z hz
    rw [scanner_outcome]
    exact accepted_some tc hacc
  · exact leaf_cover x _ n V hv z hz
  · exact forest_cover x tr p n V hv hs z hz
  · exact head_cover x variant pv n tr V z hz

/-! ### Values of the public publication are seed coordinates -/

section Pub
variable {F E : Type} [Field F] [Field E]
  (gq : Public F E (SemanticChallenges22 F) 10 64 22) (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)

theorem slot_value (qs : List Nat) (trv : PublicTR qs → State) (s : Block33 × Nat)
    (hs : s ∈ fullPublicationSlots qs) :
    ∃ c : PublicTR qs, trv c = finiteReader (publicTRPositions qs) trv s.1 s.2 := by
  have hm : (s.1, s.2) ∈ publicTRPositions qs := by
    unfold publicTRPositions
    exact List.mem_toFinset.mpr hs
  exact ⟨⟨(s.1, s.2), hm⟩, by simp only [finiteReader, dite_eq_left hm]⟩

theorem pub_slot (qs : List Nat) (s : Block33 × Nat) (hs : s ∈ publicationSlots qs) :
    s ∈ fullPublicationSlots qs := List.mem_append_left _ hs

theorem query_slot (qs : List Nat) (i : Fin 22) (s : Block33 × Nat)
    (hs : s ∈ queryValueSlots (qs.getD i.val 0)) : s ∈ fullPublicationSlots qs := by
  apply pub_slot
  unfold publicationSlots
  apply List.mem_append_right
  exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hs⟩

theorem mem_path_head (b : Block33) (base q : Nat) : (b, base+q) ∈ pathValueSlots b base q := by
  unfold pathValueSlots
  exact List.mem_append_left _ List.mem_cons_self

theorem mem_path_sib (b : Block33) (base q l : Nat) (hl : l ∈ List.range 18) :
    (b, base+(PModel.offset 18 l + siblingIndex8 (q / 2^l))) ∈ pathValueSlots b base q := by
  unfold pathValueSlots
  exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)

theorem mem_q1 (q : Nat) (s : Block33 × Nat) (h : s ∈ pathValueSlots .prefixTranscript 0 q) :
    s ∈ queryValueSlots q := by
  unfold queryValueSlots
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem mem_q2 (q : Nat) (s : Block33 × Nat) (h : s ∈ pathValueSlots .prefixTranscript (2*2^18+6) q) :
    s ∈ queryValueSlots q := by
  unfold queryValueSlots
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_q3 (q : Nat) (s : Block33 × Nat) (h : s ∈ pathValueSlots .opening (10+2*2^18) (q/4)) :
    s ∈ queryValueSlots q := by
  unfold queryValueSlots
  exact List.mem_append_right _ h

theorem mem_qsalt (q : Nat) :
    (Block33.c1Salts, 2*q+1) ∈ queryValueSlots q ∧ (Block33.c2Salts, 2*q+1) ∈ queryValueSlots q ∧
      (Block33.opening, 10+(2*(q/4)+1)) ∈ queryValueSlots q := by
  unfold queryValueSlots
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp)))

theorem openings_vals (qs : List Nat) (tr : Block33 → Nat → State) (Dd : Full F E 10 64 22)
    (V : State → Prop) (hV : ∀ s ∈ fullPublicationSlots qs, V (tr s.1 s.2)) :
    OpeningVals V (pubOf50 gq rep ext qs tr Dd) := by
  intro q hq
  simp only [pubOf50, openingsOf50] at hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  have hQ : ∀ s ∈ queryValueSlots (qs.getD i.val 0), V (tr s.1 s.2) :=
    fun s h => hV s (query_slot qs i s h)
  obtain ⟨m1, m2, m3⟩ := mem_qsalt (qs.getD i.val 0)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact hQ _ m1
  · have := hQ _ (mem_q1 _ _ (mem_path_head .prefixTranscript 0 (qs.getD i.val 0)))
    simpa only [Nat.zero_add] using this
  · intro w hw
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    have := hQ _ (mem_q1 _ _ (mem_path_sib .prefixTranscript 0 (qs.getD i.val 0) l hl))
    simpa only [Nat.zero_add] using this
  · exact hQ _ m2
  · exact hQ _ (mem_q2 _ _ (mem_path_head .prefixTranscript (2*2^18+6) (qs.getD i.val 0)))
  · intro w hw
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    exact hQ _ (mem_q2 _ _ (mem_path_sib .prefixTranscript (2*2^18+6) (qs.getD i.val 0) l hl))
  · exact hQ _ m3
  · exact hQ _ (mem_q3 _ _ (mem_path_head .opening (10+2*2^18) ((qs.getD i.val 0)/4)))
  · intro w hw
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    exact hQ _ (mem_q3 _ _ (mem_path_sib .opening (10+2*2^18) ((qs.getD i.val 0)/4) l hl))

theorem root_val (qs : List Nat) (tr : Block33 → Nat → State) (Dd : Full F E 10 64 22)
    (V : State → Prop) (hV : ∀ s ∈ fullPublicationSlots qs, V (tr s.1 s.2)) :
    V (pubOf50 gq rep ext qs tr Dd).roots.1 := by
  have := hV (.prefixTranscript, PModel.offset 18 18 + 0)
    (pub_slot qs _ (List.mem_append_left _ (by simp [rootValueSlots])))
  simpa [pubOf50] using this

theorem forest_slots (qs : List Nat) (tr : Block33 → Nat → State) (Dd : Full F E 10 64 22)
    (V : State → Prop) (hV : ∀ s ∈ fullPublicationSlots qs, V (tr s.1 s.2)) :
    ∀ s ∈ forestReplaySlots (pubOf50 gq rep ext qs tr Dd), V (tr s.1 s.2) := by
  intro s hs
  apply hV
  have h : s ∈ replaySlots (pubOf50 gq rep ext qs tr Dd) := List.mem_append_left _ hs
  rw [replaySlots_public] at h
  exact List.mem_append_right _ h

/-- The value set of one attempt seed: its transcript coordinates and its tree coordinates. -/
def SeedVals (qs : List Nat) (t : ReplayTC → State) (trv : PublicTR qs → State) (w : State) : Prop :=
  (∃ c, t c = w) ∨ (∃ c, trv c = w)

/-- Cover of the public publisher's replay, at an accepted challenge. -/
theorem public_replay_cover (v : PublicView) (pv n : State) (t : ReplayTC → State)
    (trv : PublicTR (decodePublic40 (publicTCReader t)).queries → State)
    (Dd : Full F E 10 64 22) (hacc : accepted40 (publicTCReader t) = true) :
    let qs := (decodePublic40 (publicTCReader t)).queries
    let tree := finiteReader (publicTRPositions qs) trv
    ∀ z ∈ replayLogX v.publicInput (pubOf50 gq rep ext qs tree Dd) v.variant pv n (publicTCReader t) tree,
      Covered v.publicInput.pubBytes.length n (SeedVals qs t trv) z.1 := by
  intro qs tree
  have hV : ∀ s ∈ fullPublicationSlots qs, SeedVals qs t trv (tree s.1 s.2) := by
    intro s hs
    obtain ⟨c, hc⟩ := slot_value qs trv s hs
    exact Or.inr ⟨c, hc⟩
  apply replay_cover
  · intro i hi
    obtain ⟨c, hc⟩ := answer_coord (pubOf50 gq rep ext qs tree Dd) t i hi
    exact Or.inl ⟨c, hc⟩
  · exact root_val gq rep ext qs tree Dd _ hV
  · exact hacc
  · exact openings_vals gq rep ext qs tree Dd _ hV
  · exact forest_slots gq rep ext qs tree Dd _ hV

end Pub

/-! ### Attempt and call level -/

theorem runRetry_at {S O : Type} (step : Nat → S → O) (retry : O → Prop) :
    ∀ (n k : Nat) (tape : Fin n → S) (i : Fin n) (o : O),
      runRetry step retry n k tape = some (i, o) → step (k + i.val) (tape i) = o := by
  intro n
  induction n with
  | zero => intro k tape i; exact Fin.elim0 i
  | succ n ih =>
    intro k tape i o h
    unfold runRetry call31 at h
    split at h
    · cases ht : call31 step retry n (k+1) (Fin.tail tape) with
      | none => simp [ht] at h
      | some z =>
        have hz : (z.1.succ, z.2) = (i, o) := by
          simpa only [ht, Option.map_some, Option.some.injEq] using h
        have hi : z.1.succ = i := congrArg Prod.fst hz
        have ho : z.2 = o := congrArg Prod.snd hz
        have hs := ih (k+1) (Fin.tail tape) z.1 z.2 ht
        subst hi ho
        have index : k + z.1.succ.val = (k+1) + z.1.val := by simp only [Fin.val_succ]; omega
        rw [index]
        exact hs
    · have hz := Option.some.inj h
      have hi : (0 : Fin (n+1)) = i := congrArg Prod.fst hz
      have ho : step k (tape 0) = o := congrArg Prod.snd hz
      subst hi
      simpa using ho

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- Seed values of one attempt seed. -/
def AttemptVals (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (w : State) : Prop :=
  SeedVals (decodePublic40 (publicTCReader seed.tc)).queries seed.tc seed.tr w

theorem attempt_cover (v : PublicView) (pc : PC50) (pv : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (o : Publication × List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id k seed = .inr (some o)) :
    ∀ z ∈ o.2, Covered v.publicInput.pubBytes.length (publicCoins pc k).1
      (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint seed) z.1 := by
  unfold attemptDraw at h
  obtain ⟨hacc, y, hy⟩ := render_published _ _ _ _ _ _ _ o h
  have hacc' : accepted40 (publicTCReader seed.tc) = true := hacc
  subst hy
  intro z hz
  exact public_replay_cover g (canonicalRep22 base words tower) ext v pv (publicCoins pc k).1 seed.tc
    seed.tr _ hacc' z hz

theorem draw_cover (v : PublicView) (pc : PC50) (pv : State)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (z : Bytes × State)
    (hz : z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id tape)) :
    ∃ k : Fin PTOP.CallLawPivot.K, Covered v.publicInput.pubBytes.length (publicCoins pc k.val).1
      (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (tape k)) z.1 := by
  unfold callDraw callOutcome at hz
  cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id) retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rw [ho] at hz; simp [modelOutput31, outputReads62] at hz
  | some r =>
    obtain ⟨i, out⟩ := r
    rw [ho] at hz
    have hstep := runRetry_at _ _ _ _ _ i out ho
    rw [Nat.zero_add] at hstep
    cases out with
    | inl tag => simp [modelOutput31, outputReads62] at hz
    | inr op =>
      cases op with
      | none => simp [modelOutput31, outputReads62] at hz
      | some o =>
        simp only [modelOutput31, outputReads62] at hz
        exact ⟨i, attempt_cover pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc pv i.val (tape i) o hstep z hz⟩

end Simulator
end ManySpend.SimFresh
end

#print axioms ManySpend.SimFresh.transcript_tc
#print axioms ManySpend.SimFresh.scanner_outcome
#print axioms ManySpend.SimFresh.render_published
#print axioms ManySpend.SimFresh.replay_cover
#print axioms ManySpend.SimFresh.public_replay_cover
#print axioms ManySpend.SimFresh.attempt_cover
#print axioms ManySpend.SimFresh.draw_cover
