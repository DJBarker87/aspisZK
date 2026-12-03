import SimConsKinds

/-! simConsistent, part 2: every entry of a published attempt's replay is the
precommit head or an annotated entry (`Ann`): kind, shape, window = key value,
answer = `ansOf kind key`, key a seed coordinate. Hence an inconsistent released
list forces, for some attempt, two distinct seed coordinates with one value or a
seed coordinate equal to the first 32 bytes of that attempt's precommit address
(`draw_incons`). Nothing here is a probability statement. -/
noncomputable section
open Classical
namespace ManySpend.SimCons
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate62 PTOP.ComposeWidths35P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Repaired AspisRR.Fixed
open ManySpend.PublicSampler ManySpend.SimFresh
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Keys that name a coordinate of the attempt seed. -/
def KeyOK (qs : List Nat) : Key → Prop
  | .inl i => i < 115
  | .inr s => s ∈ fullPublicationSlots qs

/-! ### Kind helpers -/

theorem good_sem (r : Nat) : Good (semanticKind35 r) := by
  unfold Good semanticKind35; split_ifs <;> decide

theorem good_open (r : Nat) : Good (openingKind35 r) := by
  unfold Good openingKind35; split_ifs <;> decide

theorem wnd_sem (P r : Nat) : wnd P (semanticKind35 r) = 0 := by
  unfold semanticKind35; split_ifs <;> rfl

theorem wnd_open (P r : Nat) : wnd P (openingKind35 r) = 0 := by
  unfold openingKind35; split_ifs <;> rfl

theorem ans_sem' (r i j : Nat) (h : j = i + 1) : ansOf (semanticKind35 r) (.inl i) = .inl j := by
  subst h; unfold semanticKind35; split_ifs <;> rfl

theorem ans_open' (r i j : Nat) (hr : r ≠ 32) (h : j = i + 1) :
    ansOf (openingKind35 r) (.inl i) = .inl j := by
  subst h; unfold openingKind35; split_ifs <;> first | rfl | (exfalso; omega)

theorem ans_sq' (i j : Nat) (h : j = i + 1) : ansOf .squeeze (.inl i) = .inl j := by subst h; rfl

theorem ans_adv' (i j : Nat) (h : j = i + 2) : ansOf .advance (.inl i) = .inl j := by subst h; rfl

theorem ann_i (P : Nat) (val : Key → State) (ok : Key → Prop) (a : Bytes) (ans : State)
    (k : Kind35) (key : Key) (j : Nat) (gk : Good k) (sk : Shape35 P k a)
    (rd : stateAt56 a (wnd P k) = val key) (hj : ansOf k key = .inl j)
    (ha : ans = val (.inl j)) (hk : ok key) : Ann P val ok (a, ans) :=
  ⟨k, key, gk, sk, rd, by rw [hj]; exact ha, hk⟩

/-! ### Transcript -/

theorem transcript_ann (x : AspisRR.Public) (gp : GamePublication) (val : Key → State) (ok : Key → Prop)
    (hans : ∀ i < 115, gp.answer10 i = val (.inl i)) (hok : ∀ i < 115, ok (.inl i))
    (rootKey : Key) (hroot : gp.pub.roots.1 = val rootKey) (hrok : ok rootKey)
    (swidth : ∀ r < 27, (semanticPayload10 gp r).2.length = semanticPayloadWidth35 r)
    (owidth : ∀ r, 27 ≤ r → r ≤ 31 → (gp.payload10 r).length = openingPayloadWidth35 r)
    (hacc : ∃ ps s, (scanner10 gp).outcome = .accepted ps s) :
    ∀ z ∈ transcriptReads10 x gp, Ann x.pubBytes.length val ok z := by
  intro z hz
  unfold transcriptReads10 at hz
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range,
    List.mem_range'_1] at hz
  rcases hz with ((((hz | ⟨r, hr, hz⟩) | hz) | ⟨r, hr, hz⟩) | hz) | hz
  · subst hz
    exact ann_i _ val ok _ _ .semanticStart rootKey 0 ⟨by decide, by decide⟩
      (semantic_start_shape35 x _)
      (by show stateAt56 (semanticStartAddress x gp.pub.roots.1) (semanticRootOff56 x.pubBytes.length) = _
          rw [semantic_root_read56]; exact hroot)
      rfl (hans 0 (by norm_num)) hrok
  · simp only [semanticRow10, Row4.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with hz | hz | hz <;> subst hz
    · exact ann_i _ val ok _ _ (semanticKind35 r) (.inl (3*r)) (1+3*r) (good_sem r)
        (semantic_shape35 _ _ r _ _ hr (swidth r hr))
        (by show stateAt56 (semanticAbsorbAddress _ r _ _) _ = _
            rw [wnd_sem, semantic_state_read56]; exact hans _ (by omega))
        (ans_sem' r _ _ (by omega)) (hans _ (by omega)) (hok _ (by omega))
    · exact ann_i _ val ok _ _ .squeeze (.inl (1+3*r)) (2+3*r) ⟨by decide, by decide⟩
        (squeeze_shape35 _ _)
        (by show stateAt56 (challengeInput _) 0 = _
            rw [squeeze_state_read56]; exact hans _ (by omega))
        (ans_sq' _ _ (by omega)) (hans _ (by omega)) (hok _ (by omega))
    · exact ann_i _ val ok _ _ .advance (.inl (1+3*r)) (3+3*r) ⟨by decide, by decide⟩
        (advance_shape35 _ _)
        (by show stateAt56 (advanceInput _) 0 = _
            rw [advance_state_read56]; exact hans _ (by omega))
        (ans_adv' _ _ (by omega)) (hans _ (by omega)) (hok _ (by omega))
  · subst hz
    exact ann_i _ val ok _ _ .openingStart (.inl 81) 82 ⟨by decide, by decide⟩
      (opening_start_shape35 _ _ _)
      (by show stateAt56 (OpeningFrame5.start 2 _).address openingStateOff56 = _
          rw [opening_start_read56]; exact hans _ (by norm_num))
      rfl (hans _ (by norm_num)) (hok _ (by norm_num))
  · simp only [openingRow10, Block5.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with hz | hz | hz <;> subst hz
    · exact ann_i _ val ok _ _ (openingKind35 r) (.inl (if r = 27 then 82 else 3*r+1)) (3*r+2)
        (good_open r)
        (source_opening_shape35 _ _ r _ hr.1 (by omega) (owidth r hr.1 (by omega)))
        (by rw [wnd_open, open_absorb_read]; exact hans _ (by split_ifs <;> omega))
        (ans_open' r _ _ (by omega) (by split_ifs <;> omega))
        (hans _ (by omega)) (hok _ (by split_ifs <;> omega))
    · exact ann_i _ val ok _ _ .squeeze (.inl (3*r+2)) (3*r+3) ⟨by decide, by decide⟩
        (osq_shape _ _)
        (by show stateAt56 (OpeningFrame5.squeeze _).address 0 = _
            rw [source_squeeze_state_read56]; exact hans _ (by omega))
        (ans_sq' _ _ (by omega)) (hans _ (by omega)) (hok _ (by omega))
    · exact ann_i _ val ok _ _ .advance (.inl (3*r+2)) (3*r+4) ⟨by decide, by decide⟩
        (oadv_shape _ _)
        (by show stateAt56 (OpeningFrame5.advance _).address 0 = _
            rw [source_advance_state_read56]; exact hans _ (by omega))
        (ans_adv' _ _ (by omega)) (hans _ (by omega)) (hok _ (by omega))
  · simp only [scanner10, QueryReceipt5.reads, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.mem_range] at hz
    rcases hz with hz | ⟨pr, ⟨b, hb, rfl⟩, hz⟩
    · subst hz
      exact ann_i _ val ok _ _ (openingKind35 31) (.inl 94) 95 (good_open 31)
        (source_opening_shape35 _ _ 31 _ (by norm_num) (by norm_num)
          (owidth 31 (by norm_num) (by norm_num)))
        (by rw [wnd_open, open_absorb_read]; exact hans _ (by norm_num))
        (ans_open' 31 94 95 (by norm_num) rfl) (hans _ (by norm_num)) (hok _ (by norm_num))
    · simp only [scannerPair10, Pair5.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with hz | hz <;> subst hz
      · exact ann_i _ val ok _ _ .squeeze (.inl (95+2*b)) (96+2*b) ⟨by decide, by decide⟩
          (osq_shape _ _)
          (by show stateAt56 (OpeningFrame5.squeeze _).address 0 = _
              rw [source_squeeze_state_read56]; exact hans _ (by omega))
          (ans_sq' _ _ (by omega)) (hans _ (by omega)) (hok _ (by omega))
      · exact ann_i _ val ok _ _ .advance (.inl (95+2*b)) (97+2*b) ⟨by decide, by decide⟩
          (oadv_shape _ _)
          (by show stateAt56 (OpeningFrame5.advance _).address 0 = _
              rw [source_advance_state_read56]; exact hans _ (by omega))
          (ans_adv' _ _ (by omega)) (hans _ (by omega)) (hok _ (by omega))
  · obtain ⟨ps, s, hs⟩ := hacc
    have hsel : ∃ σ, σ < 115 ∧ s = gp.answer10 σ := by
      have h' := hs
      unfold QueryReceipt5.outcome at h'
      rcases scan_state _ _ _ _ _ h' with e | ⟨pr, hpr, e⟩
      · exact ⟨95, by norm_num, e.trans rfl⟩
      · simp only [scanner10, List.mem_map, List.mem_range] at hpr
        obtain ⟨b, hb, rfl⟩ := hpr
        exact ⟨97+2*b, by omega, e.trans rfl⟩
    obtain ⟨σ, hσ, hsσ⟩ := hsel
    simp only [rhoRow10, hs, Block5.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with hz | hz | hz <;> subst hz
    · exact ann_i _ val ok _ _ (openingKind35 32) (.inl σ) 112 (good_open 32)
        (source_opening_shape35 _ _ 32 _ (by norm_num) (by norm_num) (by simp [openingPayloadWidth35]))
        (by rw [wnd_open, open_absorb_read, hsσ]; exact hans _ hσ)
        (by show ansOf .open32 (.inl σ) = .inl 112; rfl)
        (hans _ (by norm_num)) (hok _ hσ)
    · exact ann_i _ val ok _ _ .squeeze (.inl 112) 113 ⟨by decide, by decide⟩
        (osq_shape _ _)
        (by show stateAt56 (OpeningFrame5.squeeze _).address 0 = _
            rw [source_squeeze_state_read56]; exact hans _ (by norm_num))
        (ans_sq' _ _ rfl) (hans _ (by norm_num)) (hok _ (by norm_num))
    · exact ann_i _ val ok _ _ .advance (.inl 112) 114 ⟨by decide, by decide⟩
        (oadv_shape _ _)
        (by show stateAt56 (OpeningFrame5.advance _).address 0 = _
            rw [source_advance_state_read56]; exact hans _ (by norm_num))
        (ans_adv' _ _ rfl) (hans _ (by norm_num)) (hok _ (by norm_num))

/-! ### Tree paths -/

/-- Parent entries of one opened path, from level l on (k levels). -/
theorem parent_ann (x : AspisRR.Public) (tc : Reader40) (tree : Block33 → Nat → State) (qs : List Nat)
    (b : Block33) (base q : Nat) (hq : q < 2^18)
    (hbase : ∀ m, m < 524288 → parentIdx b (base + m) = base + 262144 + m/2) :
    ∀ (k l : Nat), l + k ≤ 18 →
    (∀ s ∈ parentSlots b base l (q / 2^l) k, s ∈ fullPublicationSlots qs) →
    (b, base + (PModel.offset 18 l + q / 2^l)) ∈ fullPublicationSlots qs →
    (∀ l' ∈ List.range' l k,
      (b, base + (PModel.offset 18 l' + siblingIndex8 (q / 2^l'))) ∈ fullPublicationSlots qs) →
    ∀ z ∈ parentReadsX x tree b base l (q / 2^l) (tree b (base + (PModel.offset 18 l + q / 2^l)))
        ((List.range' l k).map (fun l' => tree b (base + (PModel.offset 18 l' + siblingIndex8 (q / 2^l'))))),
      Ann x.pubBytes.length (valOf tc tree) (KeyOK qs) z := by
  intro k
  induction k with
  | zero => intro l _ _ _ _ z hz; simp [parentReadsX] at hz
  | succ k ih =>
    intro l hlk hpar hcur hsib z hz
    rw [List.range'_succ, List.map_cons] at hz
    simp only [parentReadsX, List.mem_cons] at hz
    have hl : l < 18 := by omega
    have hpos := pos_lt q l hq (by omega)
    obtain ⟨hstep, hlt⟩ := parent_step l (q / 2^l) hl hpos
    have hd := div_succ q l
    rcases hz with hz | hz
    · subst hz
      refine ⟨.parent, .inr (b, base + (PModel.offset 18 l + 2 * (q / 2^l / 2))),
        ⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
      · show Shape35 _ .parent (AspisRR.Repaired.frameAddress x (if q / 2^l % 2 = 0 then _ else _))
        split <;> exact parent_shape35 _ _ _
      · show stateAt56 (AspisRR.Repaired.frameAddress x (if q / 2^l % 2 = 0 then _ else _))
          parentLeftOff56 = tree b (base + (PModel.offset 18 l + 2 * (q / 2^l / 2)))
        split_ifs with hev
        · show stateAt56 (nodeAddress _ _) parentLeftOff56 = _
          rw [parent_left_read56]
          congr 1
          omega
        · show stateAt56 (nodeAddress _ _) parentLeftOff56 = _
          rw [parent_left_read56]
          simp only [siblingIndex8, hev, ↓reduceIte]
          congr 1
          omega
      · show tree b (base + PModel.offset treeHeightX (l + 1) + q / 2^l / 2) =
          tree b (parentIdx b (base + (PModel.offset 18 l + 2 * (q / 2^l / 2))))
        rw [hbase _ hlt]
        congr 1
        simp only [treeHeightX]
        omega
      · show (b, base + (PModel.offset 18 l + 2 * (q / 2^l / 2))) ∈ fullPublicationSlots qs
        by_cases hev : q / 2^l % 2 = 0
        · have e : 2 * (q / 2^l / 2) = q / 2^l := by omega
          rw [e]; exact hcur
        · have e : 2 * (q / 2^l / 2) = siblingIndex8 (q / 2^l) := by
            simp only [siblingIndex8, hev, ↓reduceIte]; omega
          rw [e]
          exact hsib l (List.mem_range'_1.mpr ⟨le_rfl, by omega⟩)
    · have e2 : base + PModel.offset treeHeightX (l + 1) + q / 2^l / 2 =
          base + (PModel.offset 18 (l+1) + q / 2^(l+1)) := by
        simp only [treeHeightX, hd, Nat.add_assoc]
      rw [e2, hd] at hz
      have hhead : (b, base + PModel.offset treeHeightX (l + 1) + q / 2^l / 2) ∈
          fullPublicationSlots qs := hpar _ List.mem_cons_self
      rw [e2] at hhead
      exact ih (l+1) (by omega)
        (fun s hs => hpar s (by rw [← hd] at hs; exact List.mem_cons_of_mem _ hs))
        hhead
        (fun l' hl' => hsib l' (List.mem_range'_1.mpr (by
          have := List.mem_range'_1.mp hl'; omega)))
        z hz

/-- The leaf entry of an opened leaf. -/
def LeafA (P : Nat) (x : AspisRR.Public) (val : Key → State) (ok : Key → Prop) (l : OpenedLeaf8) : Prop :=
  Ann P val ok (AspisRR.Repaired.frameAddress x (.leaf l.tag l.payload l.salt), l.digest)

theorem path_ann (x : AspisRR.Public) (tc : Reader40) (tree : Block33 → Nat → State) (qs : List Nat)
    (b : Block33) (base q : Nat) (hq : q < 2^18)
    (hbase : ∀ m, m < 524288 → parentIdx b (base + m) = base + 262144 + m/2)
    (o : TreeOpening8) (hposn : o.position = q) (hdig : o.leaf.digest = tree b (base + q))
    (hsibs : o.siblings =
      (List.range 18).map (fun l => tree b (base + (PModel.offset 18 l + siblingIndex8 (q / 2^l)))))
    (hleaf : LeafA x.pubBytes.length x (valOf tc tree) (KeyOK qs) o.leaf)
    (hslots : ∀ s ∈ pathValueSlots b base q, s ∈ fullPublicationSlots qs)
    (hpar : ∀ s ∈ parentSlots b base 0 q 18, s ∈ fullPublicationSlots qs) :
    ∀ z ∈ pathReadsX x tree b base o, Ann x.pubBytes.length (valOf tc tree) (KeyOK qs) z := by
  intro z hz
  simp only [pathReadsX, List.mem_cons] at hz
  rcases hz with hz | hz
  · subst hz; exact hleaf
  · rw [hposn, hdig, hsibs, List.range_eq_range'] at hz
    have h0 : q / 2^0 = q := by simp
    have hc : base + (PModel.offset 18 0 + q / 2^0) = base + q := by simp [PModel.offset]
    have key := parent_ann x tc tree qs b base q hq hbase 18 0 (by norm_num)
      (by rw [h0]; exact hpar)
      (by rw [hc]; exact hslots _ (mem_path_head b base q))
      (fun l' hl' => hslots _ (mem_path_sib b base q l' (List.mem_range.mpr (by
        have := List.mem_range'_1.mp hl'; omega))))
    rw [hc, h0] at key
    exact key z hz

theorem ann_leaf (P : Nat) (x : AspisRR.Public) (val : Key → State) (ok : Key → Prop)
    (k : Kind35) (tag : Fin 256) (pl : Bytes) (salt dig : State) (key j : Key)
    (hk : k = .c1 ∨ k = .c2 ∨ k = .folded)
    (htag : tag = if k = .c1 then 0x71 else if k = .c2 then 0xf1 else 0x72)
    (hw : pl.length + 34 = length35 P k) (hwnd : wnd P k = leafSaltOff56 pl.length)
    (hs : salt = val key) (hj : ansOf k key = j) (hd : dig = val j) (hok : ok key) :
    Ann P val ok (AspisRR.Repaired.frameAddress x (.leaf tag pl salt), dig) := by
  refine ⟨k, key, ?_, ?_, ?_, ?_, hok⟩
  · rcases hk with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  · show Shape35 P k (saltedLeafAddress tag pl salt)
    rw [htag]; exact leaf_shape35 P k pl salt hk hw
  · show stateAt56 (saltedLeafAddress tag pl salt) (wnd P k) = val key
    rw [hwnd, leaf_salt_read56]; exact hs
  · show dig = val (ansOf k key)
    rw [hj]; exact hd

theorem par_mem (qs : List Nat) (i : Fin 22) :
    (∀ s ∈ parentSlots .prefixTranscript 0 0 (qs.getD i.val 0) 18, s ∈ fullPublicationSlots qs) ∧
    (∀ s ∈ parentSlots .prefixTranscript (2*2^18+6) 0 (qs.getD i.val 0) 18, s ∈ fullPublicationSlots qs) ∧
    (∀ s ∈ parentSlots .opening (10+2*2^18) 0 ((qs.getD i.val 0)/4) 18, s ∈ fullPublicationSlots qs) := by
  have h : ∀ s ∈ parentSlots .prefixTranscript 0 0 (qs.getD i.val 0) 18 ++
      parentSlots .prefixTranscript (2*2^18+6) 0 (qs.getD i.val 0) 18 ++
      parentSlots .opening (10+2*2^18) 0 ((qs.getD i.val 0)/4) 18, s ∈ fullPublicationSlots qs := by
    intro s hs
    unfold fullPublicationSlots publicReplaySlots
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hs⟩))
  exact ⟨fun s hs => h s (List.mem_append_left _ (List.mem_append_left _ hs)),
    fun s hs => h s (List.mem_append_left _ (List.mem_append_right _ hs)),
    fun s hs => h s (List.mem_append_right _ hs)⟩

theorem head_ann (x : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv n : State) (tc : Reader40)
    (tree : Block33 → Nat → State) (qs : List Nat) :
    ∀ z ∈ headReadsX x variant pv n tree,
      z = ((ExtraFrame.precommit x.pubBytes variant pv n).address, tree .precommit 0) ∨
      Ann x.pubBytes.length (valOf tc tree) (KeyOK qs) z := by
  intro z hz
  simp only [headReadsX, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with hz | hz
  · left; exact hz
  · right
    subst hz
    refine ⟨.binding, .inr (.precommit, 0), ⟨by decide, by decide⟩, binding_shape _ _ _ _,
      binding_pre_read _ _ _, rfl, ?_⟩
    show (Block33.precommit, 0) ∈ fullPublicationSlots qs
    unfold fullPublicationSlots publicReplaySlots
    exact List.mem_append_right _ (List.mem_append_right _ (by simp [headSlots]))

/-! ### Record widths of the public publication -/

def recW (r : Nat) : Nat :=
  match r with
  | 14 => 32 | 25 => 3712 | 26 => 928 | 27 => 928 | 28 => 32 | 29 => 224 | 30 => 256 | 31 => 2048
  | _ => 896

theorem find_len (records : List PublishedRecord8)
    (hw : ∀ rec ∈ records, rec.payload.length = recW rec.row)
    (r : Nat) (pr : PublishedRecord8 → Bool) (hpr : ∀ x, pr x = true ↔ x.row = r)
    (hex : ∃ rec ∈ records, rec.row = r) :
    (((records.find? pr).map PublishedRecord8.payload).getD []).length = recW r := by
  cases h : records.find? pr with
  | none =>
    exfalso
    obtain ⟨rec, hm, hr⟩ := hex
    exact (List.find?_eq_none.mp h rec hm) ((hpr rec).mpr hr)
  | some rec =>
    show rec.payload.length = recW r
    rw [hw rec (List.mem_of_find?_eq_some h), (hpr rec).mp (List.find?_some h)]

section Pub
variable {F E : Type} [Field F] [Field E]
  (gq : Public F E (SemanticChallenges22 F) 10 64 22) (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)

theorem records_width (Dd : Full F E 10 64 22) (root : State) :
    ∀ rec ∈ recordsOf50 gq rep ext Dd root, rec.payload.length = recW rec.row := by
  intro rec hr
  simp only [recordsOf50, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ofFn] at hr
  rcases hr with (rfl | ⟨i, rfl⟩) | hr
  · exact semantic_encoder_width35 _
  · show (encodeQ23 _).val.length = recW (15 + i.val)
    rw [semantic_encoder_width35]
    fin_cases i <;> rfl
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact semantic_encoder_width35 _
    · exact semantic_encoder_width35 _
    · exact opening_encoder_width35 _
    · exact opening_encoder_width35 _
    · exact opening_encoder_width35 _
    · show (bytes root ++ (encodeE23 _).val).length = recW 30
      rw [List.length_append, bytes_length, opening_encoder_width35] <;> rfl
    · exact opening_encoder_width35 _

theorem rows_map (Dd : Full F E 10 64 22) (root : State) :
    (recordsOf50 gq rep ext Dd root).map PublishedRecord8.row = List.range' 14 18 := by
  simp only [recordsOf50, List.map_append, List.map_cons, List.map_nil, List.map_ofFn]
  rfl

theorem pub_payload (qs : List Nat) (tree : Block33 → Nat → State) (Dd : Full F E 10 64 22)
    (ans : List State) (r : Nat) (h1 : 14 ≤ r) (h2 : r ≤ 31) :
    ((⟨pubOf50 gq rep ext qs tree Dd, ans⟩ : GamePublication).payload10 r).length = recW r := by
  unfold GamePublication.payload10
  have hm : r ∈ (recordsOf50 gq rep ext Dd
      (tree .opening (10+2*2^18+(PModel.offset 18 18 + 0)))).map PublishedRecord8.row := by
    rw [rows_map]; exact List.mem_range'_1.mpr ⟨h1, by omega⟩
  obtain ⟨rec, hrec, hrow⟩ := List.mem_map.mp hm
  exact find_len _ (records_width gq rep ext Dd _) r _ (fun x => by simp) ⟨rec, hrec, hrow⟩

theorem sem_widths (qs : List Nat) (tree : Block33 → Nat → State) (Dd : Full F E 10 64 22)
    (ans : List State) : ∀ r < 27,
    (semanticPayload10 ⟨pubOf50 gq rep ext qs tree Dd, ans⟩ r).2.length = semanticPayloadWidth35 r := by
  intro r hr
  have hp := pub_payload gq rep ext qs tree Dd ans
  interval_cases r <;> simp [semanticPayload10, semanticPayloadWidth35, bytes_length, hp, recW]

theorem open_widths (qs : List Nat) (tree : Block33 → Nat → State) (Dd : Full F E 10 64 22)
    (ans : List State) : ∀ r, 27 ≤ r → r ≤ 31 →
    ((⟨pubOf50 gq rep ext qs tree Dd, ans⟩ : GamePublication).payload10 r).length =
      openingPayloadWidth35 r := by
  intro r h1 h2
  rw [pub_payload gq rep ext qs tree Dd ans r (by omega) h2]
  interval_cases r <;> rfl

/-! ### Openings of the public publication -/

theorem opening_leaves (x : AspisRR.Public) (tc : Reader40) (qs : List Nat)
    (tree : Block33 → Nat → State) (Dd : Full F E 10 64 22) :
    ∀ q ∈ (pubOf50 gq rep ext qs tree Dd).openings,
      LeafA x.pubBytes.length x (valOf tc tree) (KeyOK qs) q.c1.leaf ∧
      LeafA x.pubBytes.length x (valOf tc tree) (KeyOK qs) q.c2.leaf ∧
      LeafA x.pubBytes.length x (valOf tc tree) (KeyOK qs) q.folded.leaf := by
  intro q hq
  simp only [pubOf50, openingsOf50] at hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  refine ⟨?_, ?_, ?_⟩ <;> unfold LeafA <;> dsimp only
  · exact ann_leaf _ x _ _ .c1 _ _ _ _ (.inr (.c1Salts, 2*(qs.getD i.val 0)+1))
      (.inr (.prefixTranscript, qs.getD i.val 0))
      (Or.inl rfl) (by simp) (by rw [c1_width] <;> rfl) (by rw [c1_width] <;> rfl) rfl
      (by show Sum.inr (Block33.prefixTranscript, (2*(qs.getD i.val 0)+1-1)/2) = _
          rw [show (2*(qs.getD i.val 0)+1-1)/2 = qs.getD i.val 0 by omega]) rfl
      (query_slot qs i _ (mem_qsalt _).1)
  · exact ann_leaf _ x _ _ .c2 _ _ _ _ (.inr (.c2Salts, 2*(qs.getD i.val 0)+1))
      (.inr (.prefixTranscript, 2*2^18+6+(qs.getD i.val 0)))
      (Or.inr (Or.inl rfl)) (by simp) (by rw [c2_width] <;> rfl) (by rw [c2_width] <;> rfl) rfl
      (by show Sum.inr (Block33.prefixTranscript, 524294+(2*(qs.getD i.val 0)+1-1)/2) = _
          rw [show (2*(qs.getD i.val 0)+1-1)/2 = qs.getD i.val 0 by omega] <;> norm_num) rfl
      (query_slot qs i _ (mem_qsalt _).2.1)
  · exact ann_leaf _ x _ _ .folded _ _ _ _ (.inr (.opening, 10+(2*((qs.getD i.val 0)/4)+1)))
      (.inr (.opening, 10+2*2^18+((qs.getD i.val 0)/4)))
      (Or.inr (Or.inr rfl)) (by simp) (by rw [opening_encoder_width35] <;> rfl)
      (by rw [opening_encoder_width35] <;> rfl) rfl
      (by show Sum.inr (Block33.opening, 524298+(10+(2*((qs.getD i.val 0)/4)+1)-11)/2) = _
          rw [show (10+(2*((qs.getD i.val 0)/4)+1)-11)/2 = (qs.getD i.val 0)/4 by omega] <;> norm_num)
      rfl (query_slot qs i _ (mem_qsalt _).2.2)

theorem opening_paths (x : AspisRR.Public) (tc : Reader40) (qs : List Nat)
    (tree : Block33 → Nat → State) (Dd : Full F E 10 64 22) (hqs : ∀ i, qs.getD i 0 < 2^18) :
    ∀ q ∈ (pubOf50 gq rep ext qs tree Dd).openings,
      ∀ z ∈ queryPathsX x tree q, Ann x.pubBytes.length (valOf tc tree) (KeyOK qs) z := by
  intro q hq z hz
  obtain ⟨L1, L2, L3⟩ := opening_leaves gq rep ext x tc qs tree Dd q hq
  simp only [pubOf50, openingsOf50] at hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  have h18 := hqs i.val
  obtain ⟨P1, P2, P3⟩ := par_mem qs i
  simp only [queryPathsX, List.mem_append] at hz
  rcases hz with (hz | hz) | hz
  · exact path_ann x tc tree qs .prefixTranscript 0 _ h18 parentIdx_c1 _ rfl (by simp)
      (by simp only [Nat.zero_add]) L1 (fun s hs => query_slot qs i s (mem_q1 _ s hs)) P1 z hz
  · exact path_ann x tc tree qs .prefixTranscript (2*2^18+6) _ h18 parentIdx_c2 _ rfl rfl
      rfl L2 (fun s hs => query_slot qs i s (mem_q2 _ s hs)) P2 z hz
  · exact path_ann x tc tree qs .opening (10+2*2^18) _
      (lt_of_le_of_lt (Nat.div_le_self _ _) h18) parentIdx_fold _ rfl rfl
      rfl L3 (fun s hs => query_slot qs i s (mem_q3 _ s hs)) P3 z hz

/-- Every replay entry of the public publication is the precommit head or annotated. -/
theorem replay_ann (x : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv n : State) (tc : Reader40)
    (qs : List Nat) (tree : Block33 → Nat → State) (Dd : Full F E 10 64 22)
    (hqs : ∀ i, qs.getD i 0 < 2^18) (hacc : accepted40 tc = true) :
    ∀ z ∈ replayLogX x (pubOf50 gq rep ext qs tree Dd) variant pv n tc tree,
      z = ((ExtraFrame.precommit x.pubBytes variant pv n).address, tree .precommit 0) ∨
      Ann x.pubBytes.length (valOf tc tree) (KeyOK qs) z := by
  intro z hz
  simp only [replayLogX, List.mem_append] at hz
  rcases hz with ((ht | hl) | hf) | hh
  · right
    exact transcript_ann x ⟨pubOf50 gq rep ext qs tree Dd, transcriptAnswersX tc⟩ (valOf tc tree)
      (KeyOK qs) (fun i hi => answer_eq _ tc i hi) (fun i hi => hi)
      (.inr (.prefixTranscript, PModel.offset 18 18 + 0)) rfl
      (pub_slot qs _ (List.mem_append_left _ (by simp [rootValueSlots])))
      (sem_widths gq rep ext qs tree Dd _) (open_widths gq rep ext qs tree Dd _)
      (by rw [scanner_outcome]; exact accepted_some tc hacc) z ht
  · right
    simp only [leafReads10, List.mem_map] at hl
    obtain ⟨l, hl, rfl⟩ := hl
    simp only [openedLeaves10, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hl
    obtain ⟨q, hq, hl⟩ := hl
    obtain ⟨L1, L2, L3⟩ := opening_leaves gq rep ext x tc qs tree Dd q hq
    rcases hl with rfl | rfl | rfl
    · exact L1
    · exact L2
    · exact L3
  · right
    simp only [forestReadsX, List.mem_flatMap] at hf
    obtain ⟨q, hq, hz⟩ := hf
    exact opening_paths gq rep ext x tc qs tree Dd hqs q hq z hz
  · exact head_ann x variant pv n tc tree qs z hh

end Pub

/-! ### From keys to seed coordinates -/

def coordOf (qs : List Nat) : (key : Key) → KeyOK qs key → ReplayTC ⊕ PublicTR qs
  | .inl i, h => .inl ⟨transcriptCoordinateX i, transcript_mem i h⟩
  | .inr s, h => .inr ⟨s, by unfold publicTRPositions; exact List.mem_toFinset.mpr h⟩

theorem coord_val (t : ReplayTC → State) (qs : List Nat) (trv : PublicTR qs → State) :
    ∀ (key : Key) (hk : KeyOK qs key),
      valOf (publicTCReader t) (finiteReader (publicTRPositions qs) trv) key =
        Sum.elim t trv (coordOf qs key hk)
  | .inl i, h => by
    simp only [valOf, coordOf, Sum.elim_inl, publicTCReader, Prod.mk.eta,
      dif_pos (transcript_mem i h)]
  | .inr s, h => by
    have hm : (s.1, s.2) ∈ publicTRPositions qs := by
      unfold publicTRPositions; exact List.mem_toFinset.mpr h
    simp only [valOf, coordOf, Sum.elim_inr, finiteReader, dif_pos hm]

theorem coord_inj (qs : List Nat) :
    ∀ (k k' : Key) (hk : KeyOK qs k) (hk' : KeyOK qs k'), coordOf qs k hk = coordOf qs k' hk' → k = k'
  | .inl i, .inl j, hi, hj, h => by
    simp only [coordOf, Sum.inl.injEq, Subtype.mk.injEq] at h
    rw [tcx_inj i j hi hj h]
  | .inr s, .inr s', _, _, h => by
    simp only [coordOf, Sum.inr.injEq, Subtype.mk.injEq] at h
    rw [h]
  | .inl _, .inr _, _, _, h => by simp [coordOf] at h
  | .inr _, .inl _, _, _, h => by simp [coordOf] at h

/-- Bad event of one attempt seed: two distinct coordinates with one value, or a
coordinate equal to `w`. -/
def SeedBad (qs : List Nat) (t : ReplayTC → State) (trv : PublicTR qs → State) (w : State) : Prop :=
  (∃ c c' : ReplayTC ⊕ PublicTR qs, c ≠ c' ∧ Sum.elim t trv c = Sum.elim t trv c') ∨
    SeedVals qs t trv w

section PubSeed
variable {F E : Type} [Field F] [Field E]
  (gq : Public F E (SemanticChallenges22 F) 10 64 22) (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)

theorem public_incons (v : PublicView) (pv n : State) (t : ReplayTC → State)
    (trv : PublicTR (decodePublic40 (publicTCReader t)).queries → State)
    (Dd : Full F E 10 64 22) (hacc : accepted40 (publicTCReader t) = true) :
    let qs := (decodePublic40 (publicTCReader t)).queries
    let tree := finiteReader (publicTRPositions qs) trv
    Incons (replayLogX v.publicInput (pubOf50 gq rep ext qs tree Dd) v.variant pv n (publicTCReader t) tree) →
      SeedBad qs t trv
        (stateAt56 (ExtraFrame.precommit v.publicInput.pubBytes v.variant pv n).address 0) := by
  intro qs tree h
  have hL := replay_ann gq rep ext v.publicInput v.variant pv n (publicTCReader t) qs tree Dd
    (getD_lt _) hacc
  rcases incons_split _ _ _ _ _ (pre_head _ _ _ _) (pre_len _ _ _ _) _ hL h with
    ⟨k1, k2, o1, o2, ne, eq⟩ | ⟨k1, o1, eq⟩
  · left
    refine ⟨coordOf qs k1 o1, coordOf qs k2 o2, fun e => ne (coord_inj qs k1 k2 o1 o2 e), ?_⟩
    rw [← coord_val t qs trv k1 o1, ← coord_val t qs trv k2 o2]
    exact eq
  · right
    rw [coord_val t qs trv k1 o1] at eq
    unfold SeedVals
    cases hc : coordOf qs k1 o1 with
    | inl c => left; rw [hc] at eq; exact ⟨c, eq⟩
    | inr c => right; rw [hc] at eq; exact ⟨c, eq⟩

end PubSeed

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- The bad event of attempt seed `s` against the precommit word `w`. -/
def AttemptBad (s : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (w : State) : Prop :=
  SeedBad (decodePublic40 (publicTCReader s.tc)).queries s.tc s.tr w

/-- First 32 bytes of attempt k's precommit address (public input, variant, anchor
answer and that attempt's nonce). -/
def preWord (v : PublicView) (pv : State) (nonce : State) : State :=
  stateAt56 (ExtraFrame.precommit v.publicInput.pubBytes v.variant pv nonce).address 0

theorem attempt_incons (v : PublicView) (pc : PC50) (pv : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (o : Publication × List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id k seed = .inr (some o))
    (hi : Incons o.2) :
    AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint seed
      (preWord v pv (publicCoins pc k).1) := by
  unfold attemptDraw at h
  obtain ⟨hacc, y, hy⟩ := render_published _ _ _ _ _ _ _ o h
  have hacc' : accepted40 (publicTCReader seed.tc) = true := hacc
  subst hy
  exact public_incons g (canonicalRep22 base words tower) ext v pv (publicCoins pc k).1 seed.tc
    seed.tr _ hacc' hi

/-- An inconsistent released list forces the bad event of some attempt seed. -/
theorem draw_incons (v : PublicView) (pc : PC50) (pv : State)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (h : Incons (outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id tape))) :
    ∃ k : Fin PTOP.CallLawPivot.K,
      AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint (tape k)
        (preWord v pv (publicCoins pc k.val).1) := by
  unfold callDraw callOutcome at h
  cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id) retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rw [ho] at h; simp [modelOutput31, outputReads62, Incons] at h
  | some r =>
    obtain ⟨i, out⟩ := r
    rw [ho] at h
    have hstep := runRetry_at _ _ _ _ _ i out ho
    rw [Nat.zero_add] at hstep
    cases out with
    | inl tag => simp [modelOutput31, outputReads62, Incons] at h
    | inr op =>
      cases op with
      | none => simp [modelOutput31, outputReads62, Incons] at h
      | some o =>
        simp only [modelOutput31, outputReads62] at h
        exact ⟨i, attempt_incons pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc pv i.val (tape i) o hstep h⟩

end Simulator
end ManySpend.SimCons
end

#print axioms ManySpend.SimCons.transcript_ann
#print axioms ManySpend.SimCons.parent_ann
#print axioms ManySpend.SimCons.path_ann
#print axioms ManySpend.SimCons.head_ann
#print axioms ManySpend.SimCons.records_width
#print axioms ManySpend.SimCons.sem_widths
#print axioms ManySpend.SimCons.open_widths
#print axioms ManySpend.SimCons.opening_leaves
#print axioms ManySpend.SimCons.opening_paths
#print axioms ManySpend.SimCons.replay_ann
#print axioms ManySpend.SimCons.coord_val
#print axioms ManySpend.SimCons.coord_inj
#print axioms ManySpend.SimCons.public_incons
#print axioms ManySpend.SimCons.attempt_incons
#print axioms ManySpend.SimCons.draw_incons
