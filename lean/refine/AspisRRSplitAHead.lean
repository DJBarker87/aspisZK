import AspisRRSplitAProv

/-! Delivery-classified B2 transcript & head discharge ("Option A").

Head case (target 3):
- Attempt-binding frames are never read by the verifier (`binding_unread` / `read_not_binding`).
- Transcript start frames never equal precommit frames (`start_ne_precommit`, despite both
  starting with byte 85).
- A new-statement verifier can hit a delivered call's precommit address ONLY via a row
  `absorb` frame (`head_read_is_row`), which requires its preceding duplex state `s` to
  satisfy `(bytes s).take 30 = preDomain`.
- By minimum-patched-index descent in `rowsLog` (`rowsLog_contact_splitA`), any contact with
  a delivered call's transcript OR head patch reduces to:
  `TargetHit (tgt d) lane ∨ PrecommitPrefixHit lane ∨ WithheldPatchFailureC` (B3),
  where `PrecommitPrefixHit` has lazy mass `≤ Nr * 65536 / |State| = Nr / 2^240`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.SplitA
open FS FS2 FS2.Duplex AspisR1
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealDelivered
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealKSBridge AspisRR.RealReuse AspisRR.RealReuseKS
open AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3 AspisRR.BlitzB2a AspisRR.Round77 AspisRR.Round222
open AspisRR.BlitzB2d (TranscriptShape BindingShape AbsorbShape VerifierShape preDomain
  aliasPublic precommit_length binding_domain start_ne_precommit read_not_binding
  verifier_reads verifierShape_head_absorb transcript_coverage)
open AspisRR.BlitzBoundary (mapProg extPub)
open AspisRR.BlitzAll4 AspisRR.BlitzAll5
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1.OraclePortStoredExperimentC4
open AspisR1.BinCombinedMerkleCollision
open AspisRR.RealCaseR (Req EventAt ValidReq kernelC)
attribute [local instance] Classical.propDecidable

/-! ### 1. Precommit predecessor prefix extraction -/

private theorem row_ordered_precommit (x : AspisRR.Public) (L : List (Bytes × State)) (root : State)
    (pl : Nat → Bytes) (i : Nat) (q : Bytes) (u : State)
    (read : L[i]? = some (q, u)) (row : RowRead x L root pl i q u)
    (y : AspisRR.Public) (v : Fin 256) (dg n : State)
    (hpre : q = Fixed.precommitAddress y v dg n) :
    ∃ j a s, j < i ∧ L[j]? = some (a, s) ∧ BinRawByteCollisionTargets.fixed 0 q = some s := by
  rcases row with ⟨m, _, chain⟩ | ⟨s, m, j, eq, _, earlier, chain⟩
  · cases chain with
    | start j s h =>
      have hq : q = Fixed.semanticStartAddress x root := congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      exact (start_ne_precommit x y root dg n v (hq.symm.trans hpre)).elim
    | step m j k s t prior earlier bound h =>
      have eq : q = producingInput x root pl (m + 1) s := congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      obtain ⟨a, ha⟩ := chain_idx prior
      have hne55 : m + 1 ≠ 55 := by
        intro h55
        rw [h55, AspisRR.Round220.producing_reseed] at eq
        have hlen := congrArg List.length (eq.symm.trans hpre)
        rw [precommit_length] at hlen
        simp [RawTranscriptFrameBytes.reseed, RawTranscriptFrameBytes.openingDomain, bytes_length] at hlen
        omega
      refine ⟨j, a, s, earlier, ha, ?_⟩
      rw [eq]
      apply BinRawByteCollisionTargets.prefix_of_take
      simp only [producingInput, if_neg (Nat.succ_ne_zero m), if_neg hne55]
      split_ifs <;>
        simp [RawTranscriptFrameBytes.rowZero, RawTranscriptFrameBytes.absorb,
          Fixed.advanceInput, List.append_assoc, List.take_append, bytes_length]
    | resume32 m j k s t prior selected earlier h =>
      have eq : q = producingInput x root pl 73 s := congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      obtain ⟨a, ha⟩ := chain_idx prior
      refine ⟨j, a, s, earlier, ha, ?_⟩
      rw [eq]
      apply BinRawByteCollisionTargets.prefix_of_take
      simp [producingInput, RawTranscriptFrameBytes.absorb, List.append_assoc, List.take_append, bytes_length]
  · obtain ⟨a, ha⟩ := chain_idx chain
    refine ⟨j, a, s, earlier, ha, ?_⟩
    rw [eq]
    exact BinRawByteCollisionTargets.fixed_frame 0 [] s [1] rfl

private theorem fixed0_precommit_prefix (y : AspisRR.Public) (v : Fin 256) (dg n s : State)
    (h : BinRawByteCollisionTargets.fixed 0 (Fixed.precommitAddress y v dg n) = some s) :
    (bytes s).take 30 = preDomain := by
  let q := Fixed.precommitAddress y v dg n
  have hlen32 : 32 ≤ q.length := by
    have := precommit_length y v dg n
    dsimp only [q]; omega
  let s0 : State := fun idx => q[idx.val]'(by have := idx.isLt; omega)
  have hbytes : bytes s0 = q.take 32 := by
    apply List.ext_getElem
    · simp [bytes_length, List.length_take, hlen32]
    · intro k hk1 hk2
      have hk32 : k < 32 := by rw [bytes_length] at hk1; exact hk1
      change (List.ofFn s0)[k]'(by rw [List.length_ofFn]; exact hk32) = (q.take 32)[k]'hk2
      rw [List.getElem_ofFn, List.getElem_take]
  have hf0 : BinRawByteCollisionTargets.fixed 0 q = some s0 :=
    BinRawByteCollisionTargets.prefix_of_take q s0 hbytes.symm
  have hseq : s = s0 := Option.some.inj (h.symm.trans hf0)
  rw [hseq, hbytes, List.take_take, Nat.min_eq_left (by omega)]
  change (preDomain ++ (y.pubBytes ++ ([v] ++ Fixed.contextBytes dg n))).take 30 = preDomain
  have hpd : preDomain.length = 30 := by decide
  rw [List.take_append_of_le_length (by omega), ← hpd, List.take_length]

/-! ### 2. Delivery-classified target cover and unified `rowsLog` descent -/

/-- Non-head transcript patch points installed by delivered successful calls in `J`.
For the auxiliary provider, this is a subset of the 115 transcript patches of delivered calls. -/
def DeliveredTranscriptPoint {Publication Request Ctx : Type}
    (J : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State))
    (q : Bytes) : Prop :=
  ∃ k, ShownByD J k ∧ InstalledBy J k q ∧ TranscriptShape40 q ∧ ¬ HeadShape BindingShape q

/-- Fixed target cover for non-head transcript patches of delivered calls (replaces
`FixedShownTargetCoverP`; `exposed` plays no part, and head/root patches are excluded). -/
def FixedDeliveredTargetCoverP
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
    ParsedTargetCover (DeliveredTranscriptPoint (simJournal RP E ctx C {d with oracle := H})) (tgt d)

section SplitA
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)

/-- Core minimum-patched-index descent in `rowsLog`: if an accepted failing submission's
40-row transcript log contains ANY patched read, then either:
- a raw oracle read hit `T` (covered transcript predecessor),
- a raw oracle read hit `preDomain` (`PrecommitPrefixHit`, precommit head predecessor), or
- the verifier met a patch of a withheld or failed call (`WithheldPatchFailureC`, B3). -/
theorem rowsLog_contact_splitA {O : Type}
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RP toIn)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (lane : LView Bytes State O)
    (T : List State)
    (cover : ParsedTargetCover (DeliveredTranscriptPoint (simJournal RP E ctx C {d with oracle := H})) T)
    (c : Coins) (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (hf : FailAtC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) pos j pub)
    (segment : VerifierSegmentAtP RP.base D toIn H (simJournal RP E ctx C {d with oracle := H}) pos j pub ps)
    (accepted : (eval (effective ps H) (AspisR33.HitMass.verifier D dsep (toIn pub))).2 = true)
    (embed : ∀ a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst,
      findPatch ps a = none → (a, H a) ∈ lane.1)
    (hhas : ∃ q u, (q, u) ∈ rowsLog D (effective ps H) (toIn pub) ∧ findPatch ps q ≠ none) :
    TargetHit T lane ∨ PrecommitPrefixHit lane ∨
    WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) := by
  let J := simJournal RP E ctx C {d with oracle := H}
  let L := rowsLog D (effective ps H) (toIn pub)
  have hex : ∃ idx : Nat, ∃ q u, L[idx]? = some (q, u) ∧ findPatch ps q ≠ none := by
    obtain ⟨q, u, hmem, hne⟩ := hhas
    obtain ⟨idx, hget⟩ := List.getElem?_of_mem hmem
    exact ⟨idx, q, u, hget, hne⟩
  let i₀ := Nat.find hex
  have hi₀ : ∃ q u, L[i₀]? = some (q, u) ∧ findPatch ps q ≠ none := Nat.find_spec hex
  have hmin : ∀ j₀ < i₀, ∀ a₀ s₀, L[j₀]? = some (a₀, s₀) → findPatch ps a₀ = none := by
    intro j₀ hj₀ a₀ s₀ hget
    by_contra hne
    exact Nat.find_min hex hj₀ ⟨a₀, s₀, hget, hne⟩
  obtain ⟨q₀, u₀, hget₀, hne₀⟩ := hi₀
  have hmem₀ : (q₀, u₀) ∈ L := List.mem_of_getElem? hget₀
  have hver₀ : q₀ ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst := by
    obtain ⟨tail, htail⟩ := verifier_rows_split D (effective ps H) (toIn pub)
    rw [htail]
    exact List.mem_map.mpr ⟨(q₀, u₀), List.mem_append_left _ hmem₀, rfl⟩
  have htr40 : TranscriptShape40 q₀ := rowsLog_transcript40 D (effective ps H) (toIn pub) (q₀, u₀) hmem₀
  cases hfind₀ : findPatch ps q₀ with
  | none => exact (hne₀ hfind₀).elim
  | some pair =>
    obtain ⟨ans₀, owner₀⟩ := pair
    have marker₀ : Aux.patchedRead (.verifier j) q₀ owner₀ ∈ auxOf J :=
      segment_patch_marker_pub RP.base D toIn H J pos j pub ps segment q₀ ans₀ owner₀ hver₀ hfind₀
    by_cases hsh : ShownByD J owner₀
    · obtain ⟨shown, hdel⟩ := hsh
      have hinst₀ : InstalledBy J owner₀ q₀ :=
        patchedRead_implies_installed RP E ctx C {d with oracle := H} (.verifier j) q₀ owner₀ marker₀
      have hgr := delivered_patch_grammar_journal RP E ctx toIn hgram C {d with oracle := H}
        owner₀ shown q₀ hdel hinst₀
      have hnotRoot : ¬ RootShape q₀ := transcriptShape40_not_root q₀ htr40
      obtain ⟨root, _, _, classified, _⟩ :=
        verifier_rows_chained D (toIn pub).stored (effective ps H) (toIn pub).statement (toIn pub).proof
          (accepted_rowShape_sep D _ (toIn pub) accepted)
      have hrow₀ := classified i₀ q₀ u₀ hget₀
      by_cases hhead : HeadShape BindingShape q₀
      · have hnotBind : ¬ BindingShape q₀ :=
          read_not_binding q₀ (transcriptShape40_imp_readShape q₀ htr40)
        rcases hhead with ⟨x_k, v, dg, n, hpre⟩ | hb
        · obtain ⟨j₀, a₀, s₀, hjlt, hgeta, hfix⟩ :=
            row_ordered_precommit (toIn pub).statement L root _ i₀ q₀ u₀ hget₀ hrow₀ x_k v dg n hpre
          have hraw₀ : findPatch ps a₀ = none := hmin j₀ hjlt a₀ s₀ hgeta
          have hmema : (a₀, s₀) ∈ L := List.mem_of_getElem? hgeta
          have hcons : s₀ = H a₀ := by
            have hc := FS.eval_consistent (effective ps H) _ (a₀, s₀) hmema
            simpa only [effective, hraw₀] using hc
          have hvera : a₀ ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst := by
            obtain ⟨tail, htail⟩ := verifier_rows_split D (effective ps H) (toIn pub)
            rw [htail]
            exact List.mem_map.mpr ⟨(a₀, s₀), List.mem_append_left _ hmema, rfl⟩
          have hemb : (a₀, H a₀) ∈ lane.1 := embed a₀ hvera hraw₀
          have hpre30 : (bytes (H a₀)).take 30 = preDomain :=
            fixed0_precommit_prefix x_k v dg n (H a₀) (by rw [← hcons, ← hpre]; exact hfix)
          exact Or.inr (Or.inl ⟨(a₀, H a₀), hemb, hpre30⟩)
        · exact (hnotBind hb).elim
      · have hf40 : TranscriptFrame40 (toIn shown).statement q₀ := by
          rcases hgr with h1 | h2 | h3
          · exact h1
          · exact (hhead h2).elim
          · exact (hnotRoot h3).elim
        rcases row_ordered (toIn pub).statement L root _ i₀ q₀ u₀ hget₀ hrow₀ with
          hstart | ⟨j₀, a₀, s₀, hjlt, hgeta, r, hr⟩
        · have eqBytes := initial_contact_binds (toIn pub).statement (toIn shown).statement root
            (frame40_frame _ _ (hstart ▸ hf40))
          obtain ⟨_, s, hs, fresh, _⟩ := hf
          exfalso
          apply fresh
          rw [deliveredBook_visible]
          apply List.mem_filterMap.mpr
          refine ⟨RP.base.publicationStatement shown, ?_, ?_⟩
          · exact List.mem_filterMap.mpr ⟨.event (.replyReturned owner₀ (some shown) true), hdel, rfl⟩
          · rw [hstmt pub] at hs
            rw [hstmt shown, ← parser (toIn pub).statement (toIn shown).statement eqBytes]
            exact hs
        · have hraw₀ : findPatch ps a₀ = none := hmin j₀ hjlt a₀ s₀ hgeta
          have hmema : (a₀, s₀) ∈ L := List.mem_of_getElem? hgeta
          have hcons : s₀ = H a₀ := by
            have hc := FS.eval_consistent (effective ps H) _ (a₀, s₀) hmema
            simpa only [effective, hraw₀] using hc
          have hvera : a₀ ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst := by
            obtain ⟨tail, htail⟩ := verifier_rows_split D (effective ps H) (toIn pub)
            rw [htail]
            exact List.mem_map.mpr ⟨(a₀, s₀), List.mem_append_left _ hmema, rfl⟩
          have hemb : (a₀, H a₀) ∈ lane.1 := embed a₀ hvera hraw₀
          have hdtp : DeliveredTranscriptPoint J q₀ :=
            ⟨owner₀, ⟨shown, hdel⟩, hinst₀, htr40, hhead⟩
          exact Or.inl ⟨(a₀, H a₀), hemb, hcons ▸ cover q₀ hdtp r s₀ hr⟩
    · exact Or.inr (Or.inr ⟨pos, j, pub, hf, q₀, owner₀, marker₀, hsh⟩)

/-- Head case under delivery classification: any verifier contact with a delivered call's
head-class patch (attempt-binding is impossible; precommit forces an absorb read in `rowsLog`)
reduces to `TargetHit ∨ PrecommitPrefixHit ∨ WithheldPatchFailureC`. -/
theorem head_split_splitA
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RP toIn)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (pad : Input) (k : Nat)
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (T : List State)
    (cover : ParsedTargetCover (DeliveredTranscriptPoint (simJournal RP E ctx C {d with oracle := H})) T)
    (c : Coins)
    (failure : ShownKindFailureD RP V RelS (extPub toIn D c) clsAll5 .head
      (simJournal RP E ctx C {d with oracle := H})) :
    TargetHit T (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    PrecommitPrefixHit (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) := by
  let J := simJournal RP E ctx C {d with oracle := H}
  obtain ⟨pos, j, pub, hf, q, owner, hp, _, hhead⟩ := failure
  obtain ⟨ps, segment⟩ := simJournal_segment_pub D toIn RP E ctx hver C {d with oracle := H} pos j pub hf.1
  have raw := rawJournalEmbedding_ks_pub RP E ctx D toIn hver C d H pad k pos j pub hf.1 budget
  obtain ⟨accepted, read, embed⟩ := segment_model_receipt_pub RP.base D toIn H J pos j pub ps q owner _ segment hf.1 hp raw
  have hrow : q ∈ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst :=
    head_read_is_row D (effective ps H) (toIn pub) q read hhead
  obtain ⟨⟨q', u⟩, hmem, rfl⟩ := List.mem_map.mp hrow
  have hne : findPatch ps q' ≠ none :=
    segment_patched_find_pub RP.base D toIn H J pos j pub ps q' owner segment hp
  exact rowsLog_contact_splitA RP E V ctx D toIn C hstmt parser hgram d H _ T cover c pos j pub ps
    hf segment accepted embed ⟨q', u, hmem, hne⟩

/-- Unified non-root discharge for ANY delivered-call patch contact (`ShownReuseFailureD`):
either `TargetHit ∨ PrecommitPrefixHit ∨ WithheldPatchFailureC` (covering both transcript and
head patches), or `ShownKindFailureD ... clsAll5 .root`. -/
theorem shownReuseD_split_splitA
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RP toIn)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (pad : Input) (k : Nat)
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (T : List State)
    (cover : ParsedTargetCover (DeliveredTranscriptPoint (simJournal RP E ctx C {d with oracle := H})) T)
    (c : Coins)
    (failure : ShownReuseFailureD RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H})) :
    TargetHit T (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    PrecommitPrefixHit (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) ∨
    ShownKindFailureD RP V RelS (extPub toIn D c) clsAll5 .root (simJournal RP E ctx C {d with oracle := H}) := by
  let J := simJournal RP E ctx C {d with oracle := H}
  obtain ⟨pos, j, pub, hf, q, owner, hp, hsh⟩ := failure
  obtain ⟨shown, hdel⟩ := hsh
  have hinst := patchedRead_implies_installed RP E ctx C {d with oracle := H} (.verifier j) q owner hp
  rcases delivered_patch_grammar_journal RP E ctx toIn hgram C {d with oracle := H}
      owner shown q hdel hinst with hf40 | hhead | hroot
  · obtain ⟨ps, segment⟩ := simJournal_segment_pub D toIn RP E ctx hver C {d with oracle := H} pos j pub hf.1
    have raw := rawJournalEmbedding_ks_pub RP E ctx D toIn hver C d H pad k pos j pub hf.1 budget
    obtain ⟨accepted, read, embed⟩ := segment_model_receipt_pub RP.base D toIn H J pos j pub ps q owner _ segment hf.1 hp raw
    have hrow : q ∈ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst :=
      frame40_read_is_row D (effective ps H) (toIn pub) q read (toIn shown).statement hf40
    obtain ⟨⟨q', u⟩, hmem, rfl⟩ := List.mem_map.mp hrow
    have hne : findPatch ps q' ≠ none :=
      segment_patched_find_pub RP.base D toIn H J pos j pub ps q' owner segment hp
    rcases rowsLog_contact_splitA RP E V ctx D toIn C hstmt parser hgram d H _ T cover c pos j pub ps
        hf segment accepted embed ⟨q', u, hmem, hne⟩ with hit | pre | hid
    · exact Or.inl hit
    · exact Or.inr (Or.inl pre)
    · exact Or.inr (Or.inr (Or.inl hid))
  · rcases head_split_splitA RP E V ctx D toIn C hver hstmt parser hgram d H pad k budget T cover c
        ⟨pos, j, pub, hf, q, owner, hp, ⟨shown, hdel⟩, hhead⟩ with hit | pre | hid
    · exact Or.inl hit
    · exact Or.inr (Or.inl pre)
    · exact Or.inr (Or.inr (Or.inl hid))
  · exact Or.inr (Or.inr (Or.inr ⟨pos, j, pub, hf, q, owner, hp, ⟨shown, hdel⟩, hroot⟩))

/-! ### 3. Four-event lazy averaging and fresh-failure bound under delivery classification -/

def ShownReuseNHD
    (J : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State)) (c : Coins) : Prop :=
  ShownReuseFailureD RP V RelS (extPub toIn D c) J ∧
  ¬ WithheldPatchFailureC RP V RelS (extPub toIn D c) J

def ShownRootNHD
    (J : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State)) (c : Coins) : Prop :=
  ShownKindFailureD RP V RelS (extPub toIn D c) clsAll5 .root J ∧
  ¬ WithheldPatchFailureC RP V RelS (extPub toIn D c) J

def RootInclusionNHD {O : Type}
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownRootNHD RP V D toIn (simJournal RP E ctx C {d with oracle := H}) c →
      (∃ j, EventAt (sel d) iv Q [] j (eval H (prog d))) ∨
      Coll iv Q (eval H (prog d)) ∨
      TargetHit (tgt d) (eval H (prog d)) ∨
      PrecommitPrefixHit (eval H (prog d))

private theorem mass_le_lazy4 {O : Type} (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (olaw : HonestCall.Law (Bytes → State)) (hI : OracleResample law olaw)
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (ev : Draw Secrets Bytes State Seed → Prop)
    (E1 E2 E3 E4 : Draw Secrets Bytes State Seed → LView Bytes State O → Prop)
    (B1 B2 B3 B4 : ℚ)
    (hincl : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, ev { d with oracle := H } →
      E1 d (eval H (prog d)) ∨ E2 d (eval H (prog d)) ∨ E3 d (eval H (prog d)) ∨ E4 d (eval H (prog d)))
    (h1 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E1 d v)) ≤ B1)
    (h2 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E2 d v)) ≤ B2)
    (h3 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E3 d v)) ≤ B3)
    (h4 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E4 d v)) ≤ B4) :
    law.mass ev ≤ B1 + B2 + B3 + B4 := by
  rw [hI ev]
  have key : ∀ z ∈ law.weights, olaw.mass (fun H => ev { z.1 with oracle := H }) ≤ B1 + B2 + B3 + B4 := by
    intro z hz
    have hm : z.1 ∈ law.weights.map Prod.fst := List.mem_map.2 ⟨z, hz, rfl⟩
    have a0 := mass_mono olaw (fun H => ev { z.1 with oracle := H })
      (fun H => E1 z.1 (eval H (prog z.1)) ∨ E2 z.1 (eval H (prog z.1)) ∨
        E3 z.1 (eval H (prog z.1)) ∨ E4 z.1 (eval H (prog z.1)))
      (fun H h => hincl z.1 hm H h)
    have a1 := mass_or_le olaw (fun H => E1 z.1 (eval H (prog z.1)))
      (fun H => E2 z.1 (eval H (prog z.1)) ∨ E3 z.1 (eval H (prog z.1)) ∨ E4 z.1 (eval H (prog z.1)))
    have a2 := mass_or_le olaw (fun H => E2 z.1 (eval H (prog z.1)))
      (fun H => E3 z.1 (eval H (prog z.1)) ∨ E4 z.1 (eval H (prog z.1)))
    have a3 := mass_or_le olaw (fun H => E3 z.1 (eval H (prog z.1))) (fun H => E4 z.1 (eval H (prog z.1)))
    have e1 := hG z.1 hm (E1 z.1)
    have e2 := hG z.1 hm (E2 z.1)
    have e3 := hG z.1 hm (E3 z.1)
    have e4 := hG z.1 hm (E4 z.1)
    have b1 := h1 z.1 hm
    have b2 := h2 z.1 hm
    have b3 := h3 z.1 hm
    have b4 := h4 z.1 hm
    linarith
  calc _ ≤ (law.weights.map Prod.snd).sum * (B1 + B2 + B3 + B4) :=
        wsum_le (B1 + B2 + B3 + B4) law.weights (fun d => olaw.mass (fun H => ev { d with oracle := H }))
          law.nonnegative key
    _ = B1 + B2 + B3 + B4 := by rw [law.normalized, one_mul]

private theorem cmean_le_lazy4 {O : Type} (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (olaw : HonestCall.Law (Bytes → State)) (hI : OracleResample law olaw)
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (ev : Coins → Draw Secrets Bytes State Seed → Prop)
    (E1 E2 E3 E4 : Draw Secrets Bytes State Seed → LView Bytes State O → Prop)
    (B1 B2 B3 B4 : ℚ)
    (hincl : ∀ c, ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, ev c { d with oracle := H } →
      E1 d (eval H (prog d)) ∨ E2 d (eval H (prog d)) ∨ E3 d (eval H (prog d)) ∨ E4 d (eval H (prog d)))
    (h1 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E1 d v)) ≤ B1)
    (h2 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E2 d v)) ≤ B2)
    (h3 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E3 d v)) ≤ B3)
    (h4 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E4 d v)) ≤ B4) :
    cmean (fun c => law.mass (ev c)) ≤ B1 + B2 + B3 + B4 := by
  calc cmean (fun c => law.mass (ev c)) ≤ cmean (fun _ : Coins => B1 + B2 + B3 + B4) :=
        cmean_mono (fun c => mass_le_lazy4 law olaw hI prog hG (ev c) E1 E2 E3 E4 B1 B2 B3 B4 (hincl c) h1 h2 h3 h4)
    _ = B1 + B2 + B3 + B4 := cmean_const _

/-- Fresh-failure bound under delivery classification, paying `TargetHit` and
`PrecommitPrefixHit` only ONCE across transcript, head, and root. -/
theorem third_wave_fresh_bound_splitA
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RP toIn)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (targets : Draw Secrets Bytes State Seed → List State)
    (cover : FixedDeliveredTargetCoverP RP E ctx law C targets)
    (pad : Draw Secrets Bytes State Seed → Input) (k N : Nat)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (beta B1 B3 : ℚ)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] [])).1.length ≤ N)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []) targets beta)
    (hRt : RootInclusionNHD RP E V ctx D toIn C law
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []) sel iv N targets)
    (h1 : cmean (fun c : Coins => law.mass (fun d => VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤ B1)
    (h3 : cmean (fun c : Coins => law.mass (fun d => WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤ B3) :
    cmean (fun c : Coins => law.mass (fun d => FreshFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤
      B1 + ((N : ℚ) * kernelC 264 + kappa N + beta + (N : ℚ) * 65536 / Fintype.card State) + B3 := by
  let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []
  have hb2 : cmean (fun c : Coins => law.mass (fun d =>
      ShownReuseNHD RP V D toIn (simJournal RP E ctx C d) c)) ≤
        (N : ℚ) * kernelC 264 + kappa N + beta + (N : ℚ) * 65536 / Fintype.card State := by
    apply cmean_le_lazy4 law olaw hI prog hG
      (fun c d => ShownReuseNHD RP V D toIn (simJournal RP E ctx C d) c)
      (fun d v => ∃ j, EventAt (sel d) iv N [] j v)
      (fun _ v => Coll iv N v)
      (fun d v => TargetHit (targets d) v)
      (fun _ v => PrecommitPrefixHit v)
      ((N : ℚ) * kernelC 264) (kappa N) beta ((N : ℚ) * 65536 / Fintype.card State)
    · intro c d hd H hnh
      rcases shownReuseD_split_splitA RP E V ctx D toIn C hver hstmt parser hgram
          d H (pad d) k (budget d hd H) (targets d) (cover d hd H) c hnh.1 with
          hit | pre | hid | rt
      · exact Or.inr (Or.inr (Or.inl hit))
      · exact Or.inr (Or.inr (Or.inr pre))
      · exact (hnh.2 hid).elim
      · exact hRt d hd H c ⟨rt, hnh.2⟩
    · intro d hd; exact caseR_lazy (sel d) iv N (hvalid d) (prog d) (hcount d hd)
    · intro d hd; exact coll_lazy iv N (prog d) (hcount d hd)
    · exact hTgt
    · intro d hd; exact precommitPrefixHit_lazy (prog d) N (hcount d hd)
  have hs : ∀ c : Coins, law.mass (fun d => FreshFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) ≤
      law.mass (fun d => VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) +
      law.mass (fun d => ShownReuseNHD RP V D toIn (simJournal RP E ctx C d) c) +
      law.mass (fun d => WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) := by
    intro c
    have hpt : ∀ d, FreshFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d) →
        VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d) ∨
        ShownReuseNHD RP V D toIn (simJournal RP E ctx C d) c ∨
        WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d) := by
      intro d hf
      by_cases hhid : WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)
      · exact Or.inr (Or.inr hhid)
      · rcases split3D RP V RelS (extPub toIn D c) _ hf with vp | sh | hid
        · exact Or.inl vp
        · exact Or.inr (Or.inl ⟨sh, hhid⟩)
        · exact (hhid hid).elim
    have h0 := mass_mono law _ _ hpt
    have ha := mass_or_le law
      (fun d => VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))
      (fun d => ShownReuseNHD RP V D toIn (simJournal RP E ctx C d) c ∨
        WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))
    have hb := mass_or_le law
      (fun d => ShownReuseNHD RP V D toIn (simJournal RP E ctx C d) c)
      (fun d => WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))
    linarith
  have hm := cmean_mono hs
  simp only [cmean_add] at hm
  linarith

end SplitA
end AspisRR.SplitA

set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.rowsLog_contact_splitA
#print axioms AspisRR.SplitA.rowsLog_contact_splitA
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.head_split_splitA
#print axioms AspisRR.SplitA.head_split_splitA
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.shownReuseD_split_splitA
#print axioms AspisRR.SplitA.shownReuseD_split_splitA
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.third_wave_fresh_bound_splitA
#print axioms AspisRR.SplitA.third_wave_fresh_bound_splitA
end
