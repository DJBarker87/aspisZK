import AspisRRFixBRoot
import AspisRRSeamGeneric

/-! FixD root repair:
(1) `ProviderRootDataCleanS`: same as `ProviderRootDataCleanD`, with conjunct 4 additionally
    guarded by `subEvents (entries (journalBeforeCall owner J)) < kSub`.
(2) `providerRootDataCleanS_of_D`: `ProviderRootDataCleanD` implies `ProviderRootDataCleanS`.
(3) `subEvents_beforeCall_lt_of_segment_patchedRead`: whenever a verifier segment meets a patch
    from `own` under `subEvents ≤ kSub`, `subEvents (entries (journalBeforeCall own J)) < kSub`.
(4) Re-proves the `AspisRRMergeARoot` and `AspisRRFixBRoot` consumers (`constructed_source_checks_*`,
    `constructed_decode_at_*`, `rootInclusionNHD7_constructed_fixD`, `rootInclusion_fixD`)
    from `ProviderRootDataCleanS`. -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixD
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3 AspisRR.BlitzB2cW4
open AspisRR.BlitzB2a AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3
open AspisRR.BlitzB2d (TranscriptShape BindingShape AbsorbShape VerifierShape preDomain
  aliasPublic precommit_length binding_domain start_ne_precommit read_not_binding
  verifier_reads verifierShape_head_absorb transcript_coverage)
open AspisRR.BlitzBoundary (mapProg extPub)
open AspisRR.BlitzAll4 AspisRR.BlitzAll5
open AspisRR.SplitA AspisRR.MergeA AspisRR.FixB
open AspisRR.BlitzAll7 (journalBeforeCall patchesBeforeCall NoEarlierBelowRootPatch rawScannerInside_mono)
open AspisRR.Seam.Generic (subEvents_beforeCall_lt_of_installed_before_sub)
open AspisRR.RealCaseR AspisRR.Round116.CachedScanner AspisRR.RealReuseKS
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
  AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse
  AspisRR.RealSwap
open AspisR1.BinCombinedMerkleCollision (Coll kappa)
attribute [local instance] Classical.propDecidable

/-! ### 1. Submission-guarded `ProviderRootDataCleanS` and implication from `D` -/

section Defs
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)
variable (pad : Input) (kSub : Nat)
variable (tgt : Draw Secrets Bytes State Seed → List State)

/-- Submission-guarded root-call invariant: identical to `ProviderRootDataCleanD` except
conjunct 4 is additionally guarded by `subEvents (entries (journalBeforeCall owner J)) < kSub`. -/
def ProviderRootDataCleanS
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
    let dH := { d with oracle := H }
    let J := simJournal RPL E ctx C dH
    ShownByD J owner →
    InstalledBy J owner addr →
    RootShape addr →
    let rc := call dH H owner addr
    addr = node rc.left.root rc.right.root ∧
    Opening.ProviderReadsOwnPaths node rc.oracle rc.ownPaths (rc.auxiliary.map Prod.fst) ∧
    (∀ av ∈ rc.auxiliary, av.2 = rc.oracle av.1) ∧
    (subEvents (entries (journalBeforeCall owner J)) < kSub →
      NoEarlierBelowRootPatch (patchesBeforeCall J owner) rc →
      ∀ p ∈ rc.ownPaths, ∀ a ∈ p.reads node rc.oracle,
        (a, rc.oracle a) ∈ (eval H (progOf RPL E ctx D toIn C pad kSub d)).1) ∧
    ProviderFrontierResidual rc.left rc.right rc.auxiliary (tgt d) ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.left ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.right ∧
    ProviderOpenedPositionsResidual rc.root rc.left rc.right rc.opened ∧
    rc.opened.card ≤ 22

theorem providerRootDataCleanS_of_D
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (h : ProviderRootDataCleanD RPL E ctx D toIn law C pad kSub tgt call) :
    ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub tgt call := by
  intro d hd H owner addr
  dsimp only
  intro hshown hinst hroot
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h d hd H owner addr hshown hinst hroot
  exact ⟨h1, h2, h3, fun _ => h4, h5, h6, h7, h8, h9⟩

end Defs

/-! ### 2. Prefix provenance: a verifier patched read implies `subEvents < kSub` before owner -/

section PrefixProvenance
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

private theorem findPatch_mem' [DecidableEq Q] (ps : List (Q × A × Nat)) (q : Q) (a : A) (k : Nat)
    (h : findPatch ps q = some (a, k)) : (q, a, k) ∈ ps := by
  induction ps with
  | nil => simp [findPatch] at h
  | cons hd tl ih =>
    rcases hd with ⟨q', a', k'⟩
    simp only [findPatch] at h
    split_ifs at h with he
    · subst he; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private theorem install_no_patchedRead' [DecidableEq Q] (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    ∀ o q k, Aux.patchedRead o q k ∉ (install owner p s).2 := by
  induction p generalizing s with
  | nil => intro o q k h; simp [install] at h
  | cons hd tl ih =>
    rcases hd with ⟨q', a'⟩
    intro o q k h
    simp only [install, List.mem_cons] at h
    rcases h with h | h
    · cases h
    · exact ih _ o q k h

private theorem install_patches_mem' [DecidableEq Q] (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    ∀ q a k, (q, a, k) ∈ (install owner p s).1.patches →
      (q, a, k) ∈ s.patches ∨ (k = owner ∧ Aux.patch owner q a .installed ∈ (install owner p s).2) := by
  induction p generalizing s with
  | nil => intro q a k h; exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨q', a'⟩
    intro q a k h
    simp only [install] at h ⊢
    rcases ih _ q a k h with h' | ⟨rfl, hmem⟩
    · cases hc : classify s q' with
      | installed =>
        rw [hc] at h'
        simp only [List.mem_cons, Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, rfl, rfl⟩ | h'
        · exact Or.inr ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inl h'
      | readBefore o => rw [hc] at h'; exact Or.inl h'
      | patchedBefore o => rw [hc] at h'; exact Or.inl h'
    · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hmem⟩

private theorem auxOf_map_inr' (l : List (Aux Q A)) :
    auxOf (l.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [auxOf, ih]

/-- Prefix provenance for `PTrace.runFrom`: any `Aux.patchedRead o q k` appearing in a prefix
`pre` of `(T.runFrom H s).journal` comes either from `s.patches` or from an `.installed` event
already inside `auxOf pre`. -/
theorem runFrom_patchedRead_prefix_mem [DecidableEq Q] {R : Type} (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A)
    (pre post : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (hEq : (T.runFrom H s).journal = pre ++ post)
    (o : Origin) (q : Q) (k : Nat)
    (hmem : Aux.patchedRead o q k ∈ auxOf pre) :
    (∃ a, (q, a, k) ∈ s.patches) ∨ (∃ a, Aux.patch k q a .installed ∈ auxOf pre) := by
  induction T generalizing s pre post with
  | done r =>
    simp only [PTrace.runFrom] at hEq
    have hpre : pre = [] := (List.append_eq_nil_iff.mp hEq.symm).1
    subst hpre
    simp [auxOf] at hmem
  | read o' q' next ih =>
    simp only [PTrace.runFrom] at hEq
    cases pre with
    | nil => simp [auxOf] at hmem
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, hEq'⟩
      simp only [auxOf] at hmem ⊢
      cases hf : findPatch s.patches q' with
      | none =>
        rw [hf] at hEq'
        simp only [List.nil_append] at hEq'
        exact ih (effective s.patches H q') { s with reads := (q', o') :: s.reads } pre' post hEq' hmem
      | some p =>
        rw [hf] at hEq'
        simp only [List.cons_append, List.nil_append] at hEq'
        cases pre' with
        | nil => simp [auxOf] at hmem
        | cons y pre'' =>
          simp only [List.cons_append, List.cons.injEq] at hEq'
          rcases hEq' with ⟨rfl, htail⟩
          simp only [auxOf, List.mem_cons] at hmem ⊢
          rcases hmem with hhit | hrest
          · cases hhit
            exact Or.inl ⟨p.1, findPatch_mem' s.patches _ p.1 p.2 hf⟩
          · rcases ih (effective s.patches H q') { s with reads := (q', o') :: s.reads } pre'' post htail hrest with
              ⟨a, ha⟩ | ⟨a, ha⟩
            · exact Or.inl ⟨a, ha⟩
            · exact Or.inr ⟨a, Or.inr ha⟩
  | mark e next ih =>
    simp only [PTrace.runFrom] at hEq
    cases pre with
    | nil => simp [auxOf] at hmem
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, htail⟩
      simp only [auxOf] at hmem ⊢
      exact ih s pre' post htail hmem
  | program owner p next ih =>
    simp only [PTrace.runFrom] at hEq
    rcases List.append_eq_append_iff.mp hEq with ⟨l, hl1, hl2⟩ | ⟨l, hl1, hl2⟩
    · rw [hl1, auxOf_append, auxOf_map_inr', List.mem_append] at hmem
      rcases hmem with hhd | hlmem
      · exact (install_no_patchedRead' owner p s o q k hhd).elim
      · rcases ih (install owner p s).1 l post hl2 hlmem with ⟨a, ha⟩ | ⟨a, ha⟩
        · rcases install_patches_mem' owner p s q a k ha with hs | ⟨rfl, hinst⟩
          · exact Or.inl ⟨a, hs⟩
          · refine Or.inr ⟨a, ?_⟩
            rw [hl1, auxOf_append, auxOf_map_inr', List.mem_append]
            exact Or.inl hinst
        · refine Or.inr ⟨a, ?_⟩
          rw [hl1, auxOf_append, List.mem_append]
          exact Or.inr ha
    · have hhd : Aux.patchedRead o q k ∈ auxOf
          ((install owner p s).2.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) := by
        rw [hl1, auxOf_append, List.mem_append]; exact Or.inl hmem
      rw [auxOf_map_inr'] at hhd
      exact (install_no_patchedRead' owner p s o q k hhd).elim

end PrefixProvenance

/-- Whenever a verifier segment at submission `(pos, j, pub)` meets a patched read from call `own`
under `subEvents ≤ kSub`, call `own` started strictly before the `kSub`-th submission:
`subEvents (entries (journalBeforeCall own J)) < kSub`. -/
theorem subEvents_beforeCall_lt_of_segment_patchedRead
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (kSub pos j own : Nat) (d : Draw Secrets Bytes State Seed)
    (pub : Publication) (ps : List (Bytes × State × Nat)) (q : Bytes)
    (segment : VerifierSegmentAtP RPL.base D toIn d.oracle (simJournal RPL E ctx C d) pos j pub ps)
    (hbud : subEvents (entries (simJournal RPL E ctx C d)) ≤ kSub)
    (hmarker : Aux.patchedRead (.verifier j) q own ∈ auxOf (simJournal RPL E ctx C d)) :
    subEvents (entries (journalBeforeCall own (simJournal RPL E ctx C d))) < kSub := by
  obtain ⟨st, ss, reads, pre, post, hJ, _, _, hpost⟩ := segment
  let z := (embed (external RPL.base (.verifier j) (verifyI D (toIn pub)) st ss)).runFrom d.oracle ⟨ps, reads⟩
  change simJournal RPL E ctx C d = (pre ++ z.journal) ++ (.inl (.event (.submitted j pub z.result.1)) :: post) at hJ
  have hmemPre : Aux.patchedRead (.verifier j) q own ∈ auxOf (pre ++ z.journal) := by
    rw [hJ, auxOf_append, List.mem_append] at hmarker
    rcases hmarker with h | h
    · exact h
    · simp only [auxOf] at h
      exact (hpost q own h).elim
  have hinstEx : ∃ a, Aux.patch own q a .installed ∈ auxOf (pre ++ z.journal) := by
    rcases runFrom_patchedRead_prefix_mem d.oracle
        (pscheduled RPL E (fun _ => .simulated) d C ctx RPL.base.initial RPL.base.simInitial 0 0 0)
        OracleState.empty (pre ++ z.journal) (.inl (.event (.submitted j pub z.result.1)) :: post)
        hJ (.verifier j) q own hmemPre with ⟨a, ha⟩ | hinst
    · simp [OracleState.empty] at ha
    · exact hinst
  obtain ⟨a, hinst⟩ := hinstEx
  exact subEvents_beforeCall_lt_of_installed_before_sub RPL E ctx C kSub own d
    (pre ++ z.journal) post j pub z.result.1 hJ hbud q a hinst

/-! ### 3. Re-proving `AspisRRMergeARoot` consumers from `ProviderRootDataCleanS` -/

private theorem leafRecorded_mono_predD {A D : Type} {n : Nat}
    {P Q : A → Prop} (hPQ : ∀ a, P a → Q a)
    (src dst : List (A × D)) (hsub : ∀ av ∈ src, av ∈ dst)
    (tree : PartialTree D n) (h : PartialTree.LeafRecorded P src tree) :
    PartialTree.LeafRecorded Q dst tree := by
  induction tree with
  | sealed _ => trivial
  | leaf _ => obtain ⟨a, ha, hmem⟩ := h; exact ⟨a, hPQ a ha, hsub _ hmem⟩
  | branch _ l r il ir => exact ⟨il h.1, ir h.2⟩

section MergeAConsumers
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)
variable (pad : Input) (kSub : Nat) (iv : State) (Q : Nat)
variable (tgt : Draw Secrets Bytes State Seed → List State)

private theorem clean_root_patch_shown_rootD7'
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RPL toIn)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H c)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (hf : FailAtC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C {d with oracle := H}) pos j pub)
    (segment : VerifierSegmentAtP RPL.base D toIn H (simJournal RPL E ctx C {d with oracle := H}) pos j pub ps)
    (a : Bytes) (ans : State) (own : Nat)
    (hread : a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst)
    (hfind : findPatch ps a = some (ans, own)) :
    ShownByD (simJournal RPL E ctx C {d with oracle := H}) own ∧
    InstalledBy (simJournal RPL E ctx C {d with oracle := H}) own a ∧
    ¬ TranscriptShape40 a ∧ RootShape a := by
  obtain ⟨hd, ⟨_, noHid⟩, _, noHit, noPre⟩ := hclean
  let J := simJournal RPL E ctx C {d with oracle := H}
  have marker := segment_patch_marker_pub RPL.base D toIn H J pos j pub ps segment a ans own hread hfind
  have hshown : ShownByD J own := by
    by_contra hns
    exact noHid ⟨pos, j, pub, hf, a, own, marker, hns⟩
  have hinst : InstalledBy J own a :=
    patchedRead_implies_installed RPL E ctx C {d with oracle := H} (.verifier j) a own marker
  obtain ⟨shown, hdel⟩ := hshown
  have rawEmb := rawJournalEmbedding_ks_pub RPL E ctx D toIn hver C d H pad kSub pos j pub hf.1 (budget d hd H)
  obtain ⟨accepted, _, embed⟩ := segment_model_receipt_pub RPL.base D toIn H J pos j pub ps a own _
    segment hf.1 marker rawEmb
  have hroot : RootShape a := by
    rcases delivered_patch_grammar_journal RPL E ctx toIn hgram C {d with oracle := H}
        own shown a hdel hinst with hf40 | hhead | hrt
    · have hrow : a ∈ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst :=
        frame40_read_is_row D (effective ps H) (toIn pub) a hread (toIn shown).statement hf40
      obtain ⟨⟨a', u⟩, hmem, rfl⟩ := List.mem_map.mp hrow
      rcases rowsLog_contact_splitA RPL E V ctx D toIn C hstmt parser hgram d H
          (eval H (progOf RPL E ctx D toIn C pad kSub d)) (tgt d) (cover d hd H) c pos j pub ps
          hf segment accepted embed ⟨a', u, hmem, by rw [hfind]; simp⟩ with hit | pre | hid
      · exact (noHit hit).elim
      · exact (noPre pre).elim
      · exact (noHid hid).elim
    · have hrow : a ∈ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst :=
        head_read_is_row D (effective ps H) (toIn pub) a hread hhead
      obtain ⟨⟨a', u⟩, hmem, rfl⟩ := List.mem_map.mp hrow
      rcases rowsLog_contact_splitA RPL E V ctx D toIn C hstmt parser hgram d H
          (eval H (progOf RPL E ctx D toIn C pad kSub d)) (tgt d) (cover d hd H) c pos j pub ps
          hf segment accepted embed ⟨a', u, hmem, by rw [hfind]; simp⟩ with hit | pre | hid
      · exact (noHit hit).elim
      · exact (noPre pre).elim
      · exact (noHid hid).elim
    · exact hrt
  exact ⟨⟨shown, hdel⟩, hinst, fun htr => transcriptShape40_not_root a htr hroot, hroot⟩

private theorem below_depth18_unpatched_cleanS
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RPL toIn)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub tgt call)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean7 : CleanRootNHD7 RPL E V ctx D toIn law C pad kSub iv Q tgt call d H c)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (hf : FailAtC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C {d with oracle := H}) pos j pub)
    (segment : VerifierSegmentAtP RPL.base D toIn H (simJournal RPL E ctx C {d with oracle := H}) pos j pub ps)
    (embed : ∀ a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst,
      findPatch ps a = none → (a, H a) ∈ (eval H (progOf RPL E ctx D toIn C pad kSub d)).1) :
    ∀ {m : Nat}, m ≤ 17 → ∀ (op : Opening Bytes State m),
      Opening.LeafTyped LeafHead16 op →
      (∀ a ∈ op.reads node (effective ps H), a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst) →
      ∀ a ∈ op.reads node (effective ps H),
        findPatch ps a = none ∧ (a, effective ps H a) ∈ (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 := by
  have hclean := hclean7.1
  have hnoEarlier := hclean7.2
  have hd := hclean.1
  have noColl := hclean.2.2.1
  have noHit := hclean.2.2.2.1
  let K := effective ps H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  have hcons := FS.eval_consistent H (progOf RPL E ctx D toIn C pad kSub d)
  intro m hm op
  induction op with
  | leaf a =>
    intro hleaf hreads x hx
    have hxa : x = a := List.mem_singleton.mp hx
    subst hxa
    have hnotRoot : ¬ RootShape x := leafHead16_not_root x hleaf
    have hnone : findPatch ps x = none := by
      cases hfind : findPatch ps x with
      | none => rfl
      | some pair =>
        have hrt := (clean_root_patch_shown_rootD7' RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser hgram budget cover d H c hclean pos j pub ps hf segment
          x pair.1 pair.2 (hreads x List.mem_cons_self) hfind).2.2.2
        exact (hnotRoot hrt).elim
    have hmem := embed x (hreads x List.mem_cons_self) hnone
    exact ⟨hnone, by simpa only [effective, hnone] using hmem⟩
  | @left k child s ih =>
    intro hleaf hreads
    have htail := ih (by omega) hleaf (fun a ha => hreads a (List.mem_cons_of_mem _ ha))
    let top := Opening.address node K (.left child s)
    have htopRead : top ∈ (verifierLog D K (toIn pub)).map Prod.fst :=
      hreads top List.mem_cons_self
    have htopNone : findPatch ps top = none := by
      cases hfind : findPatch ps top with
      | none => rfl
      | some pair =>
        obtain ⟨hshown, hinst, _, hroot⟩ := clean_root_patch_shown_rootD7' RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser hgram budget cover d H c hclean pos j pub ps hf segment
          top pair.1 pair.2 htopRead hfind
        have hmarker := segment_patch_marker_pub RPL.base D toIn H
          (simJournal RPL E ctx C {d with oracle := H}) pos j pub ps segment top pair.1 pair.2 htopRead hfind
        have hsubLt := subEvents_beforeCall_lt_of_segment_patchedRead RPL E ctx D toIn C
          kSub pos j pair.2 {d with oracle := H} pub ps top segment (budget d hd H) hmarker
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hinst hroot
        have hownLog := hownLogG hsubLt (by
          by_contra hbad
          exact hnoEarlier ⟨pair.2, top, hshown, hinst, hroot, hbad⟩)
        let rc := call {d with oracle := H} H pair.2 top
        have htr := own_paths_raw_transfer rc.oracle H rc.ownPaths rc.auxiliary lane.1
          honlyOwn hauxCons hownLog hcons
        have hauxSub : ∀ av ∈ rc.auxiliary, av ∈ lane.1 := by
          intro av hav
          obtain ⟨p, hp, ha⟩ := htr.1 av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩)
          have hl := htr.2.2 p hp av.1 ha
          simpa only [← htr.2.1 av hav, Prod.mk.eta] using hl
        have hbuiltL := recorded_mono rc.left rc.auxiliary lane.1 hauxSub hprovF.1
        have hbuiltR := recorded_mono rc.right rc.auxiliary lane.1 hauxSub hprovF.2.1
        have hleavesL := leafRecorded_mono_predD saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.left hleafL
        have hleavesR := leafRecorded_mono_predD saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.right hleafR
        have hagree : ∀ a ∈ (Opening.reads node K (.left child s)).tail, H a = K a :=
          fun a ha => (hcons _ (htail a ha).2).symm
        obtain ⟨haddrEq, hreadsEq⟩ := Opening.top_address_congr node K H (.left child s) hagree
        have hloggedH : ∀ a ∈ (Opening.reads node H (.left child s)).tail, (a, H a) ∈ lane.1 := by
          intro a ha
          rw [hreadsEq] at ha
          rw [hagree a ha]
          exact (htail a ha).2
        have hdepth := Opening.top_depth_eq node LeafHead16 H lane.1 hcons
          (fun a b ha hb eq => (AspisRR.Round50.recorded_equal_or_collision iv Q H lane
            hcons (count d hd H) a b ha hb eq).resolve_right noColl)
          binary_node_injective leafHead16_ne_node rc.left rc.right (.left child s)
          ⟨hbuiltL, hbuiltR⟩ ⟨hleavesL, hleavesR⟩ hleaf hloggedH
          (fun a ha hd' => noHit ⟨(a, H a), hloggedH a ha, hprovF.2.2 _ hd'⟩)
          (haddrEq.trans htopEq)
        omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hmem := embed top htopRead htopNone
      change findPatch ps top = none ∧ (top, K top) ∈ _
      exact ⟨htopNone, by simpa only [K, effective, htopNone] using hmem⟩
    · exact htail x hx
  | @right k s child ih =>
    intro hleaf hreads
    have htail := ih (by omega) hleaf (fun a ha => hreads a (List.mem_cons_of_mem _ ha))
    let top := Opening.address node K (.right s child)
    have htopRead : top ∈ (verifierLog D K (toIn pub)).map Prod.fst :=
      hreads top List.mem_cons_self
    have htopNone : findPatch ps top = none := by
      cases hfind : findPatch ps top with
      | none => rfl
      | some pair =>
        obtain ⟨hshown, hinst, _, hroot⟩ := clean_root_patch_shown_rootD7' RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser hgram budget cover d H c hclean pos j pub ps hf segment
          top pair.1 pair.2 htopRead hfind
        have hmarker := segment_patch_marker_pub RPL.base D toIn H
          (simJournal RPL E ctx C {d with oracle := H}) pos j pub ps segment top pair.1 pair.2 htopRead hfind
        have hsubLt := subEvents_beforeCall_lt_of_segment_patchedRead RPL E ctx D toIn C
          kSub pos j pair.2 {d with oracle := H} pub ps top segment (budget d hd H) hmarker
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hinst hroot
        have hownLog := hownLogG hsubLt (by
          by_contra hbad
          exact hnoEarlier ⟨pair.2, top, hshown, hinst, hroot, hbad⟩)
        let rc := call {d with oracle := H} H pair.2 top
        have htr := own_paths_raw_transfer rc.oracle H rc.ownPaths rc.auxiliary lane.1
          honlyOwn hauxCons hownLog hcons
        have hauxSub : ∀ av ∈ rc.auxiliary, av ∈ lane.1 := by
          intro av hav
          obtain ⟨p, hp, ha⟩ := htr.1 av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩)
          have hl := htr.2.2 p hp av.1 ha
          simpa only [← htr.2.1 av hav, Prod.mk.eta] using hl
        have hbuiltL := recorded_mono rc.left rc.auxiliary lane.1 hauxSub hprovF.1
        have hbuiltR := recorded_mono rc.right rc.auxiliary lane.1 hauxSub hprovF.2.1
        have hleavesL := leafRecorded_mono_predD saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.left hleafL
        have hleavesR := leafRecorded_mono_predD saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.right hleafR
        have hagree : ∀ a ∈ (Opening.reads node K (.right s child)).tail, H a = K a :=
          fun a ha => (hcons _ (htail a ha).2).symm
        obtain ⟨haddrEq, hreadsEq⟩ := Opening.top_address_congr node K H (.right s child) hagree
        have hloggedH : ∀ a ∈ (Opening.reads node H (.right s child)).tail, (a, H a) ∈ lane.1 := by
          intro a ha
          rw [hreadsEq] at ha
          rw [hagree a ha]
          exact (htail a ha).2
        have hdepth := Opening.top_depth_eq node LeafHead16 H lane.1 hcons
          (fun a b ha hb eq => (AspisRR.Round50.recorded_equal_or_collision iv Q H lane
            hcons (count d hd H) a b ha hb eq).resolve_right noColl)
          binary_node_injective leafHead16_ne_node rc.left rc.right (.right s child)
          ⟨hbuiltL, hbuiltR⟩ ⟨hleavesL, hleavesR⟩ hleaf hloggedH
          (fun a ha hd' => noHit ⟨(a, H a), hloggedH a ha, hprovF.2.2 _ hd'⟩)
          (haddrEq.trans htopEq)
        omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hmem := embed top htopRead htopNone
      change findPatch ps top = none ∧ (top, K top) ∈ _
      exact ⟨htopNone, by simpa only [K, effective, htopNone] using hmem⟩
    · exact htail x hx

theorem constructed_source_checks_cleanS
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RPL toIn)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub tgt call)
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hcleanAt : CleanRootNHDAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d H c) :
    let src := constructedSourceAtD RPL E V ctx D toIn C pad n call owner k d c H
    let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
    (eval src.programmed (AspisR33.HitMass.original D (decision separatedNode) src.prover)).2.2 = true ∧
    VerifierQueryReadResidual
      (eval src.programmed (AspisR33.HitMass.original D (decision separatedNode) src.prover)).1 lane.1 ∧
    VerifierRootCheckResidual D src.prover src.programmed lane.1 src.kind
      (node src.left.root src.right.root) ∧
    Opening.ProviderReadsOwnPaths node H src.ownPaths (src.auxiliary.map Prod.fst) ∧
    (∀ av ∈ src.auxiliary, av.2 = H av.1) ∧
    (∀ p ∈ src.ownPaths, ∀ a ∈ p.reads node H, (a, H a) ∈ lane.1) ∧
    ProviderFrontierResidual src.left src.right src.auxiliary (tgt d) ∧
    ProviderOpenedPositionsResidual src.root src.left src.right src.opened ∧
    src.opened.card ≤ 22 ∧
    (∃ addr, ShownByD (simJournal RPL E ctx C {d with oracle := H}) owner.val ∧
      InstalledBy (simJournal RPL E ctx C {d with oracle := H}) owner.val addr ∧
      RootShape addr ∧ src.opened = (call {d with oracle := H} H owner.val addr).opened) := by
  have hclean7 := hcleanAt.1
  have hclean := hclean7.1
  have hnoEarlier := hclean7.2
  have hex := hcleanAt.2
  dsimp only [constructedSourceAtD]
  rw [dif_pos hex]
  set pos := hex.choose
  set j := hex.choose_spec.choose
  set pub := hex.choose_spec.choose_spec.choose
  set ps := hex.choose_spec.choose_spec.choose_spec.choose
  set hitAddr := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hwt : RootWitnessTupleD RPL E V ctx D toIn C d H c pos j pub ps k.val hitAddr owner.val :=
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hf, hmarker, hshown, hroot, segment, p, q, hp, hq, _, hhitM, hokM, hsubM⟩ := hwt
  have hd := hclean.1
  let J := simJournal RPL E ctx C {d with oracle := H}
  let K := effective ps H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  have rawEmb := rawJournalEmbedding_ks_pub RPL E ctx D toIn hver C d H pad kSub pos j pub hf.1 (budget d hd H)
  obtain ⟨accepted, hitRead, embed⟩ := segment_model_receipt_pub RPL.base D toIn H J pos j pub ps hitAddr owner.val _
    segment hf.1 hmarker rawEmb
  have hinst : InstalledBy J owner.val hitAddr :=
    patchedRead_implies_installed RPL E ctx C {d with oracle := H} (.verifier j) hitAddr owner.val hmarker
  have hsubLt := subEvents_beforeCall_lt_of_segment_patchedRead RPL E ctx D toIn C
    kSub pos j owner.val {d with oracle := H} pub ps hitAddr segment (budget d hd H) hmarker
  obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, _, _, hownPos, hcap⟩ :=
    hProv d hd H owner.val hitAddr hshown hinst hroot
  have hownLog := hownLogG hsubLt (by
    by_contra hbad
    exact hnoEarlier ⟨owner.val, hitAddr, hshown, hinst, hroot, hbad⟩)
  let rc := call {d with oracle := H} H owner.val hitAddr
  have htr := own_paths_raw_transfer rc.oracle H rc.ownPaths rc.auxiliary lane.1
    honlyOwn hauxCons hownLog (FS.eval_consistent H _)
  have hAccept : (eval K (AspisR33.HitMass.original D (decision separatedNode) (.done (toIn pub)))).2.2 = true := by
    change (eval K (AspisR33.HitMass.original D dsep (.done (toIn pub)))).2.2 = true
    rw [submission_source_verdict D (toIn pub) K]
    exact (congrArg Prod.fst (progRun_toHC K (AspisR33.HitMass.verifier D dsep (toIn pub)))).trans accepted
  have hQueryReads : VerifierQueryReadResidual
      (eval K (AspisR33.HitMass.original D (decision separatedNode) (.done (toIn pub)))).1 lane.1 := by
    intro av hav hqr
    change av ∈ (eval K (AspisR33.HitMass.original D dsep (.done (toIn pub)))).1 at hav
    rw [submission_source_reads, verifyI_reads] at hav
    have htrAv : TranscriptShape40 av.1 := queryRead_transcript40 av.1 hqr
    have hnone : findPatch ps av.1 = none := by
      cases hfind : findPatch ps av.1 with
      | none => rfl
      | some pair =>
        have hnt := (clean_root_patch_shown_rootD7' RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser hgram budget cover d H c hclean pos j pub ps hf segment
          av.1 pair.1 pair.2 (List.mem_map.mpr ⟨av, hav, rfl⟩) hfind).2.2.1
        exact (hnt htrAv).elim
    have hmem := embed av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩) hnone
    have hconsK := FS.eval_consistent K (AspisR33.HitMass.verifier D dsep (toIn pub)) av hav
    have havEq : av = (av.1, H av.1) :=
      Prod.ext rfl (by simpa only [K, effective, hnone] using hconsK)
    exact havEq ▸ hmem
  have hPathCheck : VerifierRootCheckResidual D (.done (toIn pub)) K lane.1 k.val
      (node rc.left.root rc.right.root) := by
    obtain ⟨a_top, _, _, hNodes, hOpen⟩ := merged_structure K p q k.val hokM
    have hhitNeNone : findPatch ps hitAddr ≠ none :=
      segment_patched_find_pub RPL.base D toIn H J pos j pub ps hitAddr owner.val segment hmarker
    have hhitTop : hitAddr = a_top := by
      obtain ⟨av, hav, heq⟩ := List.mem_map.mp hhitM
      rcases hNodes av hav with h16 | hEq | ⟨m, hm, op, ht, ha, hr⟩
      · exact (leafHead16_not_root hitAddr (heq ▸ h16) hroot).elim
      · exact heq.symm.trans hEq
      · have hreadsOp : ∀ a ∈ op.reads node K, a ∈ (verifierLog D K (toIn pub)).map Prod.fst := by
          intro a ha'
          cases op with
          | left ch sb =>
            rcases List.mem_cons.mp ha' with rfl | ha'
            · change (Opening.left ch sb).address node K ∈ _
              rw [ha]; exact hsubM av hav
            · obtain ⟨av', hav', rfl⟩ := List.mem_map.mp (hr a ha')
              exact hsubM av' hav'
          | right sb ch =>
            rcases List.mem_cons.mp ha' with rfl | ha'
            · change (Opening.right sb ch).address node K ∈ _
              rw [ha]; exact hsubM av hav
            · obtain ⟨av', hav', rfl⟩ := List.mem_map.mp (hr a ha')
              exact hsubM av' hav'
        have hnone := (below_depth18_unpatched_cleanS RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser hgram budget cover count call hProv d H c hclean7
          pos j pub ps hf segment embed (by omega) op ht hreadsOp
          (op.address node K) (Opening.address_mem node K op)).1
        rw [ha, heq] at hnone
        exact (hhitNeNone hnone).elim
    intro q' hq' pos'
    have hqEq : q' = q := Option.some.inj (hq'.symm.trans hq)
    subst hqEq
    obtain ⟨op, ht, hpos, haddr, hreads⟩ := hOpen pos'
    refine ⟨op, hpos, haddr.trans (hhitTop.symm.trans htopEq), ?_⟩
    have htailLog : ∀ a ∈ (op.reads node K).tail, a ∈ (verifierLog D K (toIn pub)).map Prod.fst := by
      intro a ha
      obtain ⟨av, hav, rfl⟩ := List.mem_map.mp (hreads a ha)
      exact hsubM av hav
    cases op with
    | left ch sb =>
      intro a ha
      exact (below_depth18_unpatched_cleanS RPL E V ctx D toIn law C pad kSub iv Q tgt
        hver hstmt parser hgram budget cover count call hProv d H c hclean7
        pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
    | right sb ch =>
      intro a ha
      exact (below_depth18_unpatched_cleanS RPL E V ctx D toIn law C pad kSub iv Q tgt
        hver hstmt parser hgram budget cover count call hProv d H c hclean7
        pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
  exact ⟨hAccept, hQueryReads, hPathCheck, htr.1, htr.2.1, htr.2.2, hprovF, hownPos, hcap,
    ⟨hitAddr, hshown, hinst, hroot, rfl⟩⟩

theorem constructed_decode_atS
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RPL toIn)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub tgt call)
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hcleanAt : CleanRootNHDAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d H c) :
    PrefixDecodeResidual (rawDecoderAtD RPL E V ctx D toIn law C pad kSub iv Q tgt n call invOf d owner k)
      (eval H (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c H) := by
  have hfunc : PrefixFunctional
      (fun hc : (Bytes → State) × Coins => CleanRootNHDAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d hc.1 hc.2)
      (fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
        (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1))
      (fun hc => (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1).req) := by
    rintro ⟨H₁, c₁⟩ ⟨H₂, c₂⟩ hc₁ hc₂ hkey
    have h1 := constructed_source_checks_cleanS RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser hgram budget cover count n call hProv owner k d H₁ c₁ hc₁
    have h2 := constructed_source_checks_cleanS RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser hgram budget cover count n call hProv owner k d H₂ c₂ hc₂
    obtain ⟨x₁, frame₁, receipt₁⟩ := model_data_chain D _ _ (eval H₁ (progOf RPL E ctx D toIn C pad kSub d)) (invOf d owner k) h1.1 h1.2.1
    obtain ⟨x₂, frame₂, receipt₂⟩ := model_data_chain D _ _ (eval H₂ (progOf RPL E ctx D toIn C pad kSub d)) (invOf d owner k) h2.1 h2.2.1
    have habs := prefixKey_determines_absorb H₁ H₂ iv Q
      (eval H₁ (progOf RPL E ctx D toIn C pad kSub d))
      (eval H₂ (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₁ H₁)
      (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₂ H₂)
      x₁ x₂ frame₁ frame₂ receipt₁ receipt₂
      (FS.eval_consistent H₁ _) (FS.eval_consistent H₂ _)
      (count d hc₁.1.1.1 H₁) (count d hc₂.1.1.1 H₂) hc₁.1.1.2.2.1 hc₂.1.1.2.2.1 hkey
    cases r1 : (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₁ H₁).req with
    | mk a1 i1 =>
      cases r2 : (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₂ H₂).req with
      | mk a2 i2 =>
        have ha : a1 = a2 := by
          change (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₁ H₁).req.absorb =
            (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₂ H₂).req.absorb at habs
          rw [r1, r2] at habs; exact habs
        have hi : i1 = i2 := by
          have hi1 : i1 = invOf d owner k := by
            have := congrArg Req.inv r1; simpa [witnessAtD, modelRootData] using this.symm
          have hi2 : i2 = invOf d owner k := by
            have := congrArg Req.inv r2; simpa [witnessAtD, modelRootData] using this.symm
          exact hi1.trans hi2.symm
        dsimp only
        rw [r1, r2, ha, hi]
  let elig : (Bytes → State) × Coins → Prop :=
    fun hc => CleanRootNHDAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d hc.1 hc.2
  let key : (Bytes → State) × Coins → List (Bytes × State) × Bytes :=
    fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1)
  let req : (Bytes → State) × Coins → Req :=
    fun hc => (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1).req
  change familyDecoder elig key req (key ⟨H, c⟩).1 (key ⟨H, c⟩).2 = some (req ⟨H, c⟩)
  have witness : ∃ s, elig s ∧ key s = ((key ⟨H, c⟩).1, (key ⟨H, c⟩).2) := ⟨⟨H, c⟩, hcleanAt, rfl⟩
  simp only [familyDecoder, dif_pos witness]
  exact congrArg some (hfunc witness.choose ⟨H, c⟩ witness.choose_spec.1 hcleanAt witness.choose_spec.2)

theorem rootInclusionNHD7_constructed_fixD
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RPL toIn)
    (n : Nat) (hCalls : CallsBelow n C)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub tgt call)
    (hInv : ProviderCallInventoryD RPL E ctx law C n call invOf) :
    RootInclusionNHD7 RPL E V ctx D toIn law C iv Q tgt n call
      (progOf RPL E ctx D toIn C pad kSub)
      (fun d owner k => checkedSelector (rawDecoderAtD RPL E V ctx D toIn law C pad kSub iv Q tgt n call invOf d owner k)) := by
  intro d hd H c hrootNH hnoEarlier
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit (tgt d) (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inr (Or.inl hit))
  by_cases pre : PrecommitPrefixHit (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inr (Or.inr pre))
  have hclean : CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H c :=
    ⟨hd, hrootNH, coll, hit, pre⟩
  have hclean7 : CleanRootNHD7 RPL E V ctx D toIn law C pad kSub iv Q tgt call d H c :=
    ⟨hclean, hnoEarlier⟩
  obtain ⟨pos, j, pub, ps, kind, hitAddr, owner, hwt⟩ :=
    clean_root_witness_existsD RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver budget d H c hclean
  have hownerLt : owner < n := shownByD_lt_of_callsBelow RPL E ctx n C hCalls {d with oracle := H} owner hwt.2.2.1
  have hkindLt : kind < 3 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hk3, _, _, _⟩ := hwt
    exact hk3
  let ownerFin : Fin n := ⟨owner, hownerLt⟩
  let kFin : Fin 3 := ⟨kind, hkindLt⟩
  have hcleanAt : CleanRootNHDAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call ownerFin kFin d H c :=
    ⟨hclean7, pos, j, pub, ps, hitAddr, hwt⟩
  obtain ⟨hAccept, hQuery, hPath, hOnlyOwn, hAuxCons, hOwnLog, hProvF, hOwnPos, _, ⟨addr', hshown', hinst', hroot', hopEq⟩⟩ :=
    constructed_source_checks_cleanS RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser hgram budget cover count n call hProv ownerFin kFin d H c hcleanAt
  have hDec := constructed_decode_atS RPL E V ctx D toIn law C pad kSub iv Q tgt
    hver hstmt parser hgram budget cover count n call invOf hProv ownerFin kFin d H c hcleanAt
  let src := constructedSourceAtD RPL E V ctx D toIn C pad n call ownerFin kFin d c H
  let w := witnessAtD RPL E V ctx D toIn C pad n call invOf ownerFin kFin d c H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  let raw := rawDecoderAtD RPL E V ctx D toIn law C pad kSub iv Q tgt n call invOf d ownerFin kFin
  have hChain := (model_data_chain D src.prover src.programmed lane (invOf d ownerFin kFin) hAccept hQuery).choose_spec.2
  have hInvPull : Round102.RawScannerInside (AspisRR.Round70.pullback src.kind src.opened) w.blocks := by
    have h0 := model_data_inventory D src.prover src.programmed src.kind src.opened hAccept
    have checked := checked_positions D src.prover src.programmed H lane iv Q (tgt d)
      src.kind src.root src.left src.right src.auxiliary src.ownPaths
      hPath hOnlyOwn hAuxCons hOwnLog hProvF (FS.eval_consistent H _) (count d hd H) coll hit
    have h1 := h0 (fun q hq pos => hOwnPos _ (List.mem_toFinset.mp (checked q hq pos)))
    simpa only [w, witnessAtD, modelRootData] using h1
  have hKindEq : src.kind = kFin.val := by
    change (constructedSourceAtD RPL E V ctx D toIn C pad n call ownerFin kFin d c H).kind = kFin.val
    unfold constructedSourceAtD
    rw [dif_pos hcleanAt.2]
  have hSub : AspisRR.Round70.pullback src.kind src.opened ⊆ invOf d ownerFin kFin := by
    rw [hKindEq, hopEq]
    exact (hInv d hd ownerFin kFin).2 H addr' hshown' hinst' hroot'
  have hInvW : Round102.RawScannerInside w.req.inv w.blocks :=
    rawScannerInside_mono hSub hInvPull
  have hCap264 : (invOf d ownerFin kFin).card ≤ 264 := (hInv d hd ownerFin kFin).1
  have hPref := model_data_prefix D src.prover src.programmed H lane iv Q (invOf d ownerFin kFin) raw hAccept hQuery
    (FS.eval_consistent H _) (count d hd H) coll hCap264 hDec
  exact Or.inl ⟨ownerFin, kFin, (canonicalCut lane w).cut,
    eventAt_of_parts raw iv Q lane (canonicalCut lane w)
      (canonicalCut_trace lane w hChain)
      (canonicalCut_fresh lane w) hPref hInvW (count d hd H) coll⟩

end MergeAConsumers

/-! ### 4. Re-proving `AspisRRFixBRoot` consumers from `ProviderRootDataCleanS` -/

section FixBConsumers
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)
variable (pad : Input) (kSub : Nat) (iv : State) (Q : Nat)

private theorem clean_root_patch_shown_root_fixB'
    (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V)
    (hCalls : CallsBelow n C)
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hgram : DeliveredPatchGrammarOK RPL toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RPL StmtOK n)
    (hCoin : PatchAnswersCoinOnly RPL n P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK n labels extra)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ kSub)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hcleanF : CleanRootNHDFixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) d H c)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (hf : FailAtC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C { d with oracle := H }) pos j pub)
    (segment : VerifierSegmentAtP RPL.base D toIn H (simJournal RPL E ctx C { d with oracle := H }) pos j pub ps)
    (a : Bytes) (ans : State) (own : Nat)
    (hread : a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst)
    (hfind : findPatch ps a = some (ans, own)) :
    ShownByD (simJournal RPL E ctx C { d with oracle := H }) own ∧
    InstalledBy (simJournal RPL E ctx C { d with oracle := H }) own a ∧
    ¬ TranscriptShape40 a ∧ RootShape a := by
  obtain ⟨⟨hd, ⟨_, noHid⟩, noColl, noHit, noPre⟩, noOpen⟩ := hcleanF
  let J := simJournal RPL E ctx C { d with oracle := H }
  have marker := segment_patch_marker_pub RPL.base D toIn H J pos j pub ps segment a ans own hread hfind
  have hshown : ShownByD J own := by
    by_contra hns
    exact noHid ⟨pos, j, pub, hf, a, own, marker, hns⟩
  have hinst : InstalledBy J own a :=
    patchedRead_implies_installed RPL E ctx C { d with oracle := H } (.verifier j) a own marker
  obtain ⟨shown, hdel⟩ := hshown
  have rawEmb := rawJournalEmbedding_ks_pub RPL E ctx D toIn hver C d H pad kSub pos j pub hf.1 (budget d hd H)
  obtain ⟨accepted, _, embed⟩ := segment_model_receipt_pub RPL.base D toIn H J pos j pub ps a own _
    segment hf.1 marker rawEmb
  have hStmtD : ∀ c' r', RPL.base.allowed c' r' → StmtOK (RPL.base.publicOf d.family c' r') := hStmtOK d hd
  have hroot : RootShape a := by
    rcases delivered_patch_grammar_fixB RPL E ctx toIn StmtOK n P labels extra C hCalls
        hgram hNoFail hCoin hPred { d with oracle := H } hStmtD own shown a hdel hinst with hf40 | hhead | hrt
    · have hrow : a ∈ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst :=
        frame40_read_is_row D (effective ps H) (toIn pub) a hread (toIn shown).statement hf40
      obtain ⟨⟨a', u⟩, hmem, rfl⟩ := List.mem_map.mp hrow
      rcases rowsLog_contact_fixB RPL E V ctx D toIn C StmtOK n P labels extra iv Q
          hstmt parser hCalls hgram hNoFail hCoin hPred d H hStmtD
          (eval H (progOf RPL E ctx D toIn C pad kSub d)) (FS.eval_consistent H _) (count d hd H)
          c pos j pub ps hf segment rawEmb accepted embed ⟨a', u, hmem, by rw [hfind]; simp⟩ with
          hit | dom | coll | hid
      · exact (noHit hit).elim
      · rcases dom with pre | op
        · exact (noPre pre).elim
        · exact (noOpen op).elim
      · exact (noColl coll).elim
      · exact (noHid hid).elim
    · have hrow : a ∈ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst :=
        head_read_is_row D (effective ps H) (toIn pub) a hread hhead
      obtain ⟨⟨a', u⟩, hmem, rfl⟩ := List.mem_map.mp hrow
      rcases rowsLog_contact_fixB RPL E V ctx D toIn C StmtOK n P labels extra iv Q
          hstmt parser hCalls hgram hNoFail hCoin hPred d H hStmtD
          (eval H (progOf RPL E ctx D toIn C pad kSub d)) (FS.eval_consistent H _) (count d hd H)
          c pos j pub ps hf segment rawEmb accepted embed ⟨a', u, hmem, by rw [hfind]; simp⟩ with
          hit | dom | coll | hid
      · exact (noHit hit).elim
      · rcases dom with pre | op
        · exact (noPre pre).elim
        · exact (noOpen op).elim
      · exact (noColl coll).elim
      · exact (noHid hid).elim
    · exact hrt
  exact ⟨⟨shown, hdel⟩, hinst, fun htr => transcriptShape40_not_root a htr hroot, hroot⟩

private theorem below_depth18_unpatched_fixD
    (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V)
    (hCalls : CallsBelow n C)
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hgram : DeliveredPatchGrammarOK RPL toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RPL StmtOK n)
    (hCoin : PatchAnswersCoinOnly RPL n P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK n labels extra)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ kSub)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean7 : CleanRootNHD7FixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) call d H c)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (hf : FailAtC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C { d with oracle := H }) pos j pub)
    (segment : VerifierSegmentAtP RPL.base D toIn H (simJournal RPL E ctx C { d with oracle := H }) pos j pub ps)
    (embed : ∀ a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst,
      findPatch ps a = none → (a, H a) ∈ (eval H (progOf RPL E ctx D toIn C pad kSub d)).1) :
    ∀ {m : Nat}, m ≤ 17 → ∀ (op : Opening Bytes State m),
      Opening.LeafTyped LeafHead16 op →
      (∀ a ∈ op.reads node (effective ps H), a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst) →
      ∀ a ∈ op.reads node (effective ps H),
        findPatch ps a = none ∧ (a, effective ps H a) ∈ (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 := by
  have hcleanF := hclean7.1
  have hclean := hcleanF.1
  have hnoEarlier := hclean7.2
  have hd := hclean.1
  have noColl := hclean.2.2.1
  have noHit := hclean.2.2.2.1
  let K := effective ps H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  have hcons := FS.eval_consistent H (progOf RPL E ctx D toIn C pad kSub d)
  intro m hm op
  induction op with
  | leaf a =>
    intro hleaf hreads x hx
    have hxa : x = a := List.mem_singleton.mp hx
    subst hxa
    have hnotRoot : ¬ RootShape x := leafHead16_not_root x hleaf
    have hnone : findPatch ps x = none := by
      cases hfind : findPatch ps x with
      | none => rfl
      | some pair =>
        have hrt := (clean_root_patch_shown_root_fixB' RPL E V ctx D toIn law C pad kSub iv Q
          StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
          d H c hcleanF pos j pub ps hf segment x pair.1 pair.2 (hreads x List.mem_cons_self) hfind).2.2.2
        exact (hnotRoot hrt).elim
    have hmem := embed x (hreads x List.mem_cons_self) hnone
    exact ⟨hnone, by simpa only [effective, hnone] using hmem⟩
  | @left k child s ih =>
    intro hleaf hreads
    have htail := ih (by omega) hleaf (fun a ha => hreads a (List.mem_cons_of_mem _ ha))
    let top := Opening.address node K (.left child s)
    have htopRead : top ∈ (verifierLog D K (toIn pub)).map Prod.fst :=
      hreads top List.mem_cons_self
    have htopNone : findPatch ps top = none := by
      cases hfind : findPatch ps top with
      | none => rfl
      | some pair =>
        obtain ⟨hshown, hinst, _, hroot⟩ := clean_root_patch_shown_root_fixB' RPL E V ctx D toIn law C pad kSub iv Q
          StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
          d H c hcleanF pos j pub ps hf segment top pair.1 pair.2 htopRead hfind
        have hmarker := segment_patch_marker_pub RPL.base D toIn H
          (simJournal RPL E ctx C { d with oracle := H }) pos j pub ps segment top pair.1 pair.2 htopRead hfind
        have hsubLt := subEvents_beforeCall_lt_of_segment_patchedRead RPL E ctx D toIn C
          kSub pos j pair.2 { d with oracle := H } pub ps top segment (budget d hd H) hmarker
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hinst hroot
        have hownLog := hownLogG hsubLt (by
          by_contra hbad
          exact hnoEarlier ⟨pair.2, top, hshown, hinst, hroot, hbad⟩)
        let rc := call { d with oracle := H } H pair.2 top
        have htr := own_paths_raw_transfer rc.oracle H rc.ownPaths rc.auxiliary lane.1
          honlyOwn hauxCons hownLog hcons
        have hauxSub : ∀ av ∈ rc.auxiliary, av ∈ lane.1 := by
          intro av hav
          obtain ⟨p, hp, ha⟩ := htr.1 av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩)
          have hl := htr.2.2 p hp av.1 ha
          simpa only [← htr.2.1 av hav, Prod.mk.eta] using hl
        have hbuiltL := recorded_mono rc.left rc.auxiliary lane.1 hauxSub hprovF.1
        have hbuiltR := recorded_mono rc.right rc.auxiliary lane.1 hauxSub hprovF.2.1
        have hleavesL := leafRecorded_mono_predD saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.left hleafL
        have hleavesR := leafRecorded_mono_predD saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.right hleafR
        have hagree : ∀ a ∈ (Opening.reads node K (.left child s)).tail, H a = K a :=
          fun a ha => (hcons _ (htail a ha).2).symm
        obtain ⟨haddrEq, hreadsEq⟩ := Opening.top_address_congr node K H (.left child s) hagree
        have hloggedH : ∀ a ∈ (Opening.reads node H (.left child s)).tail, (a, H a) ∈ lane.1 := by
          intro a ha
          rw [hreadsEq] at ha
          rw [hagree a ha]
          exact (htail a ha).2
        have hdepth := Opening.top_depth_eq node LeafHead16 H lane.1 hcons
          (fun a b ha hb eq => (AspisRR.Round50.recorded_equal_or_collision iv Q H lane
            hcons (count d hd H) a b ha hb eq).resolve_right noColl)
          binary_node_injective leafHead16_ne_node rc.left rc.right (.left child s)
          ⟨hbuiltL, hbuiltR⟩ ⟨hleavesL, hleavesR⟩ hleaf hloggedH
          (fun a ha hd' => noHit ⟨(a, H a), hloggedH a ha, hprovF.2.2 _ hd'⟩)
          (haddrEq.trans htopEq)
        omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hmem := embed top htopRead htopNone
      change findPatch ps top = none ∧ (top, K top) ∈ _
      exact ⟨htopNone, by simpa only [K, effective, htopNone] using hmem⟩
    · exact htail x hx
  | @right k s child ih =>
    intro hleaf hreads
    have htail := ih (by omega) hleaf (fun a ha => hreads a (List.mem_cons_of_mem _ ha))
    let top := Opening.address node K (.right s child)
    have htopRead : top ∈ (verifierLog D K (toIn pub)).map Prod.fst :=
      hreads top List.mem_cons_self
    have htopNone : findPatch ps top = none := by
      cases hfind : findPatch ps top with
      | none => rfl
      | some pair =>
        obtain ⟨hshown, hinst, _, hroot⟩ := clean_root_patch_shown_root_fixB' RPL E V ctx D toIn law C pad kSub iv Q
          StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
          d H c hcleanF pos j pub ps hf segment top pair.1 pair.2 htopRead hfind
        have hmarker := segment_patch_marker_pub RPL.base D toIn H
          (simJournal RPL E ctx C { d with oracle := H }) pos j pub ps segment top pair.1 pair.2 htopRead hfind
        have hsubLt := subEvents_beforeCall_lt_of_segment_patchedRead RPL E ctx D toIn C
          kSub pos j pair.2 { d with oracle := H } pub ps top segment (budget d hd H) hmarker
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hinst hroot
        have hownLog := hownLogG hsubLt (by
          by_contra hbad
          exact hnoEarlier ⟨pair.2, top, hshown, hinst, hroot, hbad⟩)
        let rc := call { d with oracle := H } H pair.2 top
        have htr := own_paths_raw_transfer rc.oracle H rc.ownPaths rc.auxiliary lane.1
          honlyOwn hauxCons hownLog hcons
        have hauxSub : ∀ av ∈ rc.auxiliary, av ∈ lane.1 := by
          intro av hav
          obtain ⟨p, hp, ha⟩ := htr.1 av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩)
          have hl := htr.2.2 p hp av.1 ha
          simpa only [← htr.2.1 av hav, Prod.mk.eta] using hl
        have hbuiltL := recorded_mono rc.left rc.auxiliary lane.1 hauxSub hprovF.1
        have hbuiltR := recorded_mono rc.right rc.auxiliary lane.1 hauxSub hprovF.2.1
        have hleavesL := leafRecorded_mono_predD saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.left hleafL
        have hleavesR := leafRecorded_mono_predD saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.right hleafR
        have hagree : ∀ a ∈ (Opening.reads node K (.right s child)).tail, H a = K a :=
          fun a ha => (hcons _ (htail a ha).2).symm
        obtain ⟨haddrEq, hreadsEq⟩ := Opening.top_address_congr node K H (.right s child) hagree
        have hloggedH : ∀ a ∈ (Opening.reads node H (.right s child)).tail, (a, H a) ∈ lane.1 := by
          intro a ha
          rw [hreadsEq] at ha
          rw [hagree a ha]
          exact (htail a ha).2
        have hdepth := Opening.top_depth_eq node LeafHead16 H lane.1 hcons
          (fun a b ha hb eq => (AspisRR.Round50.recorded_equal_or_collision iv Q H lane
            hcons (count d hd H) a b ha hb eq).resolve_right noColl)
          binary_node_injective leafHead16_ne_node rc.left rc.right (.right s child)
          ⟨hbuiltL, hbuiltR⟩ ⟨hleavesL, hleavesR⟩ hleaf hloggedH
          (fun a ha hd' => noHit ⟨(a, H a), hloggedH a ha, hprovF.2.2 _ hd'⟩)
          (haddrEq.trans htopEq)
        omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hmem := embed top htopRead htopNone
      change findPatch ps top = none ∧ (top, K top) ∈ _
      exact ⟨htopNone, by simpa only [K, effective, htopNone] using hmem⟩
    · exact htail x hx

theorem constructed_source_checks_fixD
    (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V)
    (hCalls : CallsBelow n C)
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hgram : DeliveredPatchGrammarOK RPL toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RPL StmtOK n)
    (hCoin : PatchAnswersCoinOnly RPL n P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK n labels extra)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ kSub)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hcleanAt : CleanRootNHDAtFixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n call owner k d H c) :
    let src := constructedSourceAtD RPL E V ctx D toIn C pad n call owner k d c H
    let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
    (eval src.programmed (AspisR33.HitMass.original D (decision separatedNode) src.prover)).2.2 = true ∧
    VerifierQueryReadResidual
      (eval src.programmed (AspisR33.HitMass.original D (decision separatedNode) src.prover)).1 lane.1 ∧
    VerifierRootCheckResidual D src.prover src.programmed lane.1 src.kind
      (node src.left.root src.right.root) ∧
    Opening.ProviderReadsOwnPaths node H src.ownPaths (src.auxiliary.map Prod.fst) ∧
    (∀ av ∈ src.auxiliary, av.2 = H av.1) ∧
    (∀ p ∈ src.ownPaths, ∀ a ∈ p.reads node H, (a, H a) ∈ lane.1) ∧
    ProviderFrontierResidual src.left src.right src.auxiliary (coinTargets n labels extra d) ∧
    ProviderOpenedPositionsResidual src.root src.left src.right src.opened ∧
    src.opened.card ≤ 22 ∧
    (∃ addr, ShownByD (simJournal RPL E ctx C { d with oracle := H }) owner.val ∧
      InstalledBy (simJournal RPL E ctx C { d with oracle := H }) owner.val addr ∧
      RootShape addr ∧ src.opened = (call { d with oracle := H } H owner.val addr).opened) := by
  have hclean7 := hcleanAt.1
  have hcleanF := hclean7.1
  have hclean := hcleanF.1
  have hnoEarlier := hclean7.2
  have hex := hcleanAt.2
  dsimp only [constructedSourceAtD]
  rw [dif_pos hex]
  set pos := hex.choose
  set j := hex.choose_spec.choose
  set pub := hex.choose_spec.choose_spec.choose
  set ps := hex.choose_spec.choose_spec.choose_spec.choose
  set hitAddr := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hwt : RootWitnessTupleD RPL E V ctx D toIn C d H c pos j pub ps k.val hitAddr owner.val :=
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hf, hmarker, hshown, hroot, segment, p, q, hp, hq, _, hhitM, hokM, hsubM⟩ := hwt
  have hd := hclean.1
  let J := simJournal RPL E ctx C { d with oracle := H }
  let K := effective ps H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  have rawEmb := rawJournalEmbedding_ks_pub RPL E ctx D toIn hver C d H pad kSub pos j pub hf.1 (budget d hd H)
  obtain ⟨accepted, hitRead, embed⟩ := segment_model_receipt_pub RPL.base D toIn H J pos j pub ps hitAddr owner.val _
    segment hf.1 hmarker rawEmb
  have hinst : InstalledBy J owner.val hitAddr :=
    patchedRead_implies_installed RPL E ctx C { d with oracle := H } (.verifier j) hitAddr owner.val hmarker
  have hsubLt := subEvents_beforeCall_lt_of_segment_patchedRead RPL E ctx D toIn C
    kSub pos j owner.val { d with oracle := H } pub ps hitAddr segment (budget d hd H) hmarker
  obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, _, _, hownPos, hcap⟩ :=
    hProv d hd H owner.val hitAddr hshown hinst hroot
  have hownLog := hownLogG hsubLt (by
    by_contra hbad
    exact hnoEarlier ⟨owner.val, hitAddr, hshown, hinst, hroot, hbad⟩)
  let rc := call { d with oracle := H } H owner.val hitAddr
  have htr := own_paths_raw_transfer rc.oracle H rc.ownPaths rc.auxiliary lane.1
    honlyOwn hauxCons hownLog (FS.eval_consistent H _)
  have hAccept : (eval K (AspisR33.HitMass.original D (decision separatedNode) (.done (toIn pub)))).2.2 = true := by
    change (eval K (AspisR33.HitMass.original D dsep (.done (toIn pub)))).2.2 = true
    rw [submission_source_verdict D (toIn pub) K]
    exact (congrArg Prod.fst (progRun_toHC K (AspisR33.HitMass.verifier D dsep (toIn pub)))).trans accepted
  have hQueryReads : VerifierQueryReadResidual
      (eval K (AspisR33.HitMass.original D (decision separatedNode) (.done (toIn pub)))).1 lane.1 := by
    intro av hav hqr
    change av ∈ (eval K (AspisR33.HitMass.original D dsep (.done (toIn pub)))).1 at hav
    rw [submission_source_reads, verifyI_reads] at hav
    have htrAv : TranscriptShape40 av.1 := queryRead_transcript40 av.1 hqr
    have hnone : findPatch ps av.1 = none := by
      cases hfind : findPatch ps av.1 with
      | none => rfl
      | some pair =>
        have hnt := (clean_root_patch_shown_root_fixB' RPL E V ctx D toIn law C pad kSub iv Q
          StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
          d H c hcleanF pos j pub ps hf segment av.1 pair.1 pair.2
          (List.mem_map.mpr ⟨av, hav, rfl⟩) hfind).2.2.1
        exact (hnt htrAv).elim
    have hmem := embed av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩) hnone
    have hconsK := FS.eval_consistent K (AspisR33.HitMass.verifier D dsep (toIn pub)) av hav
    have havEq : av = (av.1, H av.1) :=
      Prod.ext rfl (by simpa only [K, effective, hnone] using hconsK)
    exact havEq ▸ hmem
  have hPathCheck : VerifierRootCheckResidual D (.done (toIn pub)) K lane.1 k.val
      (node rc.left.root rc.right.root) := by
    obtain ⟨a_top, _, _, hNodes, hOpen⟩ := merged_structure K p q k.val hokM
    have hhitNeNone : findPatch ps hitAddr ≠ none :=
      segment_patched_find_pub RPL.base D toIn H J pos j pub ps hitAddr owner.val segment hmarker
    have hhitTop : hitAddr = a_top := by
      obtain ⟨av, hav, heq⟩ := List.mem_map.mp hhitM
      rcases hNodes av hav with h16 | hEq | ⟨m, hm, op, ht, ha, hr⟩
      · exact (leafHead16_not_root hitAddr (heq ▸ h16) hroot).elim
      · exact heq.symm.trans hEq
      · have hreadsOp : ∀ a ∈ op.reads node K, a ∈ (verifierLog D K (toIn pub)).map Prod.fst := by
          intro a ha'
          cases op with
          | left ch sb =>
            rcases List.mem_cons.mp ha' with rfl | ha'
            · change (Opening.left ch sb).address node K ∈ _
              rw [ha]; exact hsubM av hav
            · obtain ⟨av', hav', rfl⟩ := List.mem_map.mp (hr a ha')
              exact hsubM av' hav'
          | right sb ch =>
            rcases List.mem_cons.mp ha' with rfl | ha'
            · change (Opening.right sb ch).address node K ∈ _
              rw [ha]; exact hsubM av hav
            · obtain ⟨av', hav', rfl⟩ := List.mem_map.mp (hr a ha')
              exact hsubM av' hav'
        have hnone := (below_depth18_unpatched_fixD RPL E V ctx D toIn law C pad kSub iv Q
          StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
          call hProv d H c hclean7 pos j pub ps hf segment embed (by omega) op ht hreadsOp
          (op.address node K) (Opening.address_mem node K op)).1
        rw [ha, heq] at hnone
        exact (hhitNeNone hnone).elim
    intro q' hq' pos'
    have hqEq : q' = q := Option.some.inj (hq'.symm.trans hq)
    subst hqEq
    obtain ⟨op, ht, hpos, haddr, hreads⟩ := hOpen pos'
    refine ⟨op, hpos, haddr.trans (hhitTop.symm.trans htopEq), ?_⟩
    have htailLog : ∀ a ∈ (op.reads node K).tail, a ∈ (verifierLog D K (toIn pub)).map Prod.fst := by
      intro a ha
      obtain ⟨av, hav, rfl⟩ := List.mem_map.mp (hreads a ha)
      exact hsubM av hav
    cases op with
    | left ch sb =>
      intro a ha
      exact (below_depth18_unpatched_fixD RPL E V ctx D toIn law C pad kSub iv Q
        StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
        call hProv d H c hclean7 pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
    | right sb ch =>
      intro a ha
      exact (below_depth18_unpatched_fixD RPL E V ctx D toIn law C pad kSub iv Q
        StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
        call hProv d H c hclean7 pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
  exact ⟨hAccept, hQueryReads, hPathCheck, htr.1, htr.2.1, htr.2.2, hprovF, hownPos, hcap,
    ⟨hitAddr, hshown, hinst, hroot, rfl⟩⟩

theorem constructed_decode_at_fixD
    (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V)
    (hCalls : CallsBelow n C)
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hgram : DeliveredPatchGrammarOK RPL toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RPL StmtOK n)
    (hCoin : PatchAnswersCoinOnly RPL n P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK n labels extra)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ kSub)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hcleanAt : CleanRootNHDAtFixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n call owner k d H c) :
    PrefixDecodeResidual (rawDecoderAtFixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n call invOf d owner k)
      (eval H (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c H) := by
  have hfunc : PrefixFunctional
      (fun hc : (Bytes → State) × Coins => CleanRootNHDAtFixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n call owner k d hc.1 hc.2)
      (fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
        (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1))
      (fun hc => (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1).req) := by
    rintro ⟨H₁, c₁⟩ ⟨H₂, c₂⟩ hc₁ hc₂ hkey
    have h1 := constructed_source_checks_fixD RPL E V ctx D toIn law C pad kSub iv Q
      StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
      call hProv owner k d H₁ c₁ hc₁
    have h2 := constructed_source_checks_fixD RPL E V ctx D toIn law C pad kSub iv Q
      StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
      call hProv owner k d H₂ c₂ hc₂
    obtain ⟨x₁, frame₁, receipt₁⟩ := model_data_chain D _ _ (eval H₁ (progOf RPL E ctx D toIn C pad kSub d)) (invOf d owner k) h1.1 h1.2.1
    obtain ⟨x₂, frame₂, receipt₂⟩ := model_data_chain D _ _ (eval H₂ (progOf RPL E ctx D toIn C pad kSub d)) (invOf d owner k) h2.1 h2.2.1
    have hclean1 := hc₁.1.1.1
    have hclean2 := hc₂.1.1.1
    have habs := prefixKey_determines_absorb H₁ H₂ iv Q
      (eval H₁ (progOf RPL E ctx D toIn C pad kSub d))
      (eval H₂ (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₁ H₁)
      (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₂ H₂)
      x₁ x₂ frame₁ frame₂ receipt₁ receipt₂
      (FS.eval_consistent H₁ _) (FS.eval_consistent H₂ _)
      (count d hclean1.1 H₁) (count d hclean2.1 H₂) hclean1.2.2.1 hclean2.2.2.1 hkey
    cases r1 : (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₁ H₁).req with
    | mk a1 i1 =>
      cases r2 : (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₂ H₂).req with
      | mk a2 i2 =>
        have ha : a1 = a2 := by
          change (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₁ H₁).req.absorb =
            (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d c₂ H₂).req.absorb at habs
          rw [r1, r2] at habs; exact habs
        have hi : i1 = i2 := by
          have hi1 : i1 = invOf d owner k := by
            have := congrArg Req.inv r1; simpa [witnessAtD, modelRootData] using this.symm
          have hi2 : i2 = invOf d owner k := by
            have := congrArg Req.inv r2; simpa [witnessAtD, modelRootData] using this.symm
          exact hi1.trans hi2.symm
        dsimp only
        rw [r1, r2, ha, hi]
  let elig : (Bytes → State) × Coins → Prop :=
    fun hc => CleanRootNHDAtFixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n call owner k d hc.1 hc.2
  let key : (Bytes → State) × Coins → List (Bytes × State) × Bytes :=
    fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1)
  let req : (Bytes → State) × Coins → Req :=
    fun hc => (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1).req
  change familyDecoder elig key req (key ⟨H, c⟩).1 (key ⟨H, c⟩).2 = some (req ⟨H, c⟩)
  have witness : ∃ s, elig s ∧ key s = ((key ⟨H, c⟩).1, (key ⟨H, c⟩).2) := ⟨⟨H, c⟩, hcleanAt, rfl⟩
  simp only [familyDecoder, dif_pos witness]
  exact congrArg some (hfunc witness.choose ⟨H, c⟩ witness.choose_spec.1 hcleanAt witness.choose_spec.2)

theorem rootInclusion_fixD
    (StmtOK : Pub → Prop) (n P K : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V)
    (hCalls : CallsBelow n C)
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hgram : DeliveredPatchGrammarOK RPL toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RPL StmtOK n)
    (hCoin : PatchAnswersCoinOnly RPL n P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK n labels extra)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ kSub)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
    (hInv : ProviderCallInventoryDK RPL E ctx law C n K call invOf) :
    RootInclusionNHDFixB RPL E V ctx D toIn law C iv Q (coinTargets n labels extra) n call
      (progOf RPL E ctx D toIn C pad kSub)
      (fun d owner k => checkedSelectorK K (rawDecoderAtFixB RPL E V ctx D toIn law C pad kSub iv Q
        (coinTargets n labels extra) n call invOf d owner k)) := by
  intro d hd H c hrootNH hnoEarlier
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit (coinTargets n labels extra d) (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inr (Or.inl hit))
  by_cases dom : DomainPrefixHit (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inr (Or.inr dom))
  have noPre : ¬ PrecommitPrefixHit (eval H (progOf RPL E ctx D toIn C pad kSub d)) :=
    fun h => dom (Or.inl h)
  have noOpen : ¬ OpeningPrefixHit (eval H (progOf RPL E ctx D toIn C pad kSub d)) :=
    fun h => dom (Or.inr h)
  have hclean : CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) d H c :=
    ⟨hd, hrootNH, coll, hit, noPre⟩
  have hclean7 : CleanRootNHD7FixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) call d H c :=
    ⟨⟨hclean, noOpen⟩, hnoEarlier⟩
  obtain ⟨pos, j, pub, ps, kind, hitAddr, owner, hwt⟩ :=
    clean_root_witness_existsD RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra)
      hver budget d H c hclean
  have hownerLt : owner < n := shownByD_lt_of_callsBelow RPL E ctx n C hCalls { d with oracle := H } owner hwt.2.2.1
  have hkindLt : kind < 3 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hk3, _, _, _⟩ := hwt
    exact hk3
  let ownerFin : Fin n := ⟨owner, hownerLt⟩
  let kFin : Fin 3 := ⟨kind, hkindLt⟩
  have hcleanAt : CleanRootNHDAtFixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n call ownerFin kFin d H c :=
    ⟨hclean7, pos, j, pub, ps, hitAddr, hwt⟩
  obtain ⟨hAccept, hQuery, hPath, hOnlyOwn, hAuxCons, hOwnLog, hProvF, hOwnPos, _, ⟨addr', hshown', hinst', hroot', hopEq⟩⟩ :=
    constructed_source_checks_fixD RPL E V ctx D toIn law C pad kSub iv Q
      StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
      call hProv ownerFin kFin d H c hcleanAt
  have hDec := constructed_decode_at_fixD RPL E V ctx D toIn law C pad kSub iv Q
    StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
    call invOf hProv ownerFin kFin d H c hcleanAt
  let src := constructedSourceAtD RPL E V ctx D toIn C pad n call ownerFin kFin d c H
  let w := witnessAtD RPL E V ctx D toIn C pad n call invOf ownerFin kFin d c H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  let raw := rawDecoderAtFixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n call invOf d ownerFin kFin
  have hChain := (model_data_chain D src.prover src.programmed lane (invOf d ownerFin kFin) hAccept hQuery).choose_spec.2
  have hInvPull : Round102.RawScannerInside (AspisRR.Round70.pullback src.kind src.opened) w.blocks := by
    have h0 := model_data_inventory D src.prover src.programmed src.kind src.opened hAccept
    have checked := checked_positions D src.prover src.programmed H lane iv Q (coinTargets n labels extra d)
      src.kind src.root src.left src.right src.auxiliary src.ownPaths
      hPath hOnlyOwn hAuxCons hOwnLog hProvF (FS.eval_consistent H _) (count d hd H) coll hit
    have h1 := h0 (fun q hq pos => hOwnPos _ (List.mem_toFinset.mp (checked q hq pos)))
    simpa only [w, witnessAtD, modelRootData] using h1
  have hKindEq : src.kind = kFin.val := by
    change (constructedSourceAtD RPL E V ctx D toIn C pad n call ownerFin kFin d c H).kind = kFin.val
    unfold constructedSourceAtD
    rw [dif_pos hcleanAt.2]
  have hSub : AspisRR.Round70.pullback src.kind src.opened ⊆ invOf d ownerFin kFin := by
    rw [hKindEq, hopEq]
    exact (hInv d hd ownerFin kFin).2 H addr' hshown' hinst' hroot'
  have hInvW : Round102.RawScannerInside w.req.inv w.blocks :=
    rawScannerInside_mono hSub hInvPull
  have hCapK : (invOf d ownerFin kFin).card ≤ K := (hInv d hd ownerFin kFin).1
  have hPref := model_data_prefix_K K D src.prover src.programmed H lane iv Q (invOf d ownerFin kFin) raw hAccept hQuery
    (FS.eval_consistent H _) (count d hd H) coll hCapK hDec
  exact Or.inl ⟨ownerFin, kFin, (canonicalCut lane w).cut,
    eventAt_of_parts_K K raw iv Q lane (canonicalCut lane w)
      (canonicalCut_trace lane w hChain)
      (canonicalCut_fresh lane w) hPref hInvW (count d hd H) coll⟩

end FixBConsumers

end AspisRR.FixD

#check @AspisRR.FixD.ProviderRootDataCleanS
#check @AspisRR.FixD.providerRootDataCleanS_of_D
#check @AspisRR.FixD.subEvents_beforeCall_lt_of_segment_patchedRead
#check @AspisRR.FixD.rootInclusionNHD7_constructed_fixD
#check @AspisRR.FixD.rootInclusion_fixD
#print axioms AspisRR.FixD.providerRootDataCleanS_of_D
#print axioms AspisRR.FixD.subEvents_beforeCall_lt_of_segment_patchedRead
#print axioms AspisRR.FixD.rootInclusionNHD7_constructed_fixD
#print axioms AspisRR.FixD.rootInclusion_fixD
