import AspisRRSplitAHead

/-! Delivery-classified root branch ("Option A"), mirroring `AspisRRBlitzAll5Root`
with `ShownByD` + `InstalledBy`, `WithheldPatchFailureC`, `DeliveredPatchGrammar`,
`FixedDeliveredTargetCoverP`, and `PrecommitPrefixHit`.

No `exposed` and no `ProviderClassified` premise appear here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.SplitA
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3 AspisRR.BlitzB2cW4
open AspisRR.BlitzB2a AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3
open AspisRR.BlitzB2d (TranscriptShape BindingShape transcript_coverage)
open AspisRR.BlitzBoundary (mapProg extPub)
open AspisRR.BlitzAll4 AspisRR.BlitzAll5
open AspisRR.RealCaseR AspisRR.Round116.CachedScanner AspisRR.RealReuseKS
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
  AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse
attribute [local instance] Classical.propDecidable

private theorem leafRecorded_mono_pred {A D : Type} {n : Nat}
    {P Q : A → Prop} (hPQ : ∀ a, P a → Q a)
    (src dst : List (A × D)) (hsub : ∀ av ∈ src, av ∈ dst)
    (tree : PartialTree D n) (h : PartialTree.LeafRecorded P src tree) :
    PartialTree.LeafRecorded Q dst tree := by
  induction tree with
  | sealed _ => trivial
  | leaf _ => obtain ⟨a, ha, hmem⟩ := h; exact ⟨a, hPQ a ha, hsub _ hmem⟩
  | branch _ l r il ir => exact ⟨il h.1, ir h.2⟩

section RootLaneD
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)
variable (pad : Input) (kSub : Nat) (iv : State) (Q : Nat)
variable (tgt : Draw Secrets Bytes State Seed → List State)

/-- Delivery-classified provider root-call invariant (replaces `ProviderRootData`).
Quantifies over every root-class patch `addr` installed by a delivered successful call
`owner` (`ShownByD` ∧ `InstalledBy`); `exposed` plays no part. -/
def ProviderRootDataD
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
    ShownByD (simJournal RPL E ctx C {d with oracle := H}) owner →
    InstalledBy (simJournal RPL E ctx C {d with oracle := H}) owner addr →
    RootShape addr →
    let rc := call d H owner addr
    addr = node rc.left.root rc.right.root ∧
    Opening.ProviderReadsOwnPaths node rc.oracle rc.ownPaths (rc.auxiliary.map Prod.fst) ∧
    (∀ av ∈ rc.auxiliary, av.2 = rc.oracle av.1) ∧
    (∀ p ∈ rc.ownPaths, ∀ a ∈ p.reads node rc.oracle, (a, rc.oracle a) ∈ (eval H (progOf RPL E ctx D toIn C pad kSub d)).1) ∧
    ProviderFrontierResidual rc.left rc.right rc.auxiliary (tgt d) ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.left ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.right ∧
    ProviderOpenedPositionsResidual rc.root rc.left rc.right rc.opened ∧
    rc.opened.card ≤ 22

/-- Clean non-withheld root failure under delivery classification. -/
def CleanRootNHD (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins) : Prop :=
  d ∈ law.weights.map Prod.fst ∧
  ShownRootNHD RPL V D toIn (simJournal RPL E ctx C {d with oracle := H}) c ∧
  ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (progOf RPL E ctx D toIn C pad kSub d)) ∧
  ¬ TargetHit (tgt d) (eval H (progOf RPL E ctx D toIn C pad kSub d)) ∧
  ¬ PrecommitPrefixHit (eval H (progOf RPL E ctx D toIn C pad kSub d))

/-- Witness data extracted from a clean non-withheld root failure. -/
def RootWitnessTupleD (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (kind : Nat) (hitAddr : Bytes) (owner : Nat) : Prop :=
  let J := simJournal RPL E ctx C {d with oracle := H}
  FailAtC RPL V RelS (extPub toIn D c) J pos j pub ∧
  Aux.patchedRead (.verifier j) hitAddr owner ∈ auxOf J ∧
  ShownByD J owner ∧
  RootShape hitAddr ∧
  VerifierSegmentAtP RPL.base D toIn H J pos j pub ps ∧
  ∃ p q, AspisOneTx.parseReachedS (toIn pub).stored (AspisR33.Run.reached40 D (.done (toIn pub)) (effective ps H)) = some p ∧
    queries (AspisOneTx.take33 (AspisR33.Run.reached40 D (.done (toIn pub)) (effective ps H))) = some q ∧
    kind < 3 ∧
    hitAddr ∈ (eval (effective ps H) (merged separatedNode p q kind)).1.map Prod.fst ∧
    (eval (effective ps H) (merged separatedNode p q kind)).2 = true ∧
    ∀ av ∈ (eval (effective ps H) (merged separatedNode p q kind)).1,
      av.1 ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst

theorem clean_root_witness_existsD
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H c) :
    ∃ pos j pub ps kind hitAddr owner,
      RootWitnessTupleD RPL E V ctx D toIn C d H c pos j pub ps kind hitAddr owner := by
  obtain ⟨hd, ⟨fail, _⟩, _, _, _⟩ := hclean
  let J := simJournal RPL E ctx C {d with oracle := H}
  obtain ⟨pos, j, pub, hf, hitAddr, owner, hmarker, hshown, hroot⟩ := fail
  obtain ⟨ps, segment⟩ := simJournal_segment_pub D toIn RPL E ctx hver C {d with oracle := H} pos j pub hf.1
  have rawEmb := rawJournalEmbedding_ks_pub RPL E ctx D toIn hver C d H pad kSub pos j pub hf.1 (budget d hd H)
  obtain ⟨accepted, hitRead, _⟩ := segment_model_receipt_pub RPL.base D toIn H J pos j pub ps hitAddr owner _
    segment hf.1 hmarker rawEmb
  have notRow : hitAddr ∉ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst := by
    intro hmem
    obtain ⟨av, hav, heq⟩ := List.mem_map.mp hmem
    exact transcriptShape40_not_root hitAddr (heq ▸ rowsLog_transcript40 D (effective ps H) (toIn pub) av hav) hroot
  obtain ⟨p, q, hp, hq, kind, hkind3, hhitM, hokM, hsubM⟩ :=
    accepted_decision_root_tree D (effective ps H) (toIn pub) hitAddr accepted hitRead notRow
  exact ⟨pos, j, pub, ps, kind, hitAddr, owner, hf, hmarker, hshown, hroot, segment,
    p, q, hp, hq, hkind3, hhitM, hokM, hsubM⟩

private def defaultRootSourceD (pad : Input) : RootSource :=
  { prover := .done pad
    programmed := fun _ => 0
    kind := 0
    root := 0
    left := .sealed 0
    right := .sealed 0
    auxiliary := []
    ownPaths := []
    opened := ∅ }

def constructedSourceD
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (d : Draw Secrets Bytes State Seed) (c : Coins) (H : Bytes → State) : RootSource :=
  if h : ∃ pos j pub ps kind hitAddr owner,
      RootWitnessTupleD RPL E V ctx D toIn C d H c pos j pub ps kind hitAddr owner then
    let pos := h.choose
    let j := h.choose_spec.choose
    let pub := h.choose_spec.choose_spec.choose
    let ps := h.choose_spec.choose_spec.choose_spec.choose
    let kind := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let hitAddr := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let owner := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let rc := call d H owner hitAddr
    { prover := .done (toIn pub)
      programmed := effective ps H
      kind := kind
      root := rc.root
      left := rc.left
      right := rc.right
      auxiliary := rc.auxiliary
      ownPaths := rc.ownPaths
      opened := rc.opened }
  else defaultRootSourceD pad

private theorem clean_root_patch_shown_rootD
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

private theorem below_depth18_unpatchedD
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RPL toIn)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootDataD RPL E ctx D toIn law C pad kSub tgt call)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H c)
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
        have hrt := (clean_root_patch_shown_rootD RPL E V ctx D toIn law C pad kSub iv Q tgt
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
        obtain ⟨hshown, hinst, _, hroot⟩ := clean_root_patch_shown_rootD RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser hgram budget cover d H c hclean pos j pub ps hf segment
          top pair.1 pair.2 htopRead hfind
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLog, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hinst hroot
        let rc := call d H pair.2 top
        have htr := own_paths_raw_transfer rc.oracle H rc.ownPaths rc.auxiliary lane.1
          honlyOwn hauxCons hownLog hcons
        have hauxSub : ∀ av ∈ rc.auxiliary, av ∈ lane.1 := by
          intro av hav
          obtain ⟨p, hp, ha⟩ := htr.1 av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩)
          have hl := htr.2.2 p hp av.1 ha
          simpa only [← htr.2.1 av hav, Prod.mk.eta] using hl
        have hbuiltL := recorded_mono rc.left rc.auxiliary lane.1 hauxSub hprovF.1
        have hbuiltR := recorded_mono rc.right rc.auxiliary lane.1 hauxSub hprovF.2.1
        have hleavesL := leafRecorded_mono_pred saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.left hleafL
        have hleavesR := leafRecorded_mono_pred saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.right hleafR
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
        obtain ⟨hshown, hinst, _, hroot⟩ := clean_root_patch_shown_rootD RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser hgram budget cover d H c hclean pos j pub ps hf segment
          top pair.1 pair.2 htopRead hfind
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLog, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hinst hroot
        let rc := call d H pair.2 top
        have htr := own_paths_raw_transfer rc.oracle H rc.ownPaths rc.auxiliary lane.1
          honlyOwn hauxCons hownLog hcons
        have hauxSub : ∀ av ∈ rc.auxiliary, av ∈ lane.1 := by
          intro av hav
          obtain ⟨p, hp, ha⟩ := htr.1 av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩)
          have hl := htr.2.2 p hp av.1 ha
          simpa only [← htr.2.1 av hav, Prod.mk.eta] using hl
        have hbuiltL := recorded_mono rc.left rc.auxiliary lane.1 hauxSub hprovF.1
        have hbuiltR := recorded_mono rc.right rc.auxiliary lane.1 hauxSub hprovF.2.1
        have hleavesL := leafRecorded_mono_pred saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.left hleafL
        have hleavesR := leafRecorded_mono_pred saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.right hleafR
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

theorem constructed_source_checksD
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RPL toIn)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootDataD RPL E ctx D toIn law C pad kSub tgt call)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H c) :
    let src := constructedSourceD RPL E V ctx D toIn C pad call d c H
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
    src.opened.card ≤ 22 := by
  have hex := clean_root_witness_existsD RPL E V ctx D toIn law C pad kSub iv Q tgt
    hver budget d H c hclean
  dsimp only [constructedSourceD]
  rw [dif_pos hex]
  set pos := hex.choose
  set j := hex.choose_spec.choose
  set pub := hex.choose_spec.choose_spec.choose
  set ps := hex.choose_spec.choose_spec.choose_spec.choose
  set kind := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  set hitAddr := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  set owner := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hwt : RootWitnessTupleD RPL E V ctx D toIn C d H c pos j pub ps kind hitAddr owner :=
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hf, hmarker, hshown, hroot, segment, p, q, hp, hq, hkind3, hhitM, hokM, hsubM⟩ := hwt
  have hd := hclean.1
  let J := simJournal RPL E ctx C {d with oracle := H}
  let K := effective ps H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  have rawEmb := rawJournalEmbedding_ks_pub RPL E ctx D toIn hver C d H pad kSub pos j pub hf.1 (budget d hd H)
  obtain ⟨accepted, hitRead, embed⟩ := segment_model_receipt_pub RPL.base D toIn H J pos j pub ps hitAddr owner _
    segment hf.1 hmarker rawEmb
  have hinst : InstalledBy J owner hitAddr :=
    patchedRead_implies_installed RPL E ctx C {d with oracle := H} (.verifier j) hitAddr owner hmarker
  obtain ⟨htopEq, honlyOwn, hauxCons, hownLog, hprovF, _, _, hownPos, hcap⟩ :=
    hProv d hd H owner hitAddr hshown hinst hroot
  let rc := call d H owner hitAddr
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
        have hnt := (clean_root_patch_shown_rootD RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser hgram budget cover d H c hclean pos j pub ps hf segment
          av.1 pair.1 pair.2 (List.mem_map.mpr ⟨av, hav, rfl⟩) hfind).2.2.1
        exact (hnt htrAv).elim
    have hmem := embed av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩) hnone
    have hconsK := FS.eval_consistent K (AspisR33.HitMass.verifier D dsep (toIn pub)) av hav
    have havEq : av = (av.1, H av.1) :=
      Prod.ext rfl (by simpa only [K, effective, hnone] using hconsK)
    exact havEq ▸ hmem
  have hPathCheck : VerifierRootCheckResidual D (.done (toIn pub)) K lane.1 kind
      (node rc.left.root rc.right.root) := by
    obtain ⟨a_top, _, _, hNodes, hOpen⟩ := merged_structure K p q kind hokM
    have hhitNeNone : findPatch ps hitAddr ≠ none :=
      segment_patched_find_pub RPL.base D toIn H J pos j pub ps hitAddr owner segment hmarker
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
        have hnone := (below_depth18_unpatchedD RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser hgram budget cover count call hProv d H c hclean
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
      exact (below_depth18_unpatchedD RPL E V ctx D toIn law C pad kSub iv Q tgt
        hver hstmt parser hgram budget cover count call hProv d H c hclean
        pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
    | right sb ch =>
      intro a ha
      exact (below_depth18_unpatchedD RPL E V ctx D toIn law C pad kSub iv Q tgt
        hver hstmt parser hgram budget cover count call hProv d H c hclean
        pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
  exact ⟨hAccept, hQueryReads, hPathCheck, htr.1, htr.2.1, htr.2.2, hprovF, hownPos, hcap⟩

/-- Delivery-classified provider-history ownership premise (replaces
`ProviderHistoryInventoryOwned`). -/
def ProviderHistoryInventoryOwnedD
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H₁ H₂ : Bytes → State) (c₁ c₂ : Coins),
    CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H₁ c₁ →
    CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H₂ c₂ →
    prefixKey (eval H₁ (progOf RPL E ctx D toIn C pad kSub d))
        ((constructedSourceD RPL E V ctx D toIn C pad call d c₁ H₁).witness D) =
      prefixKey (eval H₂ (progOf RPL E ctx D toIn C pad kSub d))
        ((constructedSourceD RPL E V ctx D toIn C pad call d c₂ H₂).witness D) →
    (constructedSourceD RPL E V ctx D toIn C pad call d c₁ H₁).inventory =
      (constructedSourceD RPL E V ctx D toIn C pad call d c₂ H₂).inventory

def rawDecoderD
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (d : Draw Secrets Bytes State Seed) : List (Bytes × State) → Bytes → Option Req :=
  familyDecoder
    (fun hc : (Bytes → State) × Coins => CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d hc.1 hc.2)
    (fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
      ((constructedSourceD RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D))
    (fun hc => ((constructedSourceD RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D).req)

theorem constructed_decodeD
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RPL toIn)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootDataD RPL E ctx D toIn law C pad kSub tgt call)
    (hHist : ProviderHistoryInventoryOwnedD RPL E V ctx D toIn law C pad kSub iv Q tgt call)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H c) :
    PrefixDecodeResidual (rawDecoderD RPL E V ctx D toIn law C pad kSub iv Q tgt call d)
      (eval H (progOf RPL E ctx D toIn C pad kSub d))
      ((constructedSourceD RPL E V ctx D toIn C pad call d c H).witness D) := by
  have hfunc : PrefixFunctional
      (fun hc : (Bytes → State) × Coins => CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d hc.1 hc.2)
      (fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
        ((constructedSourceD RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D))
      (fun hc => ((constructedSourceD RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D).req) := by
    rintro ⟨H₁, c₁⟩ ⟨H₂, c₂⟩ hc₁ hc₂ hkey
    have h1 := constructed_source_checksD RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser hgram budget cover count call hProv d H₁ c₁ hc₁
    have h2 := constructed_source_checksD RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser hgram budget cover count call hProv d H₂ c₂ hc₂
    obtain ⟨x₁, frame₁, receipt₁⟩ := model_data_chain D _ _ (eval H₁ (progOf RPL E ctx D toIn C pad kSub d)) _ h1.1 h1.2.1
    obtain ⟨x₂, frame₂, receipt₂⟩ := model_data_chain D _ _ (eval H₂ (progOf RPL E ctx D toIn C pad kSub d)) _ h2.1 h2.2.1
    have habs := prefixKey_determines_absorb H₁ H₂ iv Q
      (eval H₁ (progOf RPL E ctx D toIn C pad kSub d))
      (eval H₂ (progOf RPL E ctx D toIn C pad kSub d))
      ((constructedSourceD RPL E V ctx D toIn C pad call d c₁ H₁).witness D)
      ((constructedSourceD RPL E V ctx D toIn C pad call d c₂ H₂).witness D)
      x₁ x₂ frame₁ frame₂ receipt₁ receipt₂
      (FS.eval_consistent H₁ _) (FS.eval_consistent H₂ _)
      (count d hc₁.1 H₁) (count d hc₂.1 H₂) hc₁.2.2.1 hc₂.2.2.1 hkey
    have hinv := hHist d hc₁.1 H₁ H₂ c₁ c₂ hc₁ hc₂ hkey
    cases r1 : ((constructedSourceD RPL E V ctx D toIn C pad call d c₁ H₁).witness D).req with
    | mk a1 i1 =>
      cases r2 : ((constructedSourceD RPL E V ctx D toIn C pad call d c₂ H₂).witness D).req with
      | mk a2 i2 =>
        have ha : a1 = a2 := by
          change ((constructedSourceD RPL E V ctx D toIn C pad call d c₁ H₁).witness D).req.absorb =
            ((constructedSourceD RPL E V ctx D toIn C pad call d c₂ H₂).witness D).req.absorb at habs
          rw [r1, r2] at habs; exact habs
        have hi : i1 = i2 := by
          have hi1 : i1 = (constructedSourceD RPL E V ctx D toIn C pad call d c₁ H₁).inventory := by
            have := congrArg Req.inv r1; simpa [RootSource.witness, modelRootData] using this.symm
          have hi2 : i2 = (constructedSourceD RPL E V ctx D toIn C pad call d c₂ H₂).inventory := by
            have := congrArg Req.inv r2; simpa [RootSource.witness, modelRootData] using this.symm
          exact hi1.trans (hinv.trans hi2.symm)
        dsimp only
        rw [r1, r2, ha, hi]
  let elig : (Bytes → State) × Coins → Prop :=
    fun hc => CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d hc.1 hc.2
  let key : (Bytes → State) × Coins → List (Bytes × State) × Bytes :=
    fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
      ((constructedSourceD RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D)
  let req : (Bytes → State) × Coins → Req :=
    fun hc => ((constructedSourceD RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D).req
  change familyDecoder elig key req (key ⟨H, c⟩).1 (key ⟨H, c⟩).2 = some (req ⟨H, c⟩)
  have witness : ∃ s, elig s ∧ key s = ((key ⟨H, c⟩).1, (key ⟨H, c⟩).2) := ⟨⟨H, c⟩, hclean, rfl⟩
  simp only [familyDecoder, dif_pos witness]
  exact congrArg some (hfunc witness.choose ⟨H, c⟩ witness.choose_spec.1 hclean witness.choose_spec.2)

theorem rootInclusionNHD_constructed
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (hgram : DeliveredPatchGrammar RPL toIn)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootDataD RPL E ctx D toIn law C pad kSub tgt call)
    (hHist : ProviderHistoryInventoryOwnedD RPL E V ctx D toIn law C pad kSub iv Q tgt call) :
    RootInclusionNHD RPL E V ctx D toIn C law (progOf RPL E ctx D toIn C pad kSub)
      (fun d => checkedSelector (rawDecoderD RPL E V ctx D toIn law C pad kSub iv Q tgt call d))
      iv Q tgt := by
  intro d hd H c hrootNH
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit (tgt d) (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inr (Or.inl hit))
  by_cases pre : PrecommitPrefixHit (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inr (Or.inr pre))
  have hclean : CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H c :=
    ⟨hd, hrootNH, coll, hit, pre⟩
  obtain ⟨hAccept, hQuery, hPath, hOnlyOwn, hAuxCons, hOwnLog, hProvF, hOwnPos, hCap⟩ :=
    constructed_source_checksD RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser hgram budget cover count call hProv d H c hclean
  have hDec := constructed_decodeD RPL E V ctx D toIn law C pad kSub iv Q tgt
    hver hstmt parser hgram budget cover count call hProv hHist d H c hclean
  let src := constructedSourceD RPL E V ctx D toIn C pad call d c H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  let raw := rawDecoderD RPL E V ctx D toIn law C pad kSub iv Q tgt call d
  have hChain := (model_data_chain D src.prover src.programmed lane src.inventory hAccept hQuery).choose_spec.2
  have hInv : Round102.RawScannerInside (src.witness D).req.inv (src.witness D).blocks := by
    apply model_data_inventory D src.prover src.programmed src.kind src.opened hAccept
    have checked := checked_positions D src.prover src.programmed H lane iv Q (tgt d)
      src.kind src.root src.left src.right src.auxiliary src.ownPaths
      hPath hOnlyOwn hAuxCons hOwnLog hProvF (FS.eval_consistent H _) (count d hd H) coll hit
    intro q hq pos
    exact hOwnPos _ (List.mem_toFinset.mp (checked q hq pos))
  have hCap264 : src.inventory.card ≤ 264 :=
    (inventory_le_88 src.kind src.opened hCap).trans (by omega)
  have hPref := model_data_prefix D src.prover src.programmed H lane iv Q src.inventory raw hAccept hQuery
    (FS.eval_consistent H _) (count d hd H) coll hCap264 hDec
  exact Or.inl ⟨(canonicalCut lane (src.witness D)).cut,
    eventAt_of_parts raw iv Q lane (canonicalCut lane (src.witness D))
      (canonicalCut_trace lane (src.witness D) hChain)
      (canonicalCut_fresh lane (src.witness D)) hPref hInv (count d hd H) coll⟩

end RootLaneD
end AspisRR.SplitA

set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.constructed_source_checksD
#print axioms AspisRR.SplitA.constructed_source_checksD
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.constructed_decodeD
#print axioms AspisRR.SplitA.constructed_decodeD
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.rootInclusionNHD_constructed
#print axioms AspisRR.SplitA.rootInclusionNHD_constructed
end
