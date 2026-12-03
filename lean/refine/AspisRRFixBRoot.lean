import AspisRRFixBHead
import AspisRRMergeARoot

/-! Cover-free root inclusion + parameterized inventory cap `K` (F1 + notes items 18, 21):
- Replaces hardcoded `264` with arbitrary parameter `K : Nat` (`kernelC K`; privacy lane uses `K = 704`).
- Eliminates `FixedDeliveredTargetCoverP` from `rootInclusion_fixB` and `third_wave_fresh_bound_fixB`,
  using `PatchAnswersCoinOnly` + `DeliveredTranscriptPred` + `DeliveredPatchGrammarOK` + `NoPatchOnFailure`.
- Uses `DomainPrefixHit` (`PrecommitPrefixHit ∨ OpeningPrefixHit`, lazy bound `Q * 16842752 / |State|`). -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixB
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
open AspisRR.SplitA AspisRR.MergeA
open AspisRR.BlitzAll7 (patchesBeforeCall NoEarlierBelowRootPatch rawScannerInside_mono)
open AspisRR.RealCaseR AspisRR.Round116.CachedScanner AspisRR.RealReuseKS
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
  AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse
  AspisRR.RealSwap
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1.BinCombinedMerkleCollision (Coll kappa)
attribute [local instance] Classical.propDecidable

/-! ### 1. Parameterized inventory cap `K` (`checkedSelectorK`, `caseR_lazy_K`, `eventAt_of_parts_K`) -/

def checkedSelectorK (K : Nat) (raw : List (Bytes × State) → Bytes → Option Req)
    (log : List (Bytes × State)) (a : Bytes) : Option Req :=
  (raw log a).bind fun g => if ValidReq K log g then some g else none

theorem checkedSelectorK_valid (K : Nat) (raw : List (Bytes × State) → Bytes → Option Req)
    (log : List (Bytes × State)) (a : Bytes) (g : Req)
    (chosen : checkedSelectorK K raw log a = some g) : ValidReq K log g := by
  unfold checkedSelectorK at chosen
  cases h : raw log a with
  | none => simp only [h, Option.bind_none] at chosen; contradiction
  | some r =>
    simp only [h, Option.bind_some] at chosen
    split at chosen
    · rename_i valid; cases chosen; exact valid
    · contradiction

theorem checkedSelectorK_preserves (K : Nat) (raw : List (Bytes × State) → Bytes → Option Req)
    (log : List (Bytes × State)) (a : Bytes) (g : Req)
    (chosen : raw log a = some g) (valid : ValidReq K log g) :
    checkedSelectorK K raw log a = some g := by
  simp only [checkedSelectorK, chosen, Option.bind_some, if_pos valid]

def PrefixProposalK {O : Type} (K : Nat) (raw : List (Bytes × State) → Bytes → Option Req)
    (v : LView Bytes State O) (w : RootData) : Prop :=
  raw (v.1.take w.cut) w.read.1 = some w.req ∧ ValidReq K (v.1.take w.cut) w.req

theorem canonical_prefix_of_decode_K {O : Type} (K : Nat)
    (raw : List (Bytes × State) → Bytes → Option Req)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (v : LView Bytes State O) (w : RootData) (x : AspisRR.Public)
    (frame : AspisRR.Round84.Frame x .opening w.req.absorb)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (receipt : ChainReceipt w.req.absorb w.states w.blocks v)
    (cap : w.req.inv.card ≤ K)
    (decode : PrefixDecodeResidual raw v w) :
    PrefixProposalK K raw v (canonicalCut v w) := by
  refine ⟨decode, ⟨x, .opening, frame, by intro h; cases h⟩, ?_, cap⟩
  exact canonical_absorb_cached H iv Q v w consistent budget clean receipt

theorem model_data_prefix_K {O : Type} (K : Nat) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (K_or H : Bytes → State) (lane : LView Bytes State O) (iv : State) (Q : Nat)
    (inv : Finset (Fin (2^18))) (raw : List (Bytes × State) → Bytes → Option Req)
    (accepted : (eval K_or (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true)
    (survives : VerifierQueryReadResidual
      (eval K_or (AspisR33.HitMass.original D (decision separatedNode) P)).1 lane.1)
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (budget : firstReads emptyTable lane.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q lane)
    (cap : inv.card ≤ K)
    (decode : PrefixDecodeResidual raw lane (modelRootData D P K_or inv)) :
    PrefixProposalK K raw lane (canonicalCut lane (modelRootData D P K_or inv)) := by
  obtain ⟨x, frame, receipt⟩ := model_data_chain D P K_or lane inv accepted survives
  exact canonical_prefix_of_decode_K K raw H iv Q lane _ x frame consistent budget clean receipt cap decode

theorem eventAt_of_parts_K {O : Type} (K : Nat) (raw : List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q : Nat) (v : LView Bytes State O) (w : RootData)
    (tr : RootTrace v w) (fresh : FreshCut v w) (proposal : PrefixProposalK K raw v w)
    (inside : Round102.RawScannerInside w.req.inv w.blocks)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v) :
    EventAt (checkedSelectorK K raw) iv Q [] w.cut v := by
  refine ⟨w.read, w.req, tr.1, ?_, ?_⟩
  · simpa only [List.nil_append] using
      checkedSelectorK_preserves K raw _ _ _ proposal.1 proposal.2
  · change ∃ states blocks,
      ChainReceipt w.req.absorb states blocks
        (([] ++ v.1.take w.cut) ++ v.1.drop w.cut, v.2) ∧
      (∀ i, RealCaseR.prefixTable ([] ++ v.1.take w.cut)
        (Fixed.challengeInput (states i)) = none) ∧
      firstReads emptyTable (([] ++ v.1.take w.cut) ++ v.1.drop w.cut) ≤ Q ∧
      ¬ BinCombinedMerkleCollision.Coll iv Q
        ((([] ++ v.1.take w.cut) ++ v.1.drop w.cut, v.2) : LView Bytes State O) ∧
      Round102.RawScannerInside w.req.inv blocks
    simpa only [List.nil_append, List.take_append_drop, Prod.mk.eta] using
      (show ∃ states blocks, ChainReceipt w.req.absorb states blocks v ∧
        (∀ i, RealCaseR.prefixTable (v.1.take w.cut)
          (Fixed.challengeInput (states i)) = none) ∧
        firstReads emptyTable v.1 ≤ Q ∧ ¬ BinCombinedMerkleCollision.Coll iv Q v ∧
        Round102.RawScannerInside w.req.inv blocks from
          ⟨w.states, w.blocks, tr.2, fresh, budget, clean, inside⟩)

theorem caseR_lazy_K {O : Type} (K : Nat) (sel : List (Bytes × State) → Bytes → Option Req) (iv : State) (N : Nat)
    (valid : ∀ log a g, sel log a = some g → ValidReq K log g)
    (p : LProgram Bytes State O) (count : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p (fun _ => none) (fun v => indicator (∃ j, EventAt sel iv N [] j v)) ≤ (N : ℚ) * kernelC K := by
  have hk := caseR_union sel iv N K N valid p count
  have e : (fun v : LView Bytes State O => indicator (∃ j, EventAt sel iv N [] j v)) =
      (fun r => @ite ℚ (∃ j, EventAt sel iv N [] j r) (Classical.propDecidable _) 1 0) := by
    funext v
    unfold indicator
    split_ifs <;> rfl
  exact le_trans (le_of_eq (congrArg (lazyMean p (fun _ => none)) e)) hk

private theorem lazyMean_exists_listK {α O : Type} (p : LProgram Bytes State O)
    (P : α → LView Bytes State O → Prop) (B : ℚ)
    (hB : ∀ a, lazyMean p (fun _ => none) (fun v => indicator (P a v)) ≤ B) :
    ∀ xs : List α,
      lazyMean p (fun _ => none) (fun v => indicator (∃ a ∈ xs, P a v)) ≤ (xs.length : ℚ) * B
  | [] => by
    have h0 : (fun v : LView Bytes State O => indicator (∃ a ∈ ([] : List α), P a v)) = fun _ => 0 := by
      funext v; simp [indicator]
    rw [h0, lazyMean_zero]; norm_num
  | a :: xs => by
    have hle : ∀ v : LView Bytes State O,
        indicator (∃ b ∈ a :: xs, P b v) ≤ indicator (P a v) + indicator (∃ b ∈ xs, P b v) := by
      intro v
      unfold indicator
      by_cases ha : P a v
      · by_cases hxs : ∃ b ∈ xs, P b v
        · have hall : ∃ b ∈ a :: xs, P b v := ⟨a, List.mem_cons_self .., ha⟩
          simp [ha, hxs, hall]
        · have hall : ∃ b ∈ a :: xs, P b v := ⟨a, List.mem_cons_self .., ha⟩
          simp [ha, hxs, hall]
      · by_cases hxs : ∃ b ∈ xs, P b v
        · obtain ⟨b, hb, hPb⟩ := hxs
          have hall : ∃ b ∈ a :: xs, P b v := ⟨b, List.mem_cons_of_mem _ hb, hPb⟩
          simp [ha, hall, show ∃ b ∈ xs, P b v from ⟨b, hb, hPb⟩]
        · have hall : ¬ (∃ b ∈ a :: xs, P b v) := by
            rintro ⟨b, hb, hPb⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ha hPb
            · exact hxs ⟨b, hb', hPb⟩
          simp [ha, hxs, hall]
    have hmono := lazyMean_mono p (fun _ => none) hle
    rw [lazyMean_add] at hmono
    have ih := lazyMean_exists_listK p P B hB xs
    have h1 := hB a
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private theorem caseR_lazy_fin3_K {O : Type} (n K : Nat)
    (sel : Fin n → Fin 3 → List (Bytes × State) → Bytes → Option Req) (iv : State) (N : Nat)
    (valid : ∀ owner k log a g, sel owner k log a = some g → ValidReq K log g)
    (p : LProgram Bytes State O) (count : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p (fun _ => none)
      (fun v => indicator (∃ (owner : Fin n) (k : Fin 3) (j : Nat), EventAt (sel owner k) iv N [] j v)) ≤
      ((n * 3 : Nat) : ℚ) * ((N : ℚ) * kernelC K) := by
  let pairs : List (Fin n × Fin 3) :=
    (List.finRange n).flatMap (fun owner => (List.finRange 3).map (fun k => (owner, k)))
  have hlen : pairs.length = n * 3 := by
    simp [pairs, List.length_flatMap, List.length_finRange, List.sum_replicate]
  have heq : (fun v : LView Bytes State O =>
      indicator (∃ (owner : Fin n) (k : Fin 3) (j : Nat), EventAt (sel owner k) iv N [] j v)) =
      (fun v => indicator (∃ pk ∈ pairs, ∃ j, EventAt (sel pk.1 pk.2) iv N [] j v)) := by
    funext v
    congr 1
    apply propext
    constructor
    · rintro ⟨owner, k, j, hj⟩
      exact ⟨(owner, k), List.mem_flatMap.mpr ⟨owner, List.mem_finRange owner,
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩, j, hj⟩
    · rintro ⟨⟨owner, k⟩, _, j, hj⟩
      exact ⟨owner, k, j, hj⟩
  rw [heq]
  have hbound := lazyMean_exists_listK p
    (fun (pk : Fin n × Fin 3) v => ∃ j, EventAt (sel pk.1 pk.2) iv N [] j v)
    ((N : ℚ) * kernelC K)
    (fun pk => caseR_lazy_K K (sel pk.1 pk.2) iv N (valid pk.1 pk.2) p count)
    pairs
  simpa only [hlen] using hbound

private theorem leafRecorded_mono_predK {A D : Type} {n : Nat}
    {P Q : A → Prop} (hPQ : ∀ a, P a → Q a)
    (l1 l2 : List (A × D)) (hsub : ∀ x ∈ l1, x ∈ l2)
    (t : PartialTree D n) (h : PartialTree.LeafRecorded P l1 t) :
    PartialTree.LeafRecorded Q l2 t := by
  induction t with
  | sealed _ => trivial
  | leaf _ => obtain ⟨a, ha, hmem⟩ := h; exact ⟨a, hPQ a ha, hsub _ hmem⟩
  | branch _ l r il ir => exact ⟨il h.1, ir h.2⟩

/-! ### 2. Parameterized inventory premise and cover-free root inclusion -/

section FixBRoot
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)
variable (pad : Input) (kSub : Nat) (iv : State) (Q : Nat)

/-- Per-call inventory premise parameterized by arbitrary cap `K` (e.g. `K = 704` for eight
attempts × 88 positions per notes items 18 and 21). -/
def ProviderCallInventoryDK
    (n K : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18))) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (owner : Fin n) (k : Fin 3),
    (invOf d owner k).card ≤ K ∧
    ∀ (H : Bytes → State) (addr : Bytes),
      let dH := { d with oracle := H }
      let J := simJournal RPL E ctx C dH
      ShownByD J owner.val →
      InstalledBy J owner.val addr →
      RootShape addr →
      AspisRR.Round70.pullback k.val (call dH H owner.val addr).opened ⊆ invOf d owner k

/-- Clean non-withheld root failure excluding `Coll`, `TargetHit`, and `DomainPrefixHit`. -/
def CleanRootNHDFixB
    (tgt : Draw Secrets Bytes State Seed → List State)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins) : Prop :=
  CleanRootNHD RPL E V ctx D toIn law C pad kSub iv Q tgt d H c ∧
  ¬ OpeningPrefixHit (eval H (progOf RPL E ctx D toIn C pad kSub d))

def CleanRootNHD7FixB
    (tgt : Draw Secrets Bytes State Seed → List State)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins) : Prop :=
  CleanRootNHDFixB RPL E V ctx D toIn law C pad kSub iv Q tgt d H c ∧
  ¬ EarlierBelowRootPatchHitD RPL E ctx C call { d with oracle := H }

def CleanRootNHDAtFixB
    (tgt : Draw Secrets Bytes State Seed → List State)
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins) : Prop :=
  CleanRootNHD7FixB RPL E V ctx D toIn law C pad kSub iv Q tgt call d H c ∧
  ∃ pos j pub ps hitAddr,
    RootWitnessTupleD RPL E V ctx D toIn C d H c pos j pub ps k.val hitAddr owner.val

private theorem clean_root_patch_shown_root_fixB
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

private theorem below_depth18_unpatched_fixB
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
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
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
        have hrt := (clean_root_patch_shown_root_fixB RPL E V ctx D toIn law C pad kSub iv Q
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
        obtain ⟨hshown, hinst, _, hroot⟩ := clean_root_patch_shown_root_fixB RPL E V ctx D toIn law C pad kSub iv Q
          StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
          d H c hcleanF pos j pub ps hf segment top pair.1 pair.2 htopRead hfind
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hinst hroot
        have hownLog := hownLogG (by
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
        have hleavesL := leafRecorded_mono_predK saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.left hleafL
        have hleavesR := leafRecorded_mono_predK saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.right hleafR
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
        obtain ⟨hshown, hinst, _, hroot⟩ := clean_root_patch_shown_root_fixB RPL E V ctx D toIn law C pad kSub iv Q
          StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
          d H c hcleanF pos j pub ps hf segment top pair.1 pair.2 htopRead hfind
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hinst hroot
        have hownLog := hownLogG (by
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
        have hleavesL := leafRecorded_mono_predK saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.left hleafL
        have hleavesR := leafRecorded_mono_predK saltedLeaf_head16 rc.auxiliary lane.1 hauxSub rc.right hleafR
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

theorem constructed_source_checks_fixB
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
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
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
  obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, _, _, hownPos, hcap⟩ :=
    hProv d hd H owner.val hitAddr hshown hinst hroot
  have hownLog := hownLogG (by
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
        have hnt := (clean_root_patch_shown_root_fixB RPL E V ctx D toIn law C pad kSub iv Q
          StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
          d H c hcleanF pos j pub ps hf segment av.1 pair.1 pair.2 (List.mem_map.mpr ⟨av, hav, rfl⟩) hfind).2.2.1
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
        have hnone := (below_depth18_unpatched_fixB RPL E V ctx D toIn law C pad kSub iv Q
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
      exact (below_depth18_unpatched_fixB RPL E V ctx D toIn law C pad kSub iv Q
        StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
        call hProv d H c hclean7 pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
    | right sb ch =>
      intro a ha
      exact (below_depth18_unpatched_fixB RPL E V ctx D toIn law C pad kSub iv Q
        StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
        call hProv d H c hclean7 pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
  exact ⟨hAccept, hQueryReads, hPathCheck, htr.1, htr.2.1, htr.2.2, hprovF, hownPos, hcap,
    ⟨hitAddr, hshown, hinst, hroot, rfl⟩⟩

def rawDecoderAtFixB
    (tgt : Draw Secrets Bytes State Seed → List State)
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (d : Draw Secrets Bytes State Seed) (owner : Fin n) (k : Fin 3) :
    List (Bytes × State) → Bytes → Option Req :=
  familyDecoder
    (fun hc : (Bytes → State) × Coins => CleanRootNHDAtFixB RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d hc.1 hc.2)
    (fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1))
    (fun hc => (witnessAtD RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1).req)

theorem constructed_decode_at_fixB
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
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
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
    have h1 := constructed_source_checks_fixB RPL E V ctx D toIn law C pad kSub iv Q
      StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
      call hProv owner k d H₁ c₁ hc₁
    have h2 := constructed_source_checks_fixB RPL E V ctx D toIn law C pad kSub iv Q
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

/-! ### 3. Composed `RootInclusionNHDFixB` and `third_wave_fresh_bound_fixB` -/

def RootInclusionNHDFixB {O : Type}
    (tgt : Draw Secrets Bytes State Seed → List State)
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → Fin n → Fin 3 → List (Bytes × State) → Bytes → Option Req) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownRootNHD RPL V D toIn (simJournal RPL E ctx C { d with oracle := H }) c →
    ¬ EarlierBelowRootPatchHitD RPL E ctx C call { d with oracle := H } →
      (∃ (owner : Fin n) (k : Fin 3) (j : Nat), EventAt (sel d owner k) iv Q [] j (eval H (prog d))) ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (prog d)) ∨
      TargetHit (tgt d) (eval H (prog d)) ∨
      DomainPrefixHit (eval H (prog d))

theorem rootInclusion_fixB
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
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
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
    constructed_source_checks_fixB RPL E V ctx D toIn law C pad kSub iv Q
      StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
      call hProv ownerFin kFin d H c hcleanAt
  have hDec := constructed_decode_at_fixB RPL E V ctx D toIn law C pad kSub iv Q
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

private theorem mass_le_lazy4F {O : Type} (law : HonestCall.Law (Draw Secrets Bytes State Seed))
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
    have hm : z.1 ∈ law.weights.map Prod.fst := List.mem_map.mpr ⟨z, hz, rfl⟩
    have a0 := mass_mono olaw _ _ (fun H h => hincl z.1 hm H h)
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

private theorem cmean_le_lazy4F {O : Type} (law : HonestCall.Law (Draw Secrets Bytes State Seed))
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
        cmean_mono (fun c => mass_le_lazy4F law olaw hI prog hG (ev c) E1 E2 E3 E4 B1 B2 B3 B4 (hincl c) h1 h2 h3 h4)
    _ = B1 + B2 + B3 + B4 := cmean_const _

/-- Fresh-failure bound without `FixedDeliveredTargetCoverP` and with parameterized inventory cap `K`. -/
theorem third_wave_fresh_bound_fixB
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
    (olaw : HonestCall.Law (Bytes → State))
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ kSub)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (sel : Draw Secrets Bytes State Seed → Fin n → Fin 3 → List (Bytes × State) → Bytes → Option Req)
    (beta B1 B3 B4 : ℚ)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (progOf RPL E ctx D toIn C pad kSub d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (progOf RPL E ctx D toIn C pad kSub d)).1.length ≤ Q)
    (hvalid : ∀ d owner k log a g, sel d owner k log a = some g → ValidReq K log g)
    (hTgt : TargetHitBound law (progOf RPL E ctx D toIn C pad kSub) (coinTargets n labels extra) beta)
    (hRt : RootInclusionNHDFixB RPL E V ctx D toIn law C iv Q (coinTargets n labels extra) n call
      (progOf RPL E ctx D toIn C pad kSub) sel)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (h1 : cmean (fun c : Coins => law.mass (fun d => VPFailC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B1)
    (h3 : cmean (fun c : Coins => law.mass (fun d => WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3) :
    cmean (fun c : Coins => law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤
      B1 + (((n * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K) + kappa Q + beta + (Q : ℚ) * 16842752 / Fintype.card State) + B4 + B3 := by
  let prog := progOf RPL E ctx D toIn C pad kSub
  have hb2Clean : cmean (fun c : Coins => law.mass (fun d =>
      ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c ∧
      ¬ EarlierBelowRootPatchHitD RPL E ctx C call d)) ≤
        ((n * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K) + kappa Q + beta + (Q : ℚ) * 16842752 / Fintype.card State := by
    apply cmean_le_lazy4F law olaw hI prog hG
      (fun c d => ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c ∧
        ¬ EarlierBelowRootPatchHitD RPL E ctx C call d)
      (fun d v => ∃ (owner : Fin n) (k : Fin 3) (j : Nat), EventAt (sel d owner k) iv Q [] j v)
      (fun _ v => BinCombinedMerkleCollision.Coll iv Q v)
      (fun d v => TargetHit (coinTargets n labels extra d) v)
      (fun _ v => DomainPrefixHit v)
      (((n * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K)) (kappa Q) beta ((Q : ℚ) * 16842752 / Fintype.card State)
    · intro c d hd H hnh
      have hfirst : firstReads emptyTable (eval H (prog d)).1 ≤ Q :=
        (firstReads_le_len emptyTable _).trans (hcount d hd H)
      rcases shownReuseD_split_fixB RPL E V ctx D toIn C StmtOK n P labels extra iv Q
          hver hstmt parser hCalls hgram hNoFail hCoin hPred d H (hStmtOK d hd)
          pad kSub (budget d hd H) hfirst c hnh.1.1 with
          hit | dom | coll | hid | rt
      · exact Or.inr (Or.inr (Or.inl hit))
      · exact Or.inr (Or.inr (Or.inr dom))
      · exact Or.inr (Or.inl coll)
      · exact (hnh.1.2 hid).elim
      · exact hRt d hd H c ⟨rt, hnh.1.2⟩ hnh.2
    · intro d hd; exact caseR_lazy_fin3_K n K (sel d) iv Q (hvalid d) (prog d) (hcount d hd)
    · intro d hd; exact coll_lazy iv Q (prog d) (hcount d hd)
    · exact hTgt
    · intro d hd; exact domainPrefixHit_lazy (prog d) Q (hcount d hd)
  have hb2Split : ∀ c : Coins,
      law.mass (fun d => ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c) ≤
      law.mass (fun d => ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c ∧
        ¬ EarlierBelowRootPatchHitD RPL E ctx C call d) +
      law.mass (fun d => EarlierBelowRootPatchHitD RPL E ctx C call d) := by
    intro c
    exact le_trans (mass_mono law _ _ (fun d h =>
      if he : EarlierBelowRootPatchHitD RPL E ctx C call d then Or.inr he else Or.inl ⟨h, he⟩))
      (mass_or_le law _ _)
  have hb2 : cmean (fun c : Coins => law.mass (fun d =>
      ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c)) ≤
        (((n * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K) + kappa Q + beta + (Q : ℚ) * 16842752 / Fintype.card State) + B4 := by
    have hE : law.mass (fun d => EarlierBelowRootPatchHitD RPL E ctx C call d) ≤ B4 := hEarlier
    have hm := cmean_mono hb2Split
    simp only [cmean_add, cmean_const] at hm
    linarith
  have hs : ∀ c : Coins, law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) ≤
      law.mass (fun d => VPFailC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) +
      law.mass (fun d => ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c) +
      law.mass (fun d => WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) := by
    intro c
    have hpt : ∀ d, FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d) →
        VPFailC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d) ∨
        ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c ∨
        WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d) := by
      intro d hf
      by_cases hhid : WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)
      · exact Or.inr (Or.inr hhid)
      · rcases split3D RPL V RelS (extPub toIn D c) _ hf with vp | sh | hid
        · exact Or.inl vp
        · exact Or.inr (Or.inl ⟨sh, hhid⟩)
        · exact (hhid hid).elim
    have h0 := mass_mono law _ _ hpt
    have h12 := mass_or_le law (fun d => VPFailC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))
      (fun d => ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c ∨
        WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))
    have h23 := mass_or_le law (fun d => ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c)
      (fun d => WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))
    linarith
  have hm := cmean_mono hs
  simp only [cmean_add] at hm
  linarith

end FixBRoot

#check @ProviderCallInventoryDK
#check @rootInclusion_fixB
#check @third_wave_fresh_bound_fixB
#print axioms rootInclusion_fixB
#print axioms third_wave_fresh_bound_fixB
end AspisRR.FixB
end
