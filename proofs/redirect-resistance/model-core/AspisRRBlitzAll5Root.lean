import AspisRRBlitzAll5Tree
import AspisRRBlitzAll4Root
import AspisRRBlitzB2cW3Local
import AspisRRBlitzB2cW4Local
import AspisRRBlitzB2cW3Prefix

/-! Fifth integration (A) & (B):
(A) Construct `RootSource` from a clean non-hidden root failure (`CleanRootNH`)
    and provider root-call data (`ProviderRootCall`), and prove `accept`,
    `queryReads`, and `pathCheck` (`VerifierRootCheckResidual`) from the model
    verifier's definition, `AspisRRBlitzAll5Tree`, `Opening.top_depth_eq`, and
    the journal-segment lemmas of `AspisRRBlitzAll4Seg`.
(B) Prove `prefixKey_determines_absorb` (soundness-lane: under `¬ Coll`, the
    prefix key uniquely determines the opening absorb address), state the smallest
    explicit provider-history ownership premise `ProviderHistoryInventoryOwned`,
    construct the raw selector `rawDecoder` via `familyDecoder`, and prove
    `PrefixDecodeResidual` from it. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll5
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3 AspisRR.BlitzB2cW4
open AspisRR.BlitzB2a AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3
open AspisRR.BlitzB2d (TranscriptShape BindingShape transcript_coverage)
open AspisRR.BlitzBoundary (mapProg extPub head_failure_transcript)
open AspisRR.BlitzAll4
open AspisRR.RealCaseR AspisRR.Round116.CachedScanner AspisRR.RealReuseKS
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
  AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse
attribute [local instance] Classical.propDecidable

/-! ### 1. Helper lemmas: patched-read find, leaf-recorded transport, and `prefixKey` absorb uniqueness -/

private theorem external_patched_find
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (o : Origin) {R : Type} (p : HonestCall.Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A) (q : Q) (k : Nat),
      Aux.patchedRead o q k ∈ auxOf ((embed (external P o p st ss)).runFrom H s).journal →
      findPatch s.patches q ≠ none := by
  induction p with
  | done _ => intro _ _ _ _ _ hm; simp [external, embed, PTrace.runFrom, auxOf] at hm
  | ask q' next ih =>
    intro st ss s q k hm
    simp only [external, embed, runFrom_read_eq] at hm
    cases hp : findPatch s.patches q' with
    | none =>
      simp only [hitList, hp, List.nil_append, auxOf] at hm
      exact ih _ _ _ {s with reads := (q', o) :: s.reads} q k hm
    | some v =>
      simp only [hitList, hp, List.singleton_append, auxOf, List.mem_cons] at hm
      rcases hm with h | h
      · have eq : q = q' := by cases h; rfl
        subst q
        rw [hp]; simp
      · exact ih _ _ _ {s with reads := (q', o) :: s.reads} q k h

theorem segment_patched_find_pub
    {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State)
    (J : JLogP Publication Request Ctx)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat)) (q : Bytes) (k : Nat)
    (segment : VerifierSegmentAtP P D toIn H J pos j pub ps)
    (hit : Aux.patchedRead (.verifier j) q k ∈ auxOf J) :
    findPatch ps q ≠ none := by
  obtain ⟨st, ss, reads, pre, post, hJ, _, hpre, hpost⟩ := segment
  have localhit : Aux.patchedRead (.verifier j) q k ∈
      auxOf ((embed (external P (.verifier j) (verifyI D (toIn pub)) st ss)).runFrom H ⟨ps, reads⟩).journal := by
    rw [hJ, auxOf_append, auxOf_append] at hit
    simp only [auxOf, List.mem_append] at hit
    rcases hit with (h | h) | h
    · exact (hpre q k h).elim
    · exact h
    · exact (hpost q k h).elim
  exact external_patched_find P H (.verifier j) (verifyI D (toIn pub)) st ss ⟨ps, reads⟩ q k localhit

private theorem leafRecorded_mono_pred {A D : Type} {n : Nat}
    {P Q : A → Prop} (hPQ : ∀ a, P a → Q a)
    (src dst : List (A × D)) (hsub : ∀ av ∈ src, av ∈ dst)
    (tree : PartialTree D n) (h : PartialTree.LeafRecorded P src tree) :
    PartialTree.LeafRecorded Q dst tree := by
  induction tree with
  | sealed _ => trivial
  | leaf _ => obtain ⟨a, ha, hmem⟩ := h; exact ⟨a, hPQ a ha, hsub _ hmem⟩
  | branch _ l r il ir => exact ⟨il h.1, ir h.2⟩

private theorem challengeInput_inj (s₁ s₂ : State)
    (h : Fixed.challengeInput s₁ = Fixed.challengeInput s₂) : s₁ = s₂ := by
  have take_bytes (s : State) : (bytes s).take 32 = bytes s := by
    rw [← bytes_length s]; exact List.take_length
  have h1 : BinRawByteCollisionTargets.fixed 0 (Fixed.challengeInput s₁) = some s₁ :=
    BinRawByteCollisionTargets.prefix_of_take _ s₁
      (by simp [Fixed.challengeInput, List.take_append, bytes_length, take_bytes])
  have h2 : BinRawByteCollisionTargets.fixed 0 (Fixed.challengeInput s₂) = some s₂ :=
    BinRawByteCollisionTargets.prefix_of_take _ s₂
      (by simp [Fixed.challengeInput, List.take_append, bytes_length, take_bytes])
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

private theorem advanceInput_inj (s₁ s₂ : State)
    (h : Fixed.advanceInput s₁ = Fixed.advanceInput s₂) : s₁ = s₂ := by
  have take_bytes (s : State) : (bytes s).take 32 = bytes s := by
    rw [← bytes_length s]; exact List.take_length
  have h1 : BinRawByteCollisionTargets.fixed 0 (Fixed.advanceInput s₁) = some s₁ :=
    BinRawByteCollisionTargets.prefix_of_take _ s₁
      (by simp [Fixed.advanceInput, List.take_append, bytes_length, take_bytes])
  have h2 : BinRawByteCollisionTargets.fixed 0 (Fixed.advanceInput s₂) = some s₂ :=
    BinRawByteCollisionTargets.prefix_of_take _ s₂
      (by simp [Fixed.advanceInput, List.take_append, bytes_length, take_bytes])
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

private theorem opening_ne_advance (x : AspisRR.Public) (a : Bytes)
    (frame : AspisRR.Round84.Frame x .opening a) (s : State) :
    a ≠ Fixed.advanceInput s := by
  intro e
  cases frame
  have hl := congrArg List.length e
  simp [Fixed.openingAbsorbAddress, RawTranscriptFrameBytes.absorb, Fixed.advanceInput, bytes_length] at hl
  omega

private theorem advance_before_squeeze {O : Type} (H : Bytes → State)
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (absorb : Bytes) (states blocks : Fin 8 → State)
    (receipt : ChainReceipt absorb states blocks v) :
    ∀ (i : Fin 8) (k : Nat) (hk : k < i.val),
      Before v.1 (Fixed.advanceInput (states ⟨k, by omega⟩)) (Fixed.challengeInput (states i)) := by
  have take_bytes (s : State) : (bytes s).take 32 = bytes s := by
    rw [← bytes_length s]; exact List.take_length
  have vr (j : Fin 7) : Read v.1 (Fixed.advanceInput (states j.castSucc)) :=
    List.mem_map.mpr ⟨_, receipt.2.1 j, rfl⟩
  have sr (j : Fin 8) : Read v.1 (Fixed.challengeInput (states j)) :=
    List.mem_map.mpr ⟨_, receipt.2.2 j, rfl⟩
  have step (j : Fin 7) : states j.succ = H (Fixed.advanceInput (states j.castSucc)) :=
    consistent _ (receipt.2.1 j)
  have adv_le : ∀ (a b : Nat) (hab : a < b) (hb : b < 7),
      Before v.1 (Fixed.advanceInput (states ⟨a, by omega⟩)) (Fixed.advanceInput (states ⟨b, by omega⟩)) := by
    intro a b
    induction b with
    | zero => intro hab; omega
    | succ b ih =>
      intro hab hb
      have hstep : Before v.1 (Fixed.advanceInput (states ⟨b, by omega⟩))
          (Fixed.advanceInput (states ⟨b + 1, by omega⟩)) := by
        apply BinRawByteCollisionTargets.duplex_state_before_frame iv H v.1 Q
          consistent budget clean _ _ (vr ⟨b, by omega⟩) (vr ⟨b + 1, hb⟩)
        simp only [Fixed.advanceInput, List.take_append, bytes_length,
          take_bytes, Nat.sub_self, List.take_zero, List.append_nil]
        convert congrArg bytes (step ⟨b, by omega⟩) using 1 <;> rfl
      by_cases heq : a = b
      · subst heq; exact hstep
      · exact before_trans v.1 (ih (by omega) (by omega)) hstep
  intro i k hk
  rcases i with ⟨n, hn⟩
  dsimp only at hk
  cases n with
  | zero => omega
  | succ m =>
    have hlast : Before v.1 (Fixed.advanceInput (states ⟨m, by omega⟩))
        (Fixed.challengeInput (states ⟨m + 1, hn⟩)) := by
      apply BinRawByteCollisionTargets.duplex_state_before_frame iv H v.1 Q
        consistent budget clean _ _ (vr ⟨m, by omega⟩) (sr ⟨m + 1, hn⟩)
      simp only [Fixed.challengeInput, List.take_append, bytes_length,
        take_bytes, Nat.sub_self, List.take_zero, List.append_nil]
      convert congrArg bytes (step ⟨m, by omega⟩) using 1 <;> rfl
    by_cases heq : k = m
    · subst heq; exact hlast
    · exact before_trans v.1 (adv_le k m (by omega) (by omega)) hlast

private theorem advance_cached {O : Type} (H : Bytes → State)
    (iv : State) (Q : Nat) (v : View Bytes State O) (w : RootData)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (receipt : ChainReceipt w.req.absorb w.states w.blocks v)
    (i : Fin 8) (hi : (canonicalCut v w).read.1 = Fixed.challengeInput (w.states i))
    (k : Nat) (hk : k < i.val) :
    (Fixed.advanceInput (w.states ⟨k, by omega⟩), w.states ⟨k + 1, by omega⟩) ∈
      v.1.take (canonicalCut v w).cut := by
  obtain ⟨av, atRead, _⟩ := firstWhere_hit (IsSqueeze w.states) v.1
    ⟨(Fixed.challengeInput (w.states 0), w.blocks 0), receipt.2.2 0, 0, rfl⟩
  have hreadEq : (canonicalCut v w).read = av := by
    change (v.1[firstWhere (IsSqueeze w.states) v.1]?).getD w.read = av
    rw [atRead]; rfl
  have atSqueeze : v.1[firstWhere (IsSqueeze w.states) v.1]? =
      some (Fixed.challengeInput (w.states i), av.2) := by
    rw [← hi, hreadEq]
    simpa only [Prod.mk.eta] using atRead
  have order := advance_before_squeeze H iv Q v consistent budget clean
    w.req.absorb w.states w.blocks receipt i k hk
  have bound := Round95.firstIdx_le_at v.1 _ av.2 _ atSqueeze
  have lt : firstIdx (Fixed.advanceInput (w.states ⟨k, by omega⟩)) v.1 < (canonicalCut v w).cut :=
    lt_of_lt_of_le order.2 bound
  obtain ⟨value, atAdv⟩ := Round95.firstIdx_read v.1 (Fixed.advanceInput (w.states ⟨k, by omega⟩)) order.1
  have hmem : (Fixed.advanceInput (w.states ⟨k, by omega⟩), value) ∈ v.1.take (canonicalCut v w).cut := by
    refine List.mem_of_getElem? (i := firstIdx (Fixed.advanceInput (w.states ⟨k, by omega⟩)) v.1) ?_
    rw [List.getElem?_take, if_pos lt, atAdv]
  have hval : value = w.states ⟨k + 1, by omega⟩ := by
    have h1 := consistent _ ((List.take_prefix _ _).subset hmem)
    have h2 := consistent _ (receipt.2.1 ⟨k, by omega⟩)
    exact h1.trans h2.symm
  rwa [hval] at hmem

/-- Soundness-lane theorem (part of B): under `¬ Coll`, the prefix key
`(v.1.take cut, read.1)` uniquely determines `w.req.absorb`. -/
theorem prefixKey_determines_absorb {O : Type}
    (H₁ H₂ : Bytes → State) (iv : State) (Q : Nat)
    (v₁ v₂ : View Bytes State O) (w₁ w₂ : RootData)
    (x₁ x₂ : AspisRR.Public)
    (frame₁ : AspisRR.Round84.Frame x₁ .opening w₁.req.absorb)
    (frame₂ : AspisRR.Round84.Frame x₂ .opening w₂.req.absorb)
    (receipt₁ : ChainReceipt w₁.req.absorb w₁.states w₁.blocks v₁)
    (receipt₂ : ChainReceipt w₂.req.absorb w₂.states w₂.blocks v₂)
    (consistent₁ : ∀ av ∈ v₁.1, av.2 = H₁ av.1)
    (consistent₂ : ∀ av ∈ v₂.1, av.2 = H₂ av.1)
    (budget₁ : firstReads emptyTable v₁.1 ≤ Q)
    (budget₂ : firstReads emptyTable v₂.1 ≤ Q)
    (clean₁ : ¬ BinCombinedMerkleCollision.Coll iv Q v₁)
    (clean₂ : ¬ BinCombinedMerkleCollision.Coll iv Q v₂)
    (hkey : prefixKey v₁ w₁ = prefixKey v₂ w₂) :
    w₁.req.absorb = w₂.req.absorb := by
  have hL : v₁.1.take (canonicalCut v₁ w₁).cut = v₂.1.take (canonicalCut v₂ w₂).cut :=
    congrArg Prod.fst hkey
  have hR : (canonicalCut v₁ w₁).read.1 = (canonicalCut v₂ w₂).read.1 :=
    congrArg Prod.snd hkey
  obtain ⟨av₁, atRead₁, i₁, hi₁⟩ := firstWhere_hit (IsSqueeze w₁.states) v₁.1
    ⟨(Fixed.challengeInput (w₁.states 0), w₁.blocks 0), receipt₁.2.2 0, 0, rfl⟩
  obtain ⟨av₂, atRead₂, i₂, hi₂⟩ := firstWhere_hit (IsSqueeze w₂.states) v₂.1
    ⟨(Fixed.challengeInput (w₂.states 0), w₂.blocks 0), receipt₂.2.2 0, 0, rfl⟩
  have hr₁ : (canonicalCut v₁ w₁).read.1 = Fixed.challengeInput (w₁.states i₁) := by
    change ((v₁.1[firstWhere (IsSqueeze w₁.states) v₁.1]?).getD w₁.read).1 = _
    rw [atRead₁]; exact hi₁
  have hr₂ : (canonicalCut v₂ w₂).read.1 = Fixed.challengeInput (w₂.states i₂) := by
    change ((v₂.1[firstWhere (IsSqueeze w₂.states) v₂.1]?).getD w₂.read).1 = _
    rw [atRead₂]; exact hi₂
  have hstEq : w₁.states i₁ = w₂.states i₂ :=
    challengeInput_inj _ _ (hr₁.symm.trans (hR.trans hr₂))
  have habs₁ : (w₁.req.absorb, w₁.states 0) ∈ v₁.1.take (canonicalCut v₁ w₁).cut := by
    obtain ⟨val, hval⟩ := canonical_absorb_cached H₁ iv Q v₁ w₁ consistent₁ budget₁ clean₁ receipt₁
    have hv : val = w₁.states 0 :=
      (consistent₁ _ ((List.take_prefix _ _).subset hval)).trans (consistent₁ _ receipt₁.1).symm
    rwa [hv] at hval
  have habs₂ : (w₂.req.absorb, w₂.states 0) ∈ v₁.1.take (canonicalCut v₁ w₁).cut := by
    rw [hL]
    obtain ⟨val, hval⟩ := canonical_absorb_cached H₂ iv Q v₂ w₂ consistent₂ budget₂ clean₂ receipt₂
    have hv : val = w₂.states 0 :=
      (consistent₂ _ ((List.take_prefix _ _).subset hval)).trans (consistent₂ _ receipt₂.1).symm
    rwa [hv] at hval
  have hbind : ∀ a b s, (a, s) ∈ v₁.1.take (canonicalCut v₁ w₁).cut →
      (b, s) ∈ v₁.1.take (canonicalCut v₁ w₁).cut → a = b := by
    intro a b s ha hb
    have ha' := (List.take_prefix _ _).subset ha
    have hb' := (List.take_prefix _ _).subset hb
    have hsa : s = H₁ a := consistent₁ _ ha'
    have hsb : s = H₁ b := consistent₁ _ hb'
    exact (AspisRR.Round50.recorded_equal_or_collision iv Q H₁ v₁ consistent₁ budget₁ a b
      (hsa ▸ ha') (hsb ▸ hb') (hsa.symm.trans hsb)).resolve_right clean₁
  have back : ∀ (n₁ n₂ : Nat) (h₁ : n₁ ≤ i₁.val) (h₂ : n₂ ≤ i₂.val),
      w₁.states ⟨n₁, by omega⟩ = w₂.states ⟨n₂, by omega⟩ →
      w₁.req.absorb = w₂.req.absorb := by
    intro n₁
    induction n₁ with
    | zero =>
      intro n₂ _ h₂ heq
      cases n₂ with
      | zero => exact hbind _ _ _ habs₁ (heq ▸ habs₂)
      | succ k₂ =>
        have hadv₂ : (Fixed.advanceInput (w₂.states ⟨k₂, by omega⟩), w₂.states ⟨k₂ + 1, by omega⟩) ∈
            v₁.1.take (canonicalCut v₁ w₁).cut := by
          rw [hL]
          exact advance_cached H₂ iv Q v₂ w₂ consistent₂ budget₂ clean₂ receipt₂ i₂ hr₂ k₂ (by omega)
        have hbad := hbind _ _ _ habs₁ (heq ▸ hadv₂)
        exact (opening_ne_advance x₁ _ frame₁ _ hbad).elim
    | succ k₁ ih =>
      intro n₂ h₁ h₂ heq
      have hadv₁ := advance_cached H₁ iv Q v₁ w₁ consistent₁ budget₁ clean₁ receipt₁ i₁ hr₁ k₁ (by omega)
      cases n₂ with
      | zero =>
        have hbad := hbind _ _ _ (heq.symm ▸ hadv₁) habs₂
        exact (opening_ne_advance x₂ _ frame₂ _ hbad.symm).elim
      | succ k₂ =>
        have hadv₂ : (Fixed.advanceInput (w₂.states ⟨k₂, by omega⟩), w₂.states ⟨k₂ + 1, by omega⟩) ∈
            v₁.1.take (canonicalCut v₁ w₁).cut := by
          rw [hL]
          exact advance_cached H₂ iv Q v₂ w₂ consistent₂ budget₂ clean₂ receipt₂ i₂ hr₂ k₂ (by omega)
        have hEqAdv := hbind _ _ _ hadv₁ (heq ▸ hadv₂)
        exact ih k₂ (by omega) (by omega) (advanceInput_inj _ _ hEqAdv)
  exact back i₁.val i₂.val (le_refl _) (le_refl _) hstEq

/-! ### 2. Provider root-call data and constructed `RootSource` -/

/-- The provider-owned fields of a single root-class patch `(owner, addr)`.
Verifier-owned fields (`prover`, `programmed`, `kind`) are NOT in this structure;
they are constructed from the failing submission and its verifier segment. -/
structure ProviderRootCall where
  root : State
  left : PartialTree State 17
  right : PartialTree State 17
  auxiliary : List (Bytes × State)
  ownPaths : List (Opening Bytes State 17)
  opened : Finset Nat
  oracle : Bytes → State

section RootLane
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)
variable (pad : Input) (kSub : Nat) (iv : State) (Q : Nat)
variable (tgt : Draw Secrets Bytes State Seed → List State)

abbrev progOf (d : Draw Secrets Bytes State Seed) :=
  AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) kSub [] []

/-- Provider-only invariant for every shown root-class patch `(owner, addr)` in
the simulated journal. Uses the call-time effective oracle `(call d H owner addr).oracle`
(transferred to raw `H` via `own_paths_raw_transfer`), plus `LeafRecorded SaltedLeaf`
for depth-18 recognition. No verifier, submission, or coin draw appears here. -/
def ProviderRootData
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
    ShownBy RPL (simJournal RPL E ctx C {d with oracle := H}) owner addr →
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

/-- Clean non-hidden root failure: the exact scope of the root branch after
`residual_split_all5` and `third_wave_fresh_bound_all5`. -/
def CleanRootNH (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins) : Prop :=
  d ∈ law.weights.map Prod.fst ∧
  ShownRootNH RPL V D toIn (simJournal RPL E ctx C {d with oracle := H}) c ∧
  ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (progOf RPL E ctx D toIn C pad kSub d)) ∧
  ¬ TargetHit (tgt d) (eval H (progOf RPL E ctx D toIn C pad kSub d))

/-- Witness data extracted from a clean non-hidden root failure:
`(pos, j, pub, ps, kind, hitAddr, owner)` where `pub, ps, kind` come from the
verifier's run and `(hitAddr, owner)` identifies the owning provider call. -/
def RootWitnessTuple (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (kind : Nat) (hitAddr : Bytes) (owner : Nat) : Prop :=
  let J := simJournal RPL E ctx C {d with oracle := H}
  FailAtC RPL V RelS (extPub toIn D c) J pos j pub ∧
  Aux.patchedRead (.verifier j) hitAddr owner ∈ auxOf J ∧
  ShownBy RPL J owner hitAddr ∧
  RootShape hitAddr ∧
  VerifierSegmentAtP RPL.base D toIn H J pos j pub ps ∧
  ∃ p q, AspisOneTx.parseReachedS (toIn pub).stored (AspisR33.Run.reached40 D (.done (toIn pub)) (effective ps H)) = some p ∧
    queries (AspisOneTx.take33 (AspisR33.Run.reached40 D (.done (toIn pub)) (effective ps H))) = some q ∧
    kind < 3 ∧
    hitAddr ∈ (eval (effective ps H) (merged separatedNode p q kind)).1.map Prod.fst ∧
    (eval (effective ps H) (merged separatedNode p q kind)).2 = true ∧
    ∀ av ∈ (eval (effective ps H) (merged separatedNode p q kind)).1,
      av.1 ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst

theorem clean_root_witness_exists
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H c) :
    ∃ pos j pub ps kind hitAddr owner,
      RootWitnessTuple RPL E V ctx D toIn C d H c pos j pub ps kind hitAddr owner := by
  obtain ⟨hd, ⟨fail, noHid⟩, _, noHit⟩ := hclean
  let J := simJournal RPL E ctx C {d with oracle := H}
  obtain ⟨pos, j, pub, hf, hitAddr, owner, hmarker, hshown, hroot⟩ := fail
  obtain ⟨ps, segment⟩ := simJournal_segment_pub D toIn RPL E ctx hver C {d with oracle := H} pos j pub hf.1
  have rawEmb := rawJournalEmbedding_ks_pub RPL E ctx D toIn hver C d H pad kSub pos j pub hf.1 (budget d hd H)
  obtain ⟨accepted, hitRead, _⟩ := segment_model_receipt_pub RPL.base D toIn H J pos j pub ps hitAddr owner _
    segment hf.1 hmarker rawEmb
  have notRow : hitAddr ∉ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst := by
    intro hmem
    obtain ⟨av, hav, heq⟩ := List.mem_map.mp hmem
    have htr : clsAll5 .transcript hitAddr := heq ▸ rowsLog_transcript D (effective ps H) (toIn pub) av hav
    have htrFail : ShownKindFailureC RPL V RelS (extPub toIn D c) clsAll5 .transcript J :=
      ⟨pos, j, pub, hf, hitAddr, owner, hmarker, hshown, htr⟩
    rcases third_wave_transcript_split_all5 RPL E V ctx D toIn C hver hstmt parser frames
      d H pad kSub (budget d hd H) (tgt d) (cover d hd H) c htrFail with hit | hid
    · exact noHit hit
    · exact noHid hid
  obtain ⟨p, q, hp, hq, kind, hkind3, hhitM, hokM, hsubM⟩ :=
    accepted_decision_root_tree D (effective ps H) (toIn pub) hitAddr accepted hitRead notRow
  exact ⟨pos, j, pub, ps, kind, hitAddr, owner, hf, hmarker, hshown, hroot, segment,
    p, q, hp, hq, hkind3, hhitM, hokM, hsubM⟩

private def defaultRootSource (pad : Input) : RootSource :=
  { prover := .done pad
    programmed := fun _ => 0
    kind := 0
    root := 0
    left := .sealed 0
    right := .sealed 0
    auxiliary := []
    ownPaths := []
    opened := ∅ }

/-- The CONSTRUCTED `RootSource` for a clean non-hidden root failure:
- Verifier-owned fields (`prover`, `programmed`, `kind`) are extracted directly
  from the failing submission `pub`, its verifier segment's `ps`, and the merged
  tree `kind < 3` containing the patched root address `hitAddr`.
- Provider-owned fields (`root`, `left`, `right`, `auxiliary`, `ownPaths`, `opened`)
  come from `call d H owner hitAddr`. -/
def constructedSource
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (d : Draw Secrets Bytes State Seed) (c : Coins) (H : Bytes → State) : RootSource :=
  if h : ∃ pos j pub ps kind hitAddr owner,
      RootWitnessTuple RPL E V ctx D toIn C d H c pos j pub ps kind hitAddr owner then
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
  else defaultRootSource pad

/-! ### 3. Discharging `accept`, `queryReads`, and `pathCheck` for `constructedSource` -/

private theorem clean_root_patch_shown_root
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (classified : ProviderClassified clsAll5 RPL)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H c)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (hf : FailAtC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C {d with oracle := H}) pos j pub)
    (segment : VerifierSegmentAtP RPL.base D toIn H (simJournal RPL E ctx C {d with oracle := H}) pos j pub ps)
    (a : Bytes) (ans : State) (own : Nat)
    (hread : a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst)
    (hfind : findPatch ps a = some (ans, own)) :
    ShownBy RPL (simJournal RPL E ctx C {d with oracle := H}) own a ∧
    ¬ TranscriptShape a ∧ RootShape a := by
  obtain ⟨hd, ⟨_, noHid⟩, _, noHit⟩ := hclean
  let J := simJournal RPL E ctx C {d with oracle := H}
  have marker := segment_patch_marker_pub RPL.base D toIn H J pos j pub ps segment a ans own hread hfind
  have hshown : ShownBy RPL J own a := by
    by_contra hns
    exact noHid ⟨pos, j, pub, hf, a, own, marker, hns⟩
  have hnotTr : ¬ TranscriptShape a := by
    intro htr
    have htrFail : ShownKindFailureC RPL V RelS (extPub toIn D c) clsAll5 .transcript J :=
      ⟨pos, j, pub, hf, a, own, marker, hshown, htr⟩
    rcases third_wave_transcript_split_all5 RPL E V ctx D toIn C hver hstmt parser frames
      d H pad kSub (budget d hd H) (tgt d) (cover d hd H) c htrFail with hit | hid
    · exact noHit hit
    · exact noHid hid
  obtain ⟨k, hk⟩ := patched_classified RPL E ctx clsAll5 classified C {d with oracle := H}
    (.verifier j) a own marker
  cases k with
  | transcript => exact (hnotTr hk).elim
  | head =>
    have hhdFail : ShownKindFailureC RPL V RelS (extPub toIn D c) clsAll5 .head J :=
      ⟨pos, j, pub, hf, a, own, marker, hshown, hk⟩
    rcases head_split_all5 RPL E V ctx D toIn C hver hstmt parser frames classified
      d H pad kSub (budget d hd H) (tgt d) (cover d hd H) c hhdFail with hit | hid
    · exact (noHit hit).elim
    · exact (noHid hid).elim
  | root => exact ⟨hshown, hnotTr, hk⟩

private theorem below_depth18_unpatched
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (classified : ProviderClassified clsAll5 RPL)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootData RPL E ctx D toIn law C pad kSub tgt call)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H c)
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
  have noHit := hclean.2.2.2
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
        have hrt := (clean_root_patch_shown_root RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser frames classified budget cover d H c hclean pos j pub ps hf segment
          x pair.1 pair.2 (hreads x List.mem_cons_self) hfind).2.2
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
        obtain ⟨hshown, _, hroot⟩ := clean_root_patch_shown_root RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser frames classified budget cover d H c hclean pos j pub ps hf segment
          top pair.1 pair.2 htopRead hfind
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLog, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hroot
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
        obtain ⟨hshown, _, hroot⟩ := clean_root_patch_shown_root RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser frames classified budget cover d H c hclean pos j pub ps hf segment
          top pair.1 pair.2 htopRead hfind
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLog, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hroot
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

/-- Target (A): for `constructedSource`, ALL THREE verifier-owned residuals
(`accept`, `queryReads`, `pathCheck`) AND the transferred provider checks hold
on every clean non-hidden root failure. -/
theorem constructed_source_checks
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (classified : ProviderClassified clsAll5 RPL)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootData RPL E ctx D toIn law C pad kSub tgt call)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H c) :
    let src := constructedSource RPL E V ctx D toIn C pad call d c H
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
  have hex := clean_root_witness_exists RPL E V ctx D toIn law C pad kSub iv Q tgt
    hver hstmt parser frames budget cover d H c hclean
  dsimp only [constructedSource]
  rw [dif_pos hex]
  set pos := hex.choose
  set j := hex.choose_spec.choose
  set pub := hex.choose_spec.choose_spec.choose
  set ps := hex.choose_spec.choose_spec.choose_spec.choose
  set kind := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  set hitAddr := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  set owner := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hwt : RootWitnessTuple RPL E V ctx D toIn C d H c pos j pub ps kind hitAddr owner :=
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hf, hmarker, hshown, hroot, segment, p, q, hp, hq, hkind3, hhitM, hokM, hsubM⟩ := hwt
  have hd := hclean.1
  let J := simJournal RPL E ctx C {d with oracle := H}
  let K := effective ps H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  have rawEmb := rawJournalEmbedding_ks_pub RPL E ctx D toIn hver C d H pad kSub pos j pub hf.1 (budget d hd H)
  obtain ⟨accepted, hitRead, embed⟩ := segment_model_receipt_pub RPL.base D toIn H J pos j pub ps hitAddr owner _
    segment hf.1 hmarker rawEmb
  obtain ⟨htopEq, honlyOwn, hauxCons, hownLog, hprovF, _, _, hownPos, hcap⟩ :=
    hProv d hd H owner hitAddr hshown hroot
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
    have htrAv : TranscriptShape av.1 := queryRead_transcript av.1 hqr
    have hnone : findPatch ps av.1 = none := by
      cases hfind : findPatch ps av.1 with
      | none => rfl
      | some pair =>
        have hnt := (clean_root_patch_shown_root RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser frames classified budget cover d H c hclean pos j pub ps hf segment
          av.1 pair.1 pair.2 (List.mem_map.mpr ⟨av, hav, rfl⟩) hfind).2.1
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
        have hnone := (below_depth18_unpatched RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser frames classified budget cover count call hProv d H c hclean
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
      exact (below_depth18_unpatched RPL E V ctx D toIn law C pad kSub iv Q tgt
        hver hstmt parser frames classified budget cover count call hProv d H c hclean
        pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
    | right sb ch =>
      intro a ha
      exact (below_depth18_unpatched RPL E V ctx D toIn law C pad kSub iv Q tgt
        hver hstmt parser frames classified budget cover count call hProv d H c hclean
        pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
  exact ⟨hAccept, hQueryReads, hPathCheck, htr.1, htr.2.1, htr.2.2, hprovF, hownPos, hcap⟩

/-! ### 4. Target (B): Provider-history ownership premise and constructed `rawDecoder` -/

/-- Smallest explicit provider-history ownership premise for prefix decoding:
for any two clean non-hidden root failures `(H₁, c₁)` and `(H₂, c₂)` of the same
draw `d` that present the exact same raw-log prefix and cut address (`prefixKey`),
the owning root call's pullback inventory is the same. -/
def ProviderHistoryInventoryOwned
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H₁ H₂ : Bytes → State) (c₁ c₂ : Coins),
    CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H₁ c₁ →
    CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H₂ c₂ →
    prefixKey (eval H₁ (progOf RPL E ctx D toIn C pad kSub d))
        ((constructedSource RPL E V ctx D toIn C pad call d c₁ H₁).witness D) =
      prefixKey (eval H₂ (progOf RPL E ctx D toIn C pad kSub d))
        ((constructedSource RPL E V ctx D toIn C pad call d c₂ H₂).witness D) →
    (constructedSource RPL E V ctx D toIn C pad call d c₁ H₁).inventory =
      (constructedSource RPL E V ctx D toIn C pad call d c₂ H₂).inventory

/-- Constructed prefix decoder (no longer a free parameter of the final theorem). -/
def rawDecoder
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (d : Draw Secrets Bytes State Seed) : List (Bytes × State) → Bytes → Option Req :=
  familyDecoder
    (fun hc : (Bytes → State) × Coins => CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d hc.1 hc.2)
    (fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
      ((constructedSource RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D))
    (fun hc => ((constructedSource RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D).req)

/-- Target (B): `PrefixDecodeResidual` proved for `rawDecoder` from
`ProviderHistoryInventoryOwned` and `prefixKey_determines_absorb`. -/
theorem constructed_decode
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (classified : ProviderClassified clsAll5 RPL)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootData RPL E ctx D toIn law C pad kSub tgt call)
    (hHist : ProviderHistoryInventoryOwned RPL E V ctx D toIn law C pad kSub iv Q tgt call)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean : CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H c) :
    PrefixDecodeResidual (rawDecoder RPL E V ctx D toIn law C pad kSub iv Q tgt call d)
      (eval H (progOf RPL E ctx D toIn C pad kSub d))
      ((constructedSource RPL E V ctx D toIn C pad call d c H).witness D) := by
  have hfunc : PrefixFunctional
      (fun hc : (Bytes → State) × Coins => CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d hc.1 hc.2)
      (fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
        ((constructedSource RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D))
      (fun hc => ((constructedSource RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D).req) := by
    rintro ⟨H₁, c₁⟩ ⟨H₂, c₂⟩ hc₁ hc₂ hkey
    have h1 := constructed_source_checks RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser frames classified budget cover count call hProv d H₁ c₁ hc₁
    have h2 := constructed_source_checks RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser frames classified budget cover count call hProv d H₂ c₂ hc₂
    obtain ⟨x₁, frame₁, receipt₁⟩ := model_data_chain D _ _ (eval H₁ (progOf RPL E ctx D toIn C pad kSub d)) _ h1.1 h1.2.1
    obtain ⟨x₂, frame₂, receipt₂⟩ := model_data_chain D _ _ (eval H₂ (progOf RPL E ctx D toIn C pad kSub d)) _ h2.1 h2.2.1
    have habs := prefixKey_determines_absorb H₁ H₂ iv Q
      (eval H₁ (progOf RPL E ctx D toIn C pad kSub d))
      (eval H₂ (progOf RPL E ctx D toIn C pad kSub d))
      ((constructedSource RPL E V ctx D toIn C pad call d c₁ H₁).witness D)
      ((constructedSource RPL E V ctx D toIn C pad call d c₂ H₂).witness D)
      x₁ x₂ frame₁ frame₂ receipt₁ receipt₂
      (FS.eval_consistent H₁ _) (FS.eval_consistent H₂ _)
      (count d hc₁.1 H₁) (count d hc₂.1 H₂) hc₁.2.2.1 hc₂.2.2.1 hkey
    have hinv := hHist d hc₁.1 H₁ H₂ c₁ c₂ hc₁ hc₂ hkey
    cases r1 : ((constructedSource RPL E V ctx D toIn C pad call d c₁ H₁).witness D).req with
    | mk a1 i1 =>
      cases r2 : ((constructedSource RPL E V ctx D toIn C pad call d c₂ H₂).witness D).req with
      | mk a2 i2 =>
        have ha : a1 = a2 := by
          change ((constructedSource RPL E V ctx D toIn C pad call d c₁ H₁).witness D).req.absorb =
            ((constructedSource RPL E V ctx D toIn C pad call d c₂ H₂).witness D).req.absorb at habs
          rw [r1, r2] at habs; exact habs
        have hi : i1 = i2 := by
          have hi1 : i1 = (constructedSource RPL E V ctx D toIn C pad call d c₁ H₁).inventory := by
            have := congrArg Req.inv r1; simpa [RootSource.witness, modelRootData] using this.symm
          have hi2 : i2 = (constructedSource RPL E V ctx D toIn C pad call d c₂ H₂).inventory := by
            have := congrArg Req.inv r2; simpa [RootSource.witness, modelRootData] using this.symm
          exact hi1.trans (hinv.trans hi2.symm)
        dsimp only
        rw [r1, r2, ha, hi]
  let elig : (Bytes → State) × Coins → Prop :=
    fun hc => CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d hc.1 hc.2
  let key : (Bytes → State) × Coins → List (Bytes × State) × Bytes :=
    fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
      ((constructedSource RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D)
  let req : (Bytes → State) × Coins → Req :=
    fun hc => ((constructedSource RPL E V ctx D toIn C pad call d hc.2 hc.1).witness D).req
  change familyDecoder elig key req (key ⟨H, c⟩).1 (key ⟨H, c⟩).2 = some (req ⟨H, c⟩)
  have witness : ∃ s, elig s ∧ key s = ((key ⟨H, c⟩).1, (key ⟨H, c⟩).2) := ⟨⟨H, c⟩, hclean, rfl⟩
  simp only [familyDecoder, dif_pos witness]
  exact congrArg some (hfunc witness.choose ⟨H, c⟩ witness.choose_spec.1 hclean witness.choose_spec.2)

/-! ### 5. Composed `RootInclusionNH` with constructed `source` and `rawDecoder` -/

theorem rootInclusionNH_constructed
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (classified : ProviderClassified clsAll5 RPL)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootData RPL E ctx D toIn law C pad kSub tgt call)
    (hHist : ProviderHistoryInventoryOwned RPL E V ctx D toIn law C pad kSub iv Q tgt call) :
    RootInclusionNH RPL E V ctx D toIn C law (progOf RPL E ctx D toIn C pad kSub)
      (fun d => checkedSelector (rawDecoder RPL E V ctx D toIn law C pad kSub iv Q tgt call d))
      iv Q tgt := by
  intro d hd H c hrootNH
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit (tgt d) (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inr hit)
  have hclean : CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H c :=
    ⟨hd, hrootNH, coll, hit⟩
  obtain ⟨hAccept, hQuery, hPath, hOnlyOwn, hAuxCons, hOwnLog, hProvF, hOwnPos, hCap⟩ :=
    constructed_source_checks RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser frames classified budget cover count call hProv d H c hclean
  have hDec := constructed_decode RPL E V ctx D toIn law C pad kSub iv Q tgt
    hver hstmt parser frames classified budget cover count call hProv hHist d H c hclean
  let src := constructedSource RPL E V ctx D toIn C pad call d c H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  let raw := rawDecoder RPL E V ctx D toIn law C pad kSub iv Q tgt call d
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

end RootLane
end AspisRR.BlitzAll5
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.prefixKey_determines_absorb
#print axioms AspisRR.BlitzAll5.prefixKey_determines_absorb
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.constructed_source_checks
#print axioms AspisRR.BlitzAll5.constructed_source_checks
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.constructed_decode
#print axioms AspisRR.BlitzAll5.constructed_decode
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.rootInclusionNH_constructed
#print axioms AspisRR.BlitzAll5.rootInclusionNH_constructed
end
