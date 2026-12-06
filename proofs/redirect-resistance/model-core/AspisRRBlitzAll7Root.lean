import AspisRRBlitzAll5Root
import AspisRRRealSwap

/-! Root-case repairs (1) and (2) for `AspisRRBlitzAll5`:
(1) `ProviderRootDataClean` guards conjunct 4 by `NoEarlierBelowRootPatch (patchesBeforeCall J owner) rc`,
    where `patchesBeforeCall J owner` equals the interpreter's own `OracleState.patches` at the
    start of `simPhaseCall owner` (`patchesBeforeCall_eq_state`). The complementary event
    `EarlierBelowRootPatchHit` is kept explicit with a provider-owned bound `EarlierBelowRootPatchBound`.
(2) `ProviderHistoryInventoryOwned` is eliminated: the raw decoder is keyed by `(owner : Fin n, k : Fin 3)`
    using `CallsBelow n C` (`shownBy_lt_of_callsBelow`) and the pure provider-only premise
    `ProviderCallInventory` (no `CleanRootNH`, no `constructedSource`, no `prefixKey`, no verifier or coins). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll7
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3 AspisRR.BlitzB2cW4
open AspisRR.BlitzB2a AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3
open AspisRR.BlitzB2d (TranscriptShape BindingShape transcript_coverage)
open AspisRR.BlitzBoundary (mapProg extPub head_failure_transcript)
open AspisRR.BlitzAll4 AspisRR.BlitzAll5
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

/-! ### 1. Interpreter oracle state at the owning call (`patchesBeforeCall`) and `CallsBelow` -/

private theorem auxOf_map_inr {Public Request Publication Q A Ctx : Type} (l : List (Aux Q A)) :
    auxOf (l.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [auxOf, ih]

/-- Replay installed patches from an aux log into an accumulator, matching `OracleState.patches`. -/
def patchesOfAuxAcc : List (Aux Bytes State) → List (Bytes × State × Nat) → List (Bytes × State × Nat)
  | [], ps => ps
  | .patch owner q a .installed :: rest, ps => patchesOfAuxAcc rest ((q, a, owner) :: ps)
  | _ :: rest, ps => patchesOfAuxAcc rest ps

theorem patchesOfAuxAcc_append (l₁ l₂ : List (Aux Bytes State)) (ps : List (Bytes × State × Nat)) :
    patchesOfAuxAcc (l₁ ++ l₂) ps = patchesOfAuxAcc l₂ (patchesOfAuxAcc l₁ ps) := by
  induction l₁ generalizing ps with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | patchedRead o q k => exact ih ps
    | patch owner q a outcome =>
      cases outcome <;> exact ih _

theorem patchesOfAuxAcc_install (owner : Nat) (p : Patch Bytes State) (s : OracleState Bytes State) :
    patchesOfAuxAcc (install owner p s).2 s.patches = (install owner p s).1.patches := by
  induction p generalizing s with
  | nil => rfl
  | cons qa rest ih =>
    rcases qa with ⟨q, a⟩
    unfold install
    cases h : classify s q <;> simpa [patchesOfAuxAcc] using ih _

theorem patchesOfAuxAcc_runFrom {Publication Request Ctx R : Type} (H : Bytes → State)
    (T : PTrace Pub Request Publication Bytes State Ctx R) (s : OracleState Bytes State) :
    patchesOfAuxAcc (auxOf (T.runFrom H s).journal) s.patches = (T.runFrom H s).final.patches := by
  induction T generalizing s with
  | done r => rfl
  | read o q next ih =>
    cases h : findPatch s.patches q with
    | none =>
      simpa only [PTrace.runFrom, h, List.nil_append, auxOf] using
        ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
    | some p =>
      simpa only [PTrace.runFrom, h, List.cons_append, List.nil_append, auxOf, patchesOfAuxAcc] using
        ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
  | mark e next ih =>
    simpa only [PTrace.runFrom, auxOf] using ih s
  | program owner p next ih =>
    simp only [PTrace.runFrom, auxOf_append, auxOf_map_inr, patchesOfAuxAcc_append,
      patchesOfAuxAcc_install]
    exact ih (install owner p s).1

/-- Journal prefix strictly before `.samplerStarts owner`. -/
def journalBeforeCall {Publication Request Ctx : Type}
    (owner : Nat) : JLogP Publication Request Ctx → JLogP Publication Request Ctx
  | [] => []
  | .inl (.event (.samplerStarts k)) :: rest =>
      if k = owner then [] else .inl (.event (.samplerStarts k)) :: journalBeforeCall owner rest
  | x :: rest => x :: journalBeforeCall owner rest

theorem journalBeforeCall_append {Publication Request Ctx : Type}
    (owner : Nat) (pre post : JLogP Publication Request Ctx)
    (hpre : .inl (.event (.samplerStarts owner)) ∉ pre) :
    journalBeforeCall owner (pre ++ .inl (.event (.samplerStarts owner)) :: post) = pre := by
  induction pre with
  | nil => simp [journalBeforeCall]
  | cons x rest ih =>
    have hne : x ≠ .inl (.event (.samplerStarts owner)) := fun h => hpre (h ▸ List.mem_cons_self)
    have hrest : .inl (.event (.samplerStarts owner)) ∉ rest := fun h => hpre (List.mem_cons_of_mem _ h)
    cases x with
    | inr a => simp [journalBeforeCall, ih hrest]
    | inl e =>
      cases e with
      | read o q a => simp [journalBeforeCall, ih hrest]
      | event ev =>
        cases ev with
        | samplerStarts k =>
          have hk : k ≠ owner := fun h => hne (by rw [h])
          simp [journalBeforeCall, hk, ih hrest]
        | _ => simp [journalBeforeCall, ih hrest]

/-- The interpreter's `OracleState.patches` at the start of `simPhaseCall owner`,
reconstructed directly from the simulated journal. -/
def patchesBeforeCall {Publication Request Ctx : Type}
    (J : JLogP Publication Request Ctx) (owner : Nat) : List (Bytes × State × Nat) :=
  patchesOfAuxAcc (auxOf (journalBeforeCall owner J)) []

/-- Exact equality between `patchesBeforeCall J owner` and the interpreter's `s.patches`
at the point where `simPhaseCall owner` begins. -/
theorem patchesBeforeCall_eq_state {Publication Request Ctx R : Type}
    (H : Bytes → State) (Tpre : PTrace Pub Request Publication Bytes State Ctx R)
    (post : JLogP Publication Request Ctx) (owner : Nat)
    (hpre : .inl (.event (.samplerStarts owner)) ∉ (Tpre.runFrom H OracleState.empty).journal) :
    patchesBeforeCall ((Tpre.runFrom H OracleState.empty).journal ++
      .inl (.event (.samplerStarts owner)) :: post) owner =
      (Tpre.runFrom H OracleState.empty).final.patches := by
  unfold patchesBeforeCall
  rw [journalBeforeCall_append owner _ post hpre]
  exact patchesOfAuxAcc_runFrom H Tpre OracleState.empty

private theorem entries_embed_external_no_reply
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (prog : HonestCall.Program Bytes State R) (st : Store) (ss : SimStore)
    (H : Bytes → State) (s : OracleState Bytes State) (k : Nat) (r : HonestCall.Reply Publication) (del : Bool) :
    Entry.event (.replyReturned k r del) ∉
      entries ((embed (external P o prog st ss)).runFrom H s).journal := by
  induction prog generalizing st ss s with
  | done v => simp [external, embed, PTrace.runFrom]
  | ask q next ih =>
    cases h : findPatch s.patches q with
    | none =>
      simpa only [external, embed, PTrace.runFrom, h, List.nil_append, entries_inl,
        List.mem_cons, reduceCtorEq, false_or] using ih _ _ _ _
    | some p =>
      simpa only [external, embed, PTrace.runFrom, h, List.cons_append, List.nil_append,
        entries_inl, entries_inr, List.mem_cons, reduceCtorEq, false_or] using ih _ _ _ _

private theorem entries_plift_no_reply
    {Publication Request Ctx R : Type}
    (o : Origin) (prog : HonestCall.Program Bytes State R)
    (H : Bytes → State) (s : OracleState Bytes State) (k : Nat) (r : HonestCall.Reply Publication) (del : Bool) :
    Entry.event (.replyReturned k r del) ∉
      entries ((plift (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx) o prog).runFrom H s).journal := by
  induction prog generalizing s with
  | done v => simp [plift, lift, embed, PTrace.runFrom]
  | ask q next ih =>
    cases h : findPatch s.patches q with
    | none =>
      simpa only [plift, lift, embed, PTrace.runFrom, h, List.nil_append, entries_inl,
        List.mem_cons, reduceCtorEq, false_or] using ih _ _
    | some p =>
      simpa only [plift, lift, embed, PTrace.runFrom, h, List.cons_append, List.nil_append,
        entries_inl, entries_inr, List.mem_cons, reduceCtorEq, false_or] using ih _ _

private theorem entries_pcheckedCall_sim_no_reply
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Bytes State Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Bytes → State) (s : OracleState Bytes State)
    (k : Nat) (rep : HonestCall.Reply Publication) (del : Bool) :
    Entry.event (.replyReturned k rep del) ∉
      entries ((pcheckedCall RPL .simulated d i c r st ss).runFrom H s).journal := by
  intro hmem
  unfold pcheckedCall at hmem
  dsimp only at hmem
  simp only [PTrace.runFrom, entries_inl, List.mem_cons] at hmem
  rcases hmem with heq | hmem
  · cases heq
  · split_ifs at hmem with hallow
    · simp only [simPhaseCall, runFrom_bind, PTrace.runFrom, entries_inl, entries_append,
        entries_map_inr, entries_nil, List.append_nil, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with heq | heq | h1 | heq | h2
      · cases heq
      · cases heq
      · exact entries_plift_no_reply (.simulator i .sampler) _ H s k rep del h1
      · cases heq
      · exact entries_plift_no_reply (.simulator i .code) _ H _ k rep del h2
    · simp only [PTrace.runFrom, entries_inl, entries_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      cases hmem

private theorem pscheduled_replyReturned_lt
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed)
    (d : Draw Secrets Bytes State Seed) (n : Nat)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (H : Bytes → State) (s : OracleState Bytes State),
      CallsOK (fun m => m < n) C i →
      ∀ (k : Nat) (rep : HonestCall.Reply Publication) (del : Bool),
        Entry.event (.replyReturned k rep del) ∈
          entries ((pscheduled RPL E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal →
        k < n := by
  induction C with
  | stop b =>
    intro c st ss i j o H s _ k rep del hmem
    simp [pscheduled, PTrace.runFrom, entries] at hmem
  | ask q next ih =>
    intro c st ss i j o H s hok k rep del hmem
    simp only [pscheduled, PTrace.runFrom] at hmem
    cases h : findPatch s.patches q with
    | none =>
      simp only [h, List.nil_append, entries_inl, List.mem_cons, reduceCtorEq, false_or] at hmem
      exact ih _ c _ _ i j o H _ (hok _) k rep del hmem
    | some p =>
      simp only [h, List.cons_append, List.nil_append, entries_inl, entries_inr,
        List.mem_cons, reduceCtorEq, false_or] at hmem
      exact ih _ c _ _ i j o H _ (hok _) k rep del hmem
  | call r deliver next ih =>
    intro c st ss i j o H s hok k rep del hmem
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      List.mem_append, List.mem_cons] at hmem
    rcases hmem with hcall | heq | hrest
    · exact (entries_pcheckedCall_sim_no_reply RPL d i c r st ss H s k rep del hcall).elim
    · cases heq; exact hok.1
    · exact ih _ c _ _ (i + 1) j o H _ (hok.2 _) k rep del hrest
  | prove x w next ih =>
    intro c st ss i j o H s hok k rep del hmem
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      List.mem_append, List.mem_cons] at hmem
    rcases hmem with hext | heq | hrest
    · exact (entries_embed_external_no_reply RPL.base (.ownProver o) _ st ss H s k rep del hext).elim
    · cases heq
    · exact ih _ c _ _ i j (o + 1) H _ (hok _) k rep del hrest
  | submit code next ih =>
    intro c st ss i j o H s hok k rep del hmem
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      List.mem_append, List.mem_cons] at hmem
    rcases hmem with h1 | h2 | heq | hrest
    · exact (entries_embed_external_no_reply RPL.base .requester code st ss H s k rep del h1).elim
    · exact (entries_embed_external_no_reply RPL.base (.verifier j) _ _ _ H _ k rep del h2).elim
    · cases heq
    · exact ih _ c _ _ i (j + 1) o H _ (hok _) k rep del hrest
  | advance proposed next ih =>
    intro c st ss i j o H s hok k rep del hmem
    simp only [pscheduled, PTrace.runFrom, entries_inl, List.mem_cons] at hmem
    rcases hmem with heq | hrest
    · cases heq
    · exact ih _ st ss i j o H s hok k rep del hrest

theorem shownBy_lt_of_callsBelow
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed)
    (ctx : Ctx) (n : Nat)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (hCalls : CallsBelow n C)
    (d : Draw Secrets Bytes State Seed) (owner : Nat) (addr : Bytes)
    (hshown : ShownBy RPL (simJournal RPL E ctx C d) owner addr) :
    owner < n := by
  obtain ⟨pub, hmem, _⟩ := hshown
  exact pscheduled_replyReturned_lt RPL E d n C ctx RPL.base.initial RPL.base.simInitial
    0 0 0 d.oracle OracleState.empty hCalls owner (some pub) true hmem

/-! ### 2. Repaired provider premises, complementary event, and `RawScannerInside` monotonicity -/

private theorem leafRecorded_mono_pred {A D : Type} {n : Nat}
    {P Q : A → Prop} (hPQ : ∀ a, P a → Q a)
    (src dst : List (A × D)) (hsub : ∀ av ∈ src, av ∈ dst)
    (tree : PartialTree D n) (h : PartialTree.LeafRecorded P src tree) :
    PartialTree.LeafRecorded Q dst tree := by
  induction tree with
  | sealed _ => trivial
  | leaf _ => obtain ⟨a, ha, hmem⟩ := h; exact ⟨a, hPQ a ha, hsub _ hmem⟩
  | branch _ l r il ir => exact ⟨il h.1, ir h.2⟩

theorem rawScannerInside_mono {S₁ S₂ : Finset (Fin (2^18))} (hsub : S₁ ⊆ S₂)
    {blocks : Fin 8 → State} (h : AspisRR.Round102.RawScannerInside S₁ blocks) :
    AspisRR.Round102.RawScannerInside S₂ blocks := by
  obtain ⟨out, hscan, hmem⟩ := h
  exact ⟨out, hscan, fun x hx => hsub (hmem x hx)⟩

/-- No earlier patch sits at any below-root address of any own path of `rc`. -/
def NoEarlierBelowRootPatch
    (patches : List (Bytes × State × Nat)) (rc : ProviderRootCall) : Prop :=
  ∀ p ∈ rc.ownPaths, ∀ a ∈ p.reads node rc.oracle, findPatch patches a = none

section RootLane7
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)
variable (pad : Input) (kSub : Nat) (iv : State) (Q : Nat)
variable (tgt : Draw Secrets Bytes State Seed → List State)

/-- Repair (1): `ProviderRootData` with conjunct 4 guarded by
`NoEarlierBelowRootPatch (patchesBeforeCall J owner) rc`, where
`patchesBeforeCall J owner` is the interpreter's own `OracleState.patches` at call `owner`. -/
def ProviderRootDataClean
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
    let dH := {d with oracle := H}
    let J := simJournal RPL E ctx C dH
    ShownBy RPL J owner addr →
    RootShape addr →
    let rc := call dH H owner addr
    addr = node rc.left.root rc.right.root ∧
    Opening.ProviderReadsOwnPaths node rc.oracle rc.ownPaths (rc.auxiliary.map Prod.fst) ∧
    (∀ av ∈ rc.auxiliary, av.2 = rc.oracle av.1) ∧
    (NoEarlierBelowRootPatch (patchesBeforeCall J owner) rc →
      ∀ p ∈ rc.ownPaths, ∀ a ∈ p.reads node rc.oracle,
        (a, rc.oracle a) ∈ (eval H (progOf RPL E ctx D toIn C pad kSub d)).1) ∧
    ProviderFrontierResidual rc.left rc.right rc.auxiliary (tgt d) ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.left ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.right ∧
    ProviderOpenedPositionsResidual rc.root rc.left rc.right rc.opened ∧
    rc.opened.card ≤ 22

/-- Complementary event to `NoEarlierBelowRootPatch`: an earlier installed patch sits at a
below-root address of a later shown root-class call's own path. Not excluded by `Coll`,
`TargetHit`, or `HiddenPatchFailureC` (the earlier call may be withheld and the verifier need
not open that path). Owned by the privacy lane (provider owner). -/
def EarlierBelowRootPatchHit
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (d : Draw Secrets Bytes State Seed) : Prop :=
  let J := simJournal RPL E ctx C d
  ∃ owner addr,
    ShownBy RPL J owner addr ∧
    RootShape addr ∧
    ¬ NoEarlierBelowRootPatch (patchesBeforeCall J owner) (call d d.oracle owner addr)

/-- Privacy-lane / provider-owned bound on `EarlierBelowRootPatchHit`. -/
def EarlierBelowRootPatchBound
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (B4 : ℚ) : Prop :=
  law.mass (fun d => EarlierBelowRootPatchHit RPL E ctx C call d) ≤ B4

/-- Repair (2): pure provider-only inventory premise replacing `ProviderHistoryInventoryOwned`.
Each honest call `owner < n` and tree `k < 3` has a fixed inventory `invOf d owner k` of size ≤ 264
containing `pullback k.val (call {d with oracle := H} H owner.val addr).opened` for every shown
root-class patch `(owner, addr)`. Mentions no verifier, `CleanRootNH`, `constructedSource`,
`prefixKey`, or coins. -/
def ProviderCallInventory
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18))) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (owner : Fin n) (k : Fin 3),
    (invOf d owner k).card ≤ 264 ∧
    ∀ (H : Bytes → State) (addr : Bytes),
      let dH := {d with oracle := H}
      ShownBy RPL (simJournal RPL E ctx C dH) owner.val addr →
      RootShape addr →
      AspisRR.Round70.pullback k.val (call dH H owner.val addr).opened ⊆ invOf d owner k

/-- Clean non-hidden root failure with no earlier below-root patch on any shown root call. -/
def CleanRootNH7
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins) : Prop :=
  CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H c ∧
  ¬ EarlierBelowRootPatchHit RPL E ctx C call {d with oracle := H}

/-- Clean non-hidden root failure at a fixed owning call `owner : Fin n` and tree `k : Fin 3`. -/
def CleanRootNHAt
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins) : Prop :=
  CleanRootNH7 RPL E V ctx D toIn law C pad kSub iv Q tgt call d H c ∧
  ∃ pos j pub ps hitAddr,
    RootWitnessTuple RPL E V ctx D toIn C d H c pos j pub ps k.val hitAddr owner.val

private def defaultRootSource7 (pad : Input) : RootSource :=
  { prover := .done pad
    programmed := fun _ => 0
    kind := 0
    root := 0
    left := .sealed 0
    right := .sealed 0
    auxiliary := []
    ownPaths := []
    opened := ∅ }

/-- Constructed `RootSource` keyed by `(owner : Fin n, k : Fin 3)`. -/
def constructedSourceAt
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (c : Coins) (H : Bytes → State) : RootSource :=
  if h : ∃ pos j pub ps hitAddr,
      RootWitnessTuple RPL E V ctx D toIn C d H c pos j pub ps k.val hitAddr owner.val then
    let pos := h.choose
    let j := h.choose_spec.choose
    let pub := h.choose_spec.choose_spec.choose
    let ps := h.choose_spec.choose_spec.choose_spec.choose
    let hitAddr := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let rc := call {d with oracle := H} H owner.val hitAddr
    { prover := .done (toIn pub)
      programmed := effective ps H
      kind := k.val
      root := rc.root
      left := rc.left
      right := rc.right
      auxiliary := rc.auxiliary
      ownPaths := rc.ownPaths
      opened := rc.opened }
  else defaultRootSource7 pad

/-- Witness `RootData` at `(owner, k)` using the call's fixed inventory `invOf d owner k`. -/
def witnessAt
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (c : Coins) (H : Bytes → State) : RootData :=
  let src := constructedSourceAt RPL E V ctx D toIn C pad n call owner k d c H
  modelRootData D src.prover src.programmed (invOf d owner k)

/-! ### 3. Discharging `accept`, `queryReads`, `pathCheck`, and `decode` under `ProviderRootDataClean` -/

private theorem clean_root_patch_shown_root7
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

private theorem below_depth18_unpatched_clean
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
    (hProv : ProviderRootDataClean RPL E ctx D toIn law C pad kSub tgt call)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hclean7 : CleanRootNH7 RPL E V ctx D toIn law C pad kSub iv Q tgt call d H c)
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
        have hrt := (clean_root_patch_shown_root7 RPL E V ctx D toIn law C pad kSub iv Q tgt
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
        obtain ⟨hshown, _, hroot⟩ := clean_root_patch_shown_root7 RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser frames classified budget cover d H c hclean pos j pub ps hf segment
          top pair.1 pair.2 htopRead hfind
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hroot
        have hownLog := hownLogG (by
          by_contra hbad
          exact hnoEarlier ⟨pair.2, top, hshown, hroot, hbad⟩)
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
        obtain ⟨hshown, _, hroot⟩ := clean_root_patch_shown_root7 RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser frames classified budget cover d H c hclean pos j pub ps hf segment
          top pair.1 pair.2 htopRead hfind
        obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, hleafL, hleafR, _, _⟩ :=
          hProv d hd H pair.2 top hshown hroot
        have hownLog := hownLogG (by
          by_contra hbad
          exact hnoEarlier ⟨pair.2, top, hshown, hroot, hbad⟩)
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

theorem constructed_source_checks_clean
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (classified : ProviderClassified clsAll5 RPL)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hProv : ProviderRootDataClean RPL E ctx D toIn law C pad kSub tgt call)
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hcleanAt : CleanRootNHAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d H c) :
    let src := constructedSourceAt RPL E V ctx D toIn C pad n call owner k d c H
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
    (∃ addr, ShownBy RPL (simJournal RPL E ctx C {d with oracle := H}) owner.val addr ∧
      RootShape addr ∧ src.opened = (call {d with oracle := H} H owner.val addr).opened) := by
  have hclean7 := hcleanAt.1
  have hclean := hclean7.1
  have hnoEarlier := hclean7.2
  have hex := hcleanAt.2
  dsimp only [constructedSourceAt]
  rw [dif_pos hex]
  set pos := hex.choose
  set j := hex.choose_spec.choose
  set pub := hex.choose_spec.choose_spec.choose
  set ps := hex.choose_spec.choose_spec.choose_spec.choose
  set hitAddr := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hwt : RootWitnessTuple RPL E V ctx D toIn C d H c pos j pub ps k.val hitAddr owner.val :=
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hf, hmarker, hshown, hroot, segment, p, q, hp, hq, _, hhitM, hokM, hsubM⟩ := hwt
  have hd := hclean.1
  let J := simJournal RPL E ctx C {d with oracle := H}
  let K := effective ps H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  have rawEmb := rawJournalEmbedding_ks_pub RPL E ctx D toIn hver C d H pad kSub pos j pub hf.1 (budget d hd H)
  obtain ⟨accepted, hitRead, embed⟩ := segment_model_receipt_pub RPL.base D toIn H J pos j pub ps hitAddr owner.val _
    segment hf.1 hmarker rawEmb
  obtain ⟨htopEq, honlyOwn, hauxCons, hownLogG, hprovF, _, _, hownPos, hcap⟩ :=
    hProv d hd H owner.val hitAddr hshown hroot
  have hownLog := hownLogG (by
    by_contra hbad
    exact hnoEarlier ⟨owner.val, hitAddr, hshown, hroot, hbad⟩)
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
    have htrAv : TranscriptShape av.1 := queryRead_transcript av.1 hqr
    have hnone : findPatch ps av.1 = none := by
      cases hfind : findPatch ps av.1 with
      | none => rfl
      | some pair =>
        have hnt := (clean_root_patch_shown_root7 RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser frames classified budget cover d H c hclean pos j pub ps hf segment
          av.1 pair.1 pair.2 (List.mem_map.mpr ⟨av, hav, rfl⟩) hfind).2.1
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
        have hnone := (below_depth18_unpatched_clean RPL E V ctx D toIn law C pad kSub iv Q tgt
          hver hstmt parser frames classified budget cover count call hProv d H c hclean7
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
      exact (below_depth18_unpatched_clean RPL E V ctx D toIn law C pad kSub iv Q tgt
        hver hstmt parser frames classified budget cover count call hProv d H c hclean7
        pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
    | right sb ch =>
      intro a ha
      exact (below_depth18_unpatched_clean RPL E V ctx D toIn law C pad kSub iv Q tgt
        hver hstmt parser frames classified budget cover count call hProv d H c hclean7
        pos j pub ps hf segment embed (le_refl 17) ch ht htailLog a ha).2
  exact ⟨hAccept, hQueryReads, hPathCheck, htr.1, htr.2.1, htr.2.2, hprovF, hownPos, hcap,
    ⟨hitAddr, hshown, hroot, rfl⟩⟩

/-- Raw prefix decoder keyed by `(owner : Fin n, k : Fin 3)`. -/
def rawDecoderAt
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (d : Draw Secrets Bytes State Seed) (owner : Fin n) (k : Fin 3) :
    List (Bytes × State) → Bytes → Option Req :=
  familyDecoder
    (fun hc : (Bytes → State) × Coins => CleanRootNHAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d hc.1 hc.2)
    (fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1))
    (fun hc => (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1).req)

/-- `PrefixDecodeResidual` for `rawDecoderAt`, proved from `prefixKey_determines_absorb` alone
(no `ProviderHistoryInventoryOwned` premise). -/
theorem constructed_decode_at
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (classified : ProviderClassified clsAll5 RPL)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (hProv : ProviderRootDataClean RPL E ctx D toIn law C pad kSub tgt call)
    (owner : Fin n) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hcleanAt : CleanRootNHAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d H c) :
    PrefixDecodeResidual (rawDecoderAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call invOf d owner k)
      (eval H (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d c H) := by
  have hfunc : PrefixFunctional
      (fun hc : (Bytes → State) × Coins => CleanRootNHAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d hc.1 hc.2)
      (fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
        (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1))
      (fun hc => (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1).req) := by
    rintro ⟨H₁, c₁⟩ ⟨H₂, c₂⟩ hc₁ hc₂ hkey
    have h1 := constructed_source_checks_clean RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser frames classified budget cover count n call hProv owner k d H₁ c₁ hc₁
    have h2 := constructed_source_checks_clean RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser frames classified budget cover count n call hProv owner k d H₂ c₂ hc₂
    obtain ⟨x₁, frame₁, receipt₁⟩ := model_data_chain D _ _ (eval H₁ (progOf RPL E ctx D toIn C pad kSub d)) (invOf d owner k) h1.1 h1.2.1
    obtain ⟨x₂, frame₂, receipt₂⟩ := model_data_chain D _ _ (eval H₂ (progOf RPL E ctx D toIn C pad kSub d)) (invOf d owner k) h2.1 h2.2.1
    have habs := prefixKey_determines_absorb H₁ H₂ iv Q
      (eval H₁ (progOf RPL E ctx D toIn C pad kSub d))
      (eval H₂ (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d c₁ H₁)
      (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d c₂ H₂)
      x₁ x₂ frame₁ frame₂ receipt₁ receipt₂
      (FS.eval_consistent H₁ _) (FS.eval_consistent H₂ _)
      (count d hc₁.1.1.1 H₁) (count d hc₂.1.1.1 H₂) hc₁.1.1.2.2.1 hc₂.1.1.2.2.1 hkey
    cases r1 : (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d c₁ H₁).req with
    | mk a1 i1 =>
      cases r2 : (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d c₂ H₂).req with
      | mk a2 i2 =>
        have ha : a1 = a2 := by
          change (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d c₁ H₁).req.absorb =
            (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d c₂ H₂).req.absorb at habs
          rw [r1, r2] at habs; exact habs
        have hi : i1 = i2 := by
          have hi1 : i1 = invOf d owner k := by
            have := congrArg Req.inv r1; simpa [witnessAt, modelRootData] using this.symm
          have hi2 : i2 = invOf d owner k := by
            have := congrArg Req.inv r2; simpa [witnessAt, modelRootData] using this.symm
          exact hi1.trans hi2.symm
        dsimp only
        rw [r1, r2, ha, hi]
  let elig : (Bytes → State) × Coins → Prop :=
    fun hc => CleanRootNHAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call owner k d hc.1 hc.2
  let key : (Bytes → State) × Coins → List (Bytes × State) × Bytes :=
    fun hc => prefixKey (eval hc.1 (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1)
  let req : (Bytes → State) × Coins → Req :=
    fun hc => (witnessAt RPL E V ctx D toIn C pad n call invOf owner k d hc.2 hc.1).req
  change familyDecoder elig key req (key ⟨H, c⟩).1 (key ⟨H, c⟩).2 = some (req ⟨H, c⟩)
  have witness : ∃ s, elig s ∧ key s = ((key ⟨H, c⟩).1, (key ⟨H, c⟩).2) := ⟨⟨H, c⟩, hcleanAt, rfl⟩
  simp only [familyDecoder, dif_pos witness]
  exact congrArg some (hfunc witness.choose ⟨H, c⟩ witness.choose_spec.1 hcleanAt witness.choose_spec.2)

/-! ### 4. Composed `RootInclusionNH7` and `third_wave_fresh_bound_all7` -/

def RootInclusionNH7 {O : Type}
    (n : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → Fin n → Fin 3 → List (Bytes × State) → Bytes → Option Req) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownRootNH RPL V D toIn (simJournal RPL E ctx C {d with oracle := H}) c →
    ¬ EarlierBelowRootPatchHit RPL E ctx C call {d with oracle := H} →
      (∃ (owner : Fin n) (k : Fin 3) (j : Nat), EventAt (sel d owner k) iv Q [] j (eval H (prog d))) ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (prog d)) ∨
      TargetHit (tgt d) (eval H (prog d))

theorem rootInclusionNH7_constructed
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (classified : ProviderClassified clsAll5 RPL)
    (n : Nat) (hCalls : CallsBelow n C)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 ≤ Q)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (hProv : ProviderRootDataClean RPL E ctx D toIn law C pad kSub tgt call)
    (hInv : ProviderCallInventory RPL E ctx law C n call invOf) :
    RootInclusionNH7 RPL E V ctx D toIn law C iv Q tgt n call
      (progOf RPL E ctx D toIn C pad kSub)
      (fun d owner k => checkedSelector (rawDecoderAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call invOf d owner k)) := by
  intro d hd H c hrootNH hnoEarlier
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit (tgt d) (eval H (progOf RPL E ctx D toIn C pad kSub d))
  · exact Or.inr (Or.inr hit)
  have hclean : CleanRootNH RPL E V ctx D toIn law C pad kSub iv Q tgt d H c :=
    ⟨hd, hrootNH, coll, hit⟩
  have hclean7 : CleanRootNH7 RPL E V ctx D toIn law C pad kSub iv Q tgt call d H c :=
    ⟨hclean, hnoEarlier⟩
  obtain ⟨pos, j, pub, ps, kind, hitAddr, owner, hwt⟩ :=
    clean_root_witness_exists RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser frames budget cover d H c hclean
  have hownerLt : owner < n := shownBy_lt_of_callsBelow RPL E ctx n C hCalls {d with oracle := H} owner hitAddr hwt.2.2.1
  have hkindLt : kind < 3 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hk3, _, _, _⟩ := hwt
    exact hk3
  let ownerFin : Fin n := ⟨owner, hownerLt⟩
  let kFin : Fin 3 := ⟨kind, hkindLt⟩
  have hcleanAt : CleanRootNHAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call ownerFin kFin d H c :=
    ⟨hclean7, pos, j, pub, ps, hitAddr, hwt⟩
  obtain ⟨hAccept, hQuery, hPath, hOnlyOwn, hAuxCons, hOwnLog, hProvF, hOwnPos, _, ⟨addr', hshown', hroot', hopEq⟩⟩ :=
    constructed_source_checks_clean RPL E V ctx D toIn law C pad kSub iv Q tgt
      hver hstmt parser frames classified budget cover count n call hProv ownerFin kFin d H c hcleanAt
  have hDec := constructed_decode_at RPL E V ctx D toIn law C pad kSub iv Q tgt
    hver hstmt parser frames classified budget cover count n call invOf hProv ownerFin kFin d H c hcleanAt
  let src := constructedSourceAt RPL E V ctx D toIn C pad n call ownerFin kFin d c H
  let w := witnessAt RPL E V ctx D toIn C pad n call invOf ownerFin kFin d c H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  let raw := rawDecoderAt RPL E V ctx D toIn law C pad kSub iv Q tgt n call invOf d ownerFin kFin
  have hChain := (model_data_chain D src.prover src.programmed lane (invOf d ownerFin kFin) hAccept hQuery).choose_spec.2
  have hInvPull : Round102.RawScannerInside (AspisRR.Round70.pullback src.kind src.opened) w.blocks := by
    have h0 := model_data_inventory D src.prover src.programmed src.kind src.opened hAccept
    have checked := checked_positions D src.prover src.programmed H lane iv Q (tgt d)
      src.kind src.root src.left src.right src.auxiliary src.ownPaths
      hPath hOnlyOwn hAuxCons hOwnLog hProvF (FS.eval_consistent H _) (count d hd H) coll hit
    have h1 := h0 (fun q hq pos => hOwnPos _ (List.mem_toFinset.mp (checked q hq pos)))
    simpa only [w, witnessAt, modelRootData] using h1
  have hKindEq : src.kind = kFin.val := by
    change (constructedSourceAt RPL E V ctx D toIn C pad n call ownerFin kFin d c H).kind = kFin.val
    unfold constructedSourceAt
    rw [dif_pos hcleanAt.2]
  have hSub : AspisRR.Round70.pullback src.kind src.opened ⊆ invOf d ownerFin kFin := by
    rw [hKindEq, hopEq]
    exact (hInv d hd ownerFin kFin).2 H addr' hshown' hroot'
  have hInvW : Round102.RawScannerInside w.req.inv w.blocks :=
    rawScannerInside_mono hSub hInvPull
  have hCap264 : (invOf d ownerFin kFin).card ≤ 264 := (hInv d hd ownerFin kFin).1
  have hPref := model_data_prefix D src.prover src.programmed H lane iv Q (invOf d ownerFin kFin) raw hAccept hQuery
    (FS.eval_consistent H _) (count d hd H) coll hCap264 hDec
  exact Or.inl ⟨ownerFin, kFin, (canonicalCut lane w).cut,
    eventAt_of_parts raw iv Q lane (canonicalCut lane w)
      (canonicalCut_trace lane w hChain)
      (canonicalCut_fresh lane w) hPref hInvW (count d hd H) coll⟩

private theorem lazyMean_exists_list {α O : Type} (p : LProgram Bytes State O)
    (P : α → LView Bytes State O → Prop) (B : ℚ)
    (l : List α)
    (hP : ∀ x ∈ l, lazyMean p (fun _ => none) (fun v => indicator (P x v)) ≤ B) :
    lazyMean p (fun _ => none) (fun v => indicator (∃ x ∈ l, P x v)) ≤ (l.length : ℚ) * B := by
  induction l with
  | nil =>
    have h0 : (fun v : LView Bytes State O => indicator (∃ x ∈ ([] : List α), P x v)) = fun _ => 0 := by
      funext v; unfold indicator; simp
    rw [h0, lazyMean_zero]
    simp
  | cons a rest ih =>
    have hle : ∀ v : LView Bytes State O,
        indicator (∃ x ∈ a :: rest, P x v) ≤ indicator (P a v) + indicator (∃ x ∈ rest, P x v) := by
      intro v
      unfold indicator
      by_cases ha : P a v
      · by_cases hr : ∃ x ∈ rest, P x v
        · simp [ha, hr]
        · simp [ha, hr]
      · by_cases hr : ∃ x ∈ rest, P x v
        · have hex : ∃ x ∈ a :: rest, P x v := by obtain ⟨x, hx, hp⟩ := hr; exact ⟨x, List.mem_cons_of_mem _ hx, hp⟩
          simp [ha, hr, hex]
        · have hnex : ¬ ∃ x ∈ a :: rest, P x v := by
            rintro ⟨x, hx, hp⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ha hp
            · exact hr ⟨x, hx, hp⟩
          simp [ha, hr, hnex]
    have h1 := lazyMean_mono p (fun _ => none) hle
    rw [lazyMean_add] at h1
    have hhead := hP a List.mem_cons_self
    have htail := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
    have hlen : ((a :: rest).length : ℚ) * B = B + (rest.length : ℚ) * B := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    linarith

private theorem caseR_lazy_fin3 {O : Type} (n : Nat)
    (sel : Fin n → Fin 3 → List (Bytes × State) → Bytes → Option Req) (iv : State) (N : Nat)
    (valid : ∀ owner k log a g, sel owner k log a = some g → ValidReq 264 log g)
    (p : LProgram Bytes State O) (count : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p (fun _ => none)
      (fun v => indicator (∃ (owner : Fin n) (k : Fin 3) (j : Nat), EventAt (sel owner k) iv N [] j v)) ≤
      ((n * 3 : Nat) : ℚ) * ((N : ℚ) * kernelC 264) := by
  let pairs : List (Fin n × Fin 3) :=
    (List.finRange n).flatMap (fun owner => (List.finRange 3).map (fun k => (owner, k)))
  have hlen : pairs.length = n * 3 := by
    simp [pairs, List.length_flatMap, List.length_finRange, List.sum_replicate]
  have heq : (fun v : LView Bytes State O =>
      indicator (∃ (owner : Fin n) (k : Fin 3) (j : Nat), EventAt (sel owner k) iv N [] j v)) =
      (fun v : LView Bytes State O =>
      indicator (∃ ok ∈ pairs, ∃ j : Nat, EventAt (sel ok.1 ok.2) iv N [] j v)) := by
    funext v
    congr 1
    apply propext
    constructor
    · rintro ⟨owner, k, j, hj⟩
      refine ⟨(owner, k), ?_, j, hj⟩
      simp [pairs]
    · rintro ⟨⟨owner, k⟩, _, j, hj⟩
      exact ⟨owner, k, j, hj⟩
  rw [heq, ← hlen]
  exact lazyMean_exists_list p (fun ok v => ∃ j, EventAt (sel ok.1 ok.2) iv N [] j v)
    ((N : ℚ) * kernelC 264) pairs
    (fun ok _ => caseR_lazy (sel ok.1 ok.2) iv N (valid ok.1 ok.2) p count)

private theorem mass_or4_le7 {X : Type} (law : HonestCall.Law X) (A B C D : X → Prop) :
    law.mass (fun x => A x ∨ B x ∨ C x ∨ D x) ≤
      law.mass A + law.mass B + law.mass C + law.mass D := by
  have h1 := mass_or_le law A (fun x => B x ∨ C x ∨ D x)
  have h2 := mass_or_le law B (fun x => C x ∨ D x)
  have h3 := mass_or_le law C D
  linarith

theorem third_wave_fresh_bound_all7
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RPL toIn clsAll5)
    (classified : ProviderClassified clsAll5 RPL)
    (olaw : HonestCall.Law (Bytes → State))
    (cover : FixedShownTargetCoverP RPL E ctx law C clsAll5 tgt)
    (n : Nat)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ kSub)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (sel : Draw Secrets Bytes State Seed → Fin n → Fin 3 → List (Bytes × State) → Bytes → Option Req)
    (beta B1 B3 B4 : ℚ)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (progOf RPL E ctx D toIn C pad kSub d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (progOf RPL E ctx D toIn C pad kSub d)).1.length ≤ Q)
    (hvalid : ∀ d owner k log a g, sel d owner k log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law (progOf RPL E ctx D toIn C pad kSub) tgt beta)
    (hRt : RootInclusionNH7 RPL E V ctx D toIn law C iv Q tgt n call
      (progOf RPL E ctx D toIn C pad kSub) sel)
    (hEarlier : EarlierBelowRootPatchBound RPL E ctx law C call B4)
    (h1 : cmean (fun c : Coins => law.mass (fun d => VPFailC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B1)
    (h3 : cmean (fun c : Coins => law.mass (fun d => HiddenPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3) :
    cmean (fun c : Coins => law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤
      B1 + (((n * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC 264) + BinCombinedMerkleCollision.kappa Q + 2 * beta) + B4 + B3 := by
  let prog := progOf RPL E ctx D toIn C pad kSub
  have ht : cmean (fun c : Coins => law.mass (fun d =>
      ResidualTranscriptNH RPL V D toIn (simJournal RPL E ctx C d) c)) ≤ 0 + 0 + beta :=
    cmean_le_lazy3 law olaw hI prog hG _ (fun _ _ => False) (fun _ _ => False)
      (fun d v => TargetHit (tgt d) v) 0 0 beta
      (fun c d hd H hf => Or.inr (Or.inr
        ((third_wave_transcript_split_all5 RPL E V ctx D toIn C hver hstmt parser frames
          d H pad kSub (budget d hd H) (tgt d) (cover d hd H) c hf.1).resolve_right hf.2)))
      (fun d _ => lazy_false (prog d)) (fun d _ => lazy_false (prog d)) hTgt
  have hrClean : cmean (fun c : Coins => law.mass (fun d =>
      ShownRootNH RPL V D toIn (simJournal RPL E ctx C d) c ∧
      ¬ EarlierBelowRootPatchHit RPL E ctx C call d)) ≤
        ((n * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC 264) + BinCombinedMerkleCollision.kappa Q + beta :=
    cmean_le_lazy3 law olaw hI prog hG _
      (fun d v => ∃ (owner : Fin n) (k : Fin 3) (j : Nat), EventAt (sel d owner k) iv Q [] j v)
      (fun _ v => BinCombinedMerkleCollision.Coll iv Q v)
      (fun d v => TargetHit (tgt d) v)
      (((n * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC 264)) (BinCombinedMerkleCollision.kappa Q) beta
      (fun c d hd H h => hRt d hd H c h.1 h.2)
      (fun d hd => caseR_lazy_fin3 n (sel d) iv Q (hvalid d) (prog d) (hcount d hd))
      (fun d hd => coll_lazy iv Q (prog d) (hcount d hd)) hTgt
  have hrSplit : ∀ c : Coins,
      law.mass (fun d => ShownRootNH RPL V D toIn (simJournal RPL E ctx C d) c) ≤
      law.mass (fun d => ShownRootNH RPL V D toIn (simJournal RPL E ctx C d) c ∧
        ¬ EarlierBelowRootPatchHit RPL E ctx C call d) +
      law.mass (fun d => EarlierBelowRootPatchHit RPL E ctx C call d) := by
    intro c
    exact le_trans (mass_mono law _ _ (fun d h =>
      if he : EarlierBelowRootPatchHit RPL E ctx C call d then Or.inr he else Or.inl ⟨h, he⟩))
      (mass_or_le law _ _)
  have hr : cmean (fun c : Coins => law.mass (fun d =>
      ShownRootNH RPL V D toIn (simJournal RPL E ctx C d) c)) ≤
        (((n * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC 264) + BinCombinedMerkleCollision.kappa Q + beta) + B4 := by
    have hE : law.mass (fun d => EarlierBelowRootPatchHit RPL E ctx C call d) ≤ B4 := hEarlier
    have hm := cmean_mono hrSplit
    simp only [cmean_add, cmean_const] at hm
    linarith
  have hs : ∀ c : Coins, law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) ≤
      law.mass (fun d => VPFailC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) +
      law.mass (fun d => ResidualTranscriptNH RPL V D toIn (simJournal RPL E ctx C d) c) +
      law.mass (fun d => ShownRootNH RPL V D toIn (simJournal RPL E ctx C d) c) +
      law.mass (fun d => HiddenPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) := by
    intro c
    exact le_trans (mass_mono law _ _ (fun d hf => residual_split_all5 RPL E V ctx D toIn C d c hver classified hf))
      (mass_or4_le7 law _ _ _ _)
  have hm := cmean_mono hs
  simp only [cmean_add] at hm
  linarith

end RootLane7
end AspisRR.BlitzAll7
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll7.patchesBeforeCall_eq_state
#print axioms AspisRR.BlitzAll7.patchesBeforeCall_eq_state
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll7.shownBy_lt_of_callsBelow
#print axioms AspisRR.BlitzAll7.shownBy_lt_of_callsBelow
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll7.constructed_source_checks_clean
#print axioms AspisRR.BlitzAll7.constructed_source_checks_clean
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll7.constructed_decode_at
#print axioms AspisRR.BlitzAll7.constructed_decode_at
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll7.rootInclusionNH7_constructed
#print axioms AspisRR.BlitzAll7.rootInclusionNH7_constructed
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll7.third_wave_fresh_bound_all7
#print axioms AspisRR.BlitzAll7.third_wave_fresh_bound_all7
end
