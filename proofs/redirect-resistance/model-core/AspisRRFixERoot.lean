import AspisRRFixDRoot

/-! FixE row-indexed root inventory repair:
(1) `ProviderCallInventoryDKT`: row-indexed inventory `invOf : Draw → Fin n → Fin m → Fin 3 → Finset (Fin (2^18))`,
    every row has cardinality ≤ `K`, and for every `(H, addr)` there exists a row `row : Fin m` covering
    `pullback k (call dH H owner addr).opened`.
(2) `providerCallInventoryDKT_of_DK`: old `ProviderCallInventoryDK` implies `ProviderCallInventoryDKT` at `m = 1`.
(3) Row-indexed witness/decoder (`witnessAtE`, `rawDecoderAtFixE`, `constructed_decode_at_fixE`),
    row-indexed root inclusion (`RootInclusionNHDFixE`, `rootInclusion_fixE`), and
    row-indexed third-wave fresh bound (`third_wave_fresh_bound_fixE`) with root term
    `((n * m * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K)` (linear in `m`). -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixE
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
open AspisRR.SplitA AspisRR.MergeA AspisRR.FixB AspisRR.FixD
open AspisRR.BlitzAll7 (journalBeforeCall patchesBeforeCall NoEarlierBelowRootPatch rawScannerInside_mono)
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

/-! ### 1. Lazy union bound over `(owner : Fin n, row : Fin m, k : Fin 3)` -/

private theorem lazyMean_exists_listE {α O : Type} (p : LProgram Bytes State O)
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
    have ih := lazyMean_exists_listE p P B hB xs
    have h1 := hB a
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private theorem caseR_lazy_finM3_K {O : Type} (n m K : Nat)
    (sel : Fin n → Fin m → Fin 3 → List (Bytes × State) → Bytes → Option Req) (iv : State) (N : Nat)
    (valid : ∀ owner row k log a g, sel owner row k log a = some g → ValidReq K log g)
    (p : LProgram Bytes State O) (count : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p (fun _ => none)
      (fun v => indicator (∃ (owner : Fin n) (row : Fin m) (k : Fin 3) (j : Nat),
        EventAt (sel owner row k) iv N [] j v)) ≤
      ((n * m * 3 : Nat) : ℚ) * ((N : ℚ) * kernelC K) := by
  let triples : List (Fin n × Fin m × Fin 3) :=
    (List.finRange n).flatMap (fun owner =>
      (List.finRange m).flatMap (fun row =>
        (List.finRange 3).map (fun k => (owner, row, k))))
  have hlen : triples.length = n * m * 3 := by
    have hinner : ∀ owner : Fin n,
        ((List.finRange m).flatMap (fun row => (List.finRange 3).map (fun k => (owner, row, k)))).length = m * 3 := by
      intro owner
      simp [List.length_flatMap, List.length_finRange, List.sum_replicate]
    simp [triples, List.length_flatMap, hinner, List.length_finRange, List.sum_replicate, Nat.mul_assoc]
  have heq : (fun v : LView Bytes State O =>
      indicator (∃ (owner : Fin n) (row : Fin m) (k : Fin 3) (j : Nat),
        EventAt (sel owner row k) iv N [] j v)) =
      (fun v => indicator (∃ t ∈ triples, ∃ j, EventAt (sel t.1 t.2.1 t.2.2) iv N [] j v)) := by
    funext v
    congr 1
    apply propext
    constructor
    · rintro ⟨owner, row, k, j, hj⟩
      exact ⟨(owner, row, k),
        List.mem_flatMap.mpr ⟨owner, List.mem_finRange owner,
          List.mem_flatMap.mpr ⟨row, List.mem_finRange row,
            List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩⟩,
        j, hj⟩
    · rintro ⟨⟨owner, row, k⟩, _, j, hj⟩
      exact ⟨owner, row, k, j, hj⟩
  rw [heq]
  have hbound := lazyMean_exists_listE p
    (fun (t : Fin n × Fin m × Fin 3) v => ∃ j, EventAt (sel t.1 t.2.1 t.2.2) iv N [] j v)
    ((N : ℚ) * kernelC K)
    (fun t => caseR_lazy_K K (sel t.1 t.2.1 t.2.2) iv N (valid t.1 t.2.1 t.2.2) p count)
    triples
  simpa only [hlen] using hbound

/-! ### 2. Row-indexed inventory premise, decoder, root inclusion, and third-wave bound -/

section FixERoot
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)
variable (pad : Input) (kSub : Nat) (iv : State) (Q : Nat)

/-- Table-indexed per-call inventory premise: for each call `owner : Fin n`, row `row : Fin m`,
and tree kind `k : Fin 3`, `invOf d owner row k` has cardinality at most `K`; and for every
oracle `H` and delivered installed root-shaped address `addr`, there exists a row `row : Fin m`
whose inventory covers `pullback k (call dH H owner addr).opened`. -/
def ProviderCallInventoryDKT
    (n m K : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin m → Fin 3 → Finset (Fin (2^18))) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (owner : Fin n) (k : Fin 3),
    (∀ row : Fin m, (invOf d owner row k).card ≤ K) ∧
    ∀ (H : Bytes → State) (addr : Bytes),
      let dH := { d with oracle := H }
      let J := simJournal RPL E ctx C dH
      ShownByD J owner.val →
      InstalledBy J owner.val addr →
      RootShape addr →
      ∃ row : Fin m,
        AspisRR.Round70.pullback k.val (call dH H owner.val addr).opened ⊆ invOf d owner row k

/-- The single-inventory premise `ProviderCallInventoryDK` implies `ProviderCallInventoryDKT` at `m = 1`. -/
theorem providerCallInventoryDKT_of_DK
    (n K : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin 3 → Finset (Fin (2^18)))
    (hInv : ProviderCallInventoryDK RPL E ctx law C n K call invOf) :
    ProviderCallInventoryDKT RPL E ctx law C n 1 K call (fun d owner _ k => invOf d owner k) := by
  intro d hd owner k
  refine ⟨fun _ => (hInv d hd owner k).1, fun H addr hshown hinst hroot => ?_⟩
  exact ⟨⟨0, Nat.zero_lt_one⟩, (hInv d hd owner k).2 H addr hshown hinst hroot⟩

/-- Witness `RootData` at `(owner, row, k)` using row `row`'s fixed inventory `invOf d owner row k`. -/
def witnessAtE
    (n m : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin m → Fin 3 → Finset (Fin (2^18)))
    (owner : Fin n) (row : Fin m) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (c : Coins) (H : Bytes → State) : RootData :=
  witnessAtD RPL E V ctx D toIn C pad n call (fun d' o' k' => invOf d' o' row k') owner k d c H

/-- Row-indexed raw prefix decoder at `(d, owner, row, k)`. -/
def rawDecoderAtFixE
    (tgt : Draw Secrets Bytes State Seed → List State)
    (n m : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin m → Fin 3 → Finset (Fin (2^18)))
    (d : Draw Secrets Bytes State Seed) (owner : Fin n) (row : Fin m) (k : Fin 3) :
    List (Bytes × State) → Bytes → Option Req :=
  rawDecoderAtFixB RPL E V ctx D toIn law C pad kSub iv Q tgt n call
    (fun d' o' k' => invOf d' o' row k') d owner k

/-- Prefix decoding at `(d, owner, row, k)`: reuses `constructed_decode_at_fixD` at row slice `row`. -/
theorem constructed_decode_at_fixE
    (StmtOK : Pub → Prop) (n m P : Nat)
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
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin m → Fin 3 → Finset (Fin (2^18)))
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
    (owner : Fin n) (row : Fin m) (k : Fin 3)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (hcleanAt : CleanRootNHDAtFixB RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n call owner k d H c) :
    PrefixDecodeResidual
      (rawDecoderAtFixE RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n m call invOf d owner row k)
      (eval H (progOf RPL E ctx D toIn C pad kSub d))
      (witnessAtE RPL E V ctx D toIn C pad n m call invOf owner row k d c H) :=
  constructed_decode_at_fixD RPL E V ctx D toIn law C pad kSub iv Q
    StmtOK n P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
    call (fun d' o' k' => invOf d' o' row k') hProv owner k d H c hcleanAt

/-- Row-indexed root inclusion event over `(owner : Fin n, row : Fin m, k : Fin 3)`. -/
def RootInclusionNHDFixE {O : Type}
    (tgt : Draw Secrets Bytes State Seed → List State)
    (n m : Nat)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → Fin n → Fin m → Fin 3 → List (Bytes × State) → Bytes → Option Req) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownRootNHD RPL V D toIn (simJournal RPL E ctx C { d with oracle := H }) c →
    ¬ EarlierBelowRootPatchHitD RPL E ctx C call { d with oracle := H } →
      (∃ (owner : Fin n) (row : Fin m) (k : Fin 3) (j : Nat), EventAt (sel d owner row k) iv Q [] j (eval H (prog d))) ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (prog d)) ∨
      TargetHit (tgt d) (eval H (prog d)) ∨
      DomainPrefixHit (eval H (prog d))

/-- Row-indexed root inclusion under `ProviderRootDataCleanS` and `ProviderCallInventoryDKT`. -/
theorem rootInclusion_fixE
    (StmtOK : Pub → Prop) (n m P K : Nat)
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
    (invOf : Draw Secrets Bytes State Seed → Fin n → Fin m → Fin 3 → Finset (Fin (2^18)))
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad kSub (coinTargets n labels extra) call)
    (hInv : ProviderCallInventoryDKT RPL E ctx law C n m K call invOf) :
    RootInclusionNHDFixE RPL E V ctx D toIn law C iv Q (coinTargets n labels extra) n m call
      (progOf RPL E ctx D toIn C pad kSub)
      (fun d owner row k => checkedSelectorK K (rawDecoderAtFixE RPL E V ctx D toIn law C pad kSub iv Q
        (coinTargets n labels extra) n m call invOf d owner row k)) := by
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
  obtain ⟨rowFin, hSubRaw⟩ := (hInv d hd ownerFin kFin).2 H addr' hshown' hinst' hroot'
  have hCapK : (invOf d ownerFin rowFin kFin).card ≤ K := (hInv d hd ownerFin kFin).1 rowFin
  have hDec := constructed_decode_at_fixE RPL E V ctx D toIn law C pad kSub iv Q
    StmtOK n m P labels extra hver hstmt parser hCalls hStmtOK hgram hNoFail hCoin hPred budget count
    call invOf hProv ownerFin rowFin kFin d H c hcleanAt
  let src := constructedSourceAtD RPL E V ctx D toIn C pad n call ownerFin kFin d c H
  let w := witnessAtE RPL E V ctx D toIn C pad n m call invOf ownerFin rowFin kFin d c H
  let lane := eval H (progOf RPL E ctx D toIn C pad kSub d)
  let raw := rawDecoderAtFixE RPL E V ctx D toIn law C pad kSub iv Q (coinTargets n labels extra) n m call invOf d ownerFin rowFin kFin
  have hChain := (model_data_chain D src.prover src.programmed lane (invOf d ownerFin rowFin kFin) hAccept hQuery).choose_spec.2
  have hInvPull : Round102.RawScannerInside (AspisRR.Round70.pullback src.kind src.opened) w.blocks := by
    have h0 := model_data_inventory D src.prover src.programmed src.kind src.opened hAccept
    have checked := checked_positions D src.prover src.programmed H lane iv Q (coinTargets n labels extra d)
      src.kind src.root src.left src.right src.auxiliary src.ownPaths
      hPath hOnlyOwn hAuxCons hOwnLog hProvF (FS.eval_consistent H _) (count d hd H) coll hit
    have h1 := h0 (fun q hq pos => hOwnPos _ (List.mem_toFinset.mp (checked q hq pos)))
    simpa only [w, witnessAtE, witnessAtD, modelRootData] using h1
  have hKindEq : src.kind = kFin.val := by
    change (constructedSourceAtD RPL E V ctx D toIn C pad n call ownerFin kFin d c H).kind = kFin.val
    unfold constructedSourceAtD
    rw [dif_pos hcleanAt.2]
  have hSub : AspisRR.Round70.pullback src.kind src.opened ⊆ invOf d ownerFin rowFin kFin := by
    rw [hKindEq, hopEq]
    exact hSubRaw
  have hInvW : Round102.RawScannerInside w.req.inv w.blocks :=
    rawScannerInside_mono hSub hInvPull
  have hPref := model_data_prefix_K K D src.prover src.programmed H lane iv Q (invOf d ownerFin rowFin kFin) raw hAccept hQuery
    (FS.eval_consistent H _) (count d hd H) coll hCapK hDec
  exact Or.inl ⟨ownerFin, rowFin, kFin, (canonicalCut lane w).cut,
    eventAt_of_parts_K K raw iv Q lane (canonicalCut lane w)
      (canonicalCut_trace lane w hChain)
      (canonicalCut_fresh lane w) hPref hInvW (count d hd H) coll⟩

private theorem mass_le_lazy4E {O : Type} (law : HonestCall.Law (Draw Secrets Bytes State Seed))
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

private theorem cmean_le_lazy4E {O : Type} (law : HonestCall.Law (Draw Secrets Bytes State Seed))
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
        cmean_mono (fun c => mass_le_lazy4E law olaw hI prog hG (ev c) E1 E2 E3 E4 B1 B2 B3 B4 (hincl c) h1 h2 h3 h4)
    _ = B1 + B2 + B3 + B4 := cmean_const _

/-- Row-indexed third-wave fresh-failure bound: root term is `((n * m * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K)`. -/
theorem third_wave_fresh_bound_fixE
    (StmtOK : Pub → Prop) (n m P K : Nat)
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
    (sel : Draw Secrets Bytes State Seed → Fin n → Fin m → Fin 3 → List (Bytes × State) → Bytes → Option Req)
    (beta B1 B3 B4 : ℚ)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (progOf RPL E ctx D toIn C pad kSub d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (progOf RPL E ctx D toIn C pad kSub d)).1.length ≤ Q)
    (hvalid : ∀ d owner row k log a g, sel d owner row k log a = some g → ValidReq K log g)
    (hTgt : TargetHitBound law (progOf RPL E ctx D toIn C pad kSub) (coinTargets n labels extra) beta)
    (hRt : RootInclusionNHDFixE RPL E V ctx D toIn law C iv Q (coinTargets n labels extra) n m call
      (progOf RPL E ctx D toIn C pad kSub) sel)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (h1 : cmean (fun c : Coins => law.mass (fun d => VPFailC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B1)
    (h3 : cmean (fun c : Coins => law.mass (fun d => WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3) :
    cmean (fun c : Coins => law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤
      B1 + (((n * m * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K) + kappa Q + beta + (Q : ℚ) * 16842752 / Fintype.card State) + B4 + B3 := by
  let prog := progOf RPL E ctx D toIn C pad kSub
  have hb2Clean : cmean (fun c : Coins => law.mass (fun d =>
      ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c ∧
      ¬ EarlierBelowRootPatchHitD RPL E ctx C call d)) ≤
        ((n * m * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K) + kappa Q + beta + (Q : ℚ) * 16842752 / Fintype.card State := by
    apply cmean_le_lazy4E law olaw hI prog hG
      (fun c d => ShownReuseNHD RPL V D toIn (simJournal RPL E ctx C d) c ∧
        ¬ EarlierBelowRootPatchHitD RPL E ctx C call d)
      (fun d v => ∃ (owner : Fin n) (row : Fin m) (k : Fin 3) (j : Nat), EventAt (sel d owner row k) iv Q [] j v)
      (fun _ v => BinCombinedMerkleCollision.Coll iv Q v)
      (fun d v => TargetHit (coinTargets n labels extra d) v)
      (fun _ v => DomainPrefixHit v)
      (((n * m * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K)) (kappa Q) beta ((Q : ℚ) * 16842752 / Fintype.card State)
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
    · intro d hd; exact caseR_lazy_finM3_K n m K (sel d) iv Q (hvalid d) (prog d) (hcount d hd)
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
        (((n * m * 3 : Nat) : ℚ) * ((Q : ℚ) * kernelC K) + kappa Q + beta + (Q : ℚ) * 16842752 / Fintype.card State) + B4 := by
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

end FixERoot

/-- At `m = 1`, the FixE root term equals the FixD root term. -/
theorem fixE_root_term_at_one (n Nr K : Nat) :
    ((n * 1 * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) =
    ((n * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) := by
  simp

end AspisRR.FixE

#check @AspisRR.FixE.ProviderCallInventoryDKT
#check @AspisRR.FixE.providerCallInventoryDKT_of_DK
#check @AspisRR.FixE.constructed_decode_at_fixE
#check @AspisRR.FixE.rootInclusion_fixE
#check @AspisRR.FixE.third_wave_fresh_bound_fixE
#check @AspisRR.FixE.fixE_root_term_at_one
#print axioms AspisRR.FixE.providerCallInventoryDKT_of_DK
#print axioms AspisRR.FixE.constructed_decode_at_fixE
#print axioms AspisRR.FixE.rootInclusion_fixE
#print axioms AspisRR.FixE.third_wave_fresh_bound_fixE
#print axioms AspisRR.FixE.fixE_root_term_at_one
