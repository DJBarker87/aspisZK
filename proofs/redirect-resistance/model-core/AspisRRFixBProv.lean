import AspisRRSplitAProv
import AspisRRSplitADefs
import AspisRRBlitzAll4Seg
import AspisRRRealSwap

/-! F1 + F3 + F4 provider-local premises and journal provenance:
- Exact single-valued duplex predecessor `duplexPred` (replaces `Fin 5` `ParsedTargetCover`,
  eliminating F1 obstruction #1: shifted slices `fixed 1`/`fixed 34`).
- `DomainPrefixHit` (`PrecommitPrefixHit ∨ OpeningPrefixHit`, lazy bound `N * 16842752 / |State|`).
- `PatchAnswersCoinOnly`, `coinTargets`, and `DeliveredTranscriptPred` (eliminating F1 obstruction #2
  and keeping the row-0 anchor oracle answer out of the target list).
- `StmtOK`-guarded `DeliveredPatchGrammarOK` and `HonestStatementsOK` (notes item 17 / F4).
- `NoPatchOnFailure` and `WithheldOnlyPointRead` (shrinking F3 triggers by removing delivered failed calls). -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixB
open FS FS2 FS2.Duplex AspisR1
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealDelivered
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealKSBridge AspisRR.RealReuse AspisRR.RealReuseKS
open AspisRR.RealSwap
open AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3 AspisRR.BlitzB2a AspisRR.Round77 AspisRR.Round222
open AspisRR.BlitzB2d (TranscriptShape BindingShape AbsorbShape VerifierShape preDomain
  aliasPublic precommit_length binding_domain start_ne_precommit read_not_binding
  verifier_reads verifierShape_head_absorb transcript_coverage)
open AspisRR.BlitzAll4 AspisRR.BlitzAll5 AspisRR.SplitA
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1.OraclePortStoredExperimentC4
open AspisRR.Round220 (reseed_length)
attribute [local instance] Classical.propDecidable

/-! ### 1. Exact duplex predecessor (`duplexPred`) and `DomainPrefixHit` -/

/-- Exact single-valued duplex predecessor state of a non-start transcript frame:
- for a 62-byte `openingDomain`-prefixed frame (reseed), the trailing 32 bytes;
- otherwise, the leading 32 bytes (`fixed 0`).
Never extracts shifted slices (`fixed 1`, `fixed 34`). -/
def duplexPred (q : Bytes) : Option State :=
  if q.take 29 = RawTranscriptFrameBytes.openingDomain ∧ q.length = 62 then
    BinRawByteCollisionTargets.trailing q
  else
    BinRawByteCollisionTargets.fixed 0 q

theorem openingDomain_length : RawTranscriptFrameBytes.openingDomain.length = 29 := rfl

theorem reseed_take_openingDomain (tag : AspisV8R19.DuplexFrames.Byte) (s : State) :
    (RawTranscriptFrameBytes.reseed tag s).take 29 = RawTranscriptFrameBytes.openingDomain := by
  have hlen : RawTranscriptFrameBytes.openingDomain.length = 29 := rfl
  simp only [RawTranscriptFrameBytes.reseed, List.append_assoc]
  rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]

theorem duplexPred_reseed (tag : AspisV8R19.DuplexFrames.Byte) (s : State) :
    duplexPred (RawTranscriptFrameBytes.reseed tag s) = some s := by
  unfold duplexPred
  rw [if_pos ⟨reseed_take_openingDomain tag s, reseed_length tag s⟩]
  exact BinRawByteCollisionTargets.trailing_frame _ s

theorem duplexPred_challenge (s : State) :
    duplexPred (AspisRR.Fixed.challengeInput s) = some s := by
  unfold duplexPred
  have hlen : (AspisRR.Fixed.challengeInput s).length ≠ 62 := by
    simp [AspisRR.Fixed.challengeInput, bytes_length]
  rw [if_neg (fun h => hlen h.2)]
  exact BinRawByteCollisionTargets.fixed_frame 0 [] s [1] rfl

theorem duplexPred_of_fixed0 (q : Bytes) (s : State)
    (h : BinRawByteCollisionTargets.fixed 0 q = some s) :
    duplexPred q = some s ∨ (bytes s).take 29 = RawTranscriptFrameBytes.openingDomain := by
  unfold duplexPred
  by_cases hc : q.take 29 = RawTranscriptFrameBytes.openingDomain ∧ q.length = 62
  · right
    have hlen32 : 32 ≤ q.length := by omega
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
    exact hc.1
  · left
    rw [if_neg hc]
    exact h

/-- Exact ordered predecessor in `rowsLog`: every non-start row read has an earlier read `(a, s)`
such that either `duplexPred q = some s` or `s` starts with the 29-byte `openingDomain`. -/
theorem row_ordered_duplexPred (x : AspisRR.Public) (L : List (Bytes × State)) (root : State)
    (pl : Nat → Bytes) (i : Nat) (q : Bytes) (u : State)
    (read : L[i]? = some (q, u)) (row : RowRead x L root pl i q u) :
    q = AspisRR.Fixed.semanticStartAddress x root ∨
      ∃ j a s, j < i ∧ L[j]? = some (a, s) ∧
        (duplexPred q = some s ∨ (bytes s).take 29 = RawTranscriptFrameBytes.openingDomain) := by
  rcases row with ⟨n, _, chain⟩ | ⟨s, n, j, eq, _, earlier, chain⟩
  · cases chain with
    | start j s h => exact Or.inl (congrArg Prod.fst (Option.some.inj (read.symm.trans h)))
    | step m j k s t prior earlier bound h =>
      have eq : q = producingInput x root pl (m + 1) s :=
        congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      obtain ⟨a, ha⟩ := chain_idx prior
      refine Or.inr ⟨j, a, s, earlier, ha, ?_⟩
      rw [eq]
      by_cases h55 : m + 1 = 55
      · rw [h55, AspisRR.Round220.producing_reseed]
        exact Or.inl (duplexPred_reseed x.tag s)
      · apply duplexPred_of_fixed0
        apply BinRawByteCollisionTargets.prefix_of_take
        have hne0 : m + 1 ≠ 0 := by omega
        simp only [producingInput, if_neg hne0, if_neg h55]
        split_ifs <;>
          simp [RawTranscriptFrameBytes.rowZero, RawTranscriptFrameBytes.absorb,
            AspisRR.Fixed.advanceInput, List.append_assoc, List.take_append, bytes_length]
    | resume32 m j k s t prior selected earlier h =>
      have eq : q = producingInput x root pl 73 s :=
        congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      obtain ⟨a, ha⟩ := chain_idx prior
      refine Or.inr ⟨j, a, s, earlier, ha, ?_⟩
      rw [eq]
      apply duplexPred_of_fixed0
      apply BinRawByteCollisionTargets.prefix_of_take
      simp [producingInput, RawTranscriptFrameBytes.absorb,
        List.append_assoc, List.take_append, bytes_length]
  · obtain ⟨a, ha⟩ := chain_idx chain
    exact Or.inr ⟨j, a, s, earlier, ha, Or.inl (eq.symm ▸ duplexPred_challenge s)⟩

/-- A raw oracle read returned a state whose first 29 bytes equal `openingDomain`. -/
def OpeningPrefixHit {O : Type} (v : LView Bytes State O) : Prop :=
  ∃ av ∈ v.1, (bytes av.2).take 29 = RawTranscriptFrameBytes.openingDomain

/-- Unified domain-prefix hit for raw oracle answers (`preDomain` 30 bytes or `openingDomain` 29 bytes). -/
def DomainPrefixHit {O : Type} (v : LView Bytes State O) : Prop :=
  PrecommitPrefixHit v ∨ OpeningPrefixHit v

private def mkOpenState (b0 b1 b2 : Fin 256) : State :=
  fun i => if h : i.val < 29 then
      RawTranscriptFrameBytes.openingDomain[i.val]'(by rw [openingDomain_length]; omega)
    else if i.val = 29 then b0
    else if i.val = 30 then b1
    else b2

def openingPrefixList : List State :=
  (List.finRange 256).flatMap fun b0 =>
    (List.finRange 256).flatMap fun b1 =>
      (List.finRange 256).map fun b2 => mkOpenState b0 b1 b2

theorem openingPrefixList_length : openingPrefixList.length ≤ 16777216 := by
  have hmid : ∀ b0 : Fin 256,
      ((List.finRange 256).flatMap fun b1 =>
        (List.finRange 256).map fun b2 => mkOpenState b0 b1 b2).length ≤ 65536 := by
    intro b0
    have h1 := AspisRR.BlitzGlue.flatMap_length_cap
      (fun b1 : Fin 256 => (List.finRange 256).map fun b2 => mkOpenState b0 b1 b2)
      256 (List.finRange 256) (fun _ _ => by rw [List.length_map, List.length_finRange])
    rw [List.length_finRange] at h1
    exact h1
  have h2 := AspisRR.BlitzGlue.flatMap_length_cap
    (fun b0 : Fin 256 => (List.finRange 256).flatMap fun b1 =>
      (List.finRange 256).map fun b2 => mkOpenState b0 b1 b2)
    65536 (List.finRange 256) (fun b0 _ => hmid b0)
  rw [List.length_finRange] at h2
  exact h2

theorem mem_openingPrefixList (s : State) (h : (bytes s).take 29 = RawTranscriptFrameBytes.openingDomain) :
    s ∈ openingPrefixList := by
  have heq : mkOpenState (s ⟨29, by omega⟩) (s ⟨30, by omega⟩) (s ⟨31, by omega⟩) = s := by
    funext i
    unfold mkOpenState
    split_ifs with h1 h2 h3
    · have hget := congrArg (fun l : Bytes => l[i.val]?) h
      have hlt : i.val < (bytes s).length := by rw [bytes_length]; omega
      have hod : i.val < RawTranscriptFrameBytes.openingDomain.length := by rw [openingDomain_length]; omega
      rw [List.getElem?_take_of_lt h1, List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem hod] at hget
      have hbs : (bytes s)[i.val] = s i := by
        change (List.ofFn s)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) = s i
        rw [List.getElem_ofFn]
      rw [hbs] at hget
      exact (Option.some.inj hget).symm
    · exact congrArg s (Fin.ext h2.symm)
    · exact congrArg s (Fin.ext h3.symm)
    · have h31 : i.val = 31 := by have := i.isLt; omega
      exact congrArg s (Fin.ext h31.symm)
  exact List.mem_flatMap.mpr ⟨s ⟨29, by omega⟩, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨s ⟨30, by omega⟩, List.mem_finRange _,
      List.mem_map.mpr ⟨s ⟨31, by omega⟩, List.mem_finRange _, heq⟩⟩⟩

def domainPrefixList : List State := precommitPrefixList ++ openingPrefixList

theorem domainPrefixList_length : domainPrefixList.length ≤ 16842752 := by
  unfold domainPrefixList
  rw [List.length_append]
  have h1 := precommitPrefixList_length
  have h2 := openingPrefixList_length
  omega

theorem domainPrefixHit_imp_targetHit {O : Type} (v : LView Bytes State O) :
    DomainPrefixHit v → TargetHit domainPrefixList v := by
  rintro (⟨av, hav, hpre⟩ | ⟨av, hav, hop⟩)
  · exact ⟨av, hav, List.mem_append_left _ (mem_precommitPrefixList av.2 hpre)⟩
  · exact ⟨av, hav, List.mem_append_right _ (mem_openingPrefixList av.2 hop)⟩

theorem domainPrefixHit_lazy {O : Type} (p : LProgram Bytes State O) (N : Nat)
    (hN : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p (fun _ => none) (fun v => indicator (DomainPrefixHit v)) ≤
      (N : ℚ) * 16842752 / Fintype.card State := by
  have h1 : lazyMean p (fun _ => none) (fun v => indicator (DomainPrefixHit v)) ≤
      (N : ℚ) * domainPrefixList.length / Fintype.card State := by
    apply targetHit_lazy domainPrefixList p N (fun _ => none)
      (fun v => indicator (DomainPrefixHit v))
    · intro H _; exact hN H
    · intro _ _ h; simp at h
    · intro v
      unfold indicator
      by_cases h : DomainPrefixHit v
      · have ht : ∃ av ∈ v.1, av.2 ∈ domainPrefixList := domainPrefixHit_imp_targetHit v h
        simp [h, ht]
      · simp only [if_neg h]
        split_ifs <;> linarith
  have hlen : (domainPrefixList.length : ℚ) ≤ 16842752 := by
    exact_mod_cast domainPrefixList_length
  have hpos : (0 : ℚ) ≤ Fintype.card State := by positivity
  have hN0 : (0 : ℚ) ≤ N := by positivity
  exact le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hN0) hpos)

/-! ### 2. Statement-indexed `rowsLog_transcriptFrame40` -/

private def TReads40For (x : AspisRR.Public) {R : Type} : LProgram Bytes State R → Prop
  | .done _ => True
  | .ask q next => TranscriptFrame40 x q ∧ ∀ a, TReads40For x (next a)

private theorem treads40For_bind (x : AspisRR.Public) {R S : Type}
    (p : LProgram Bytes State R) (k : R → LProgram Bytes State S)
    (hp : TReads40For x p) (hk : ∀ r, TReads40For x (k r)) : TReads40For x (bind p k) := by
  induction p with
  | done r => exact hk r
  | ask q next ih => exact ⟨hp.1, fun a => ih a (hp.2 a)⟩

private theorem allAsk_eval_for (x : AspisRR.Public) {R : Type} (H : Bytes → State)
    (p : LProgram Bytes State R) (hp : TReads40For x p) :
    ∀ av ∈ (eval H p).1, TranscriptFrame40 x av.1 := by
  induction p with
  | done r => intro av h; simp [eval] at h
  | ask q next ih =>
    intro av h
    simp only [eval, List.mem_cons] at h
    rcases h with rfl | h
    · exact hp.1
    · exact ih (H q) (hp.2 (H q)) av h

private theorem squeeze_tframe40 (x : AspisRR.Public) (s : State) :
    TranscriptFrame40 x (squeezeA SelectedTranscriptParams.params s).toBytes := by
  rw [squeezeA, Addr.toBytes_ofBytes]
  exact Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))

private theorem advance_tframe40 (x : AspisRR.Public) (s : State) :
    TranscriptFrame40 x (advanceA SelectedTranscriptParams.params s).toBytes := by
  rw [advanceA, Addr.toBytes_ofBytes]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))

private theorem absorb_tframe40 (x : AspisRR.Public) (s : State) (row : Nat) (hrow : row < 40)
    (payload : SelectedTranscriptParams.Message) :
    TranscriptFrame40 x (absorbA SelectedTranscriptParams.params s
      (SelectedTranscriptParams.params.lbl row) (SelectedTranscriptParams.params.enc payload)
      (SelectedTranscriptParams.params.encLen payload)).toBytes := by
  rw [← RawTranscriptFrameBytes.absorb_eq]
  exact Or.inr (Or.inl ⟨s, row, payload.val, hrow, rfl⟩)

private theorem query_chain_treads40For (x : AspisRR.Public) {O : Type}
    (out : List State → List State → O) (n : Nat) (s : State) (bs xs : List State) :
    TReads40For x (rename Addr.toBytes (QuerySampler.chain SelectedTranscriptParams.params out n s bs xs).toProgram) := by
  induction n generalizing s bs xs with
  | zero => trivial
  | succ n ih =>
    exact ⟨squeeze_tframe40 x s, fun b => ⟨advance_tframe40 x s, fun x' => ih x' _ _⟩⟩

private theorem sampler_treads40For (row : Nat) (hrow : row < 40)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    TReads40For P.statement (LiteralByteSampler.samp row P m).toProgram := by
  unfold LiteralByteSampler.samp ProgramSamplerMap.map
  rw [ProgramSamplerMap.toProgram_fromProgram]
  unfold LiteralTranscript.samp
  cases row with
  | zero =>
    cases m with
    | initial root word =>
      refine ⟨?_, fun s => ⟨?_, fun a => ⟨squeeze_tframe40 P.statement a, fun _ => ⟨advance_tframe40 P.statement a, fun _ => trivial⟩⟩⟩⟩
      · rw [← RawTranscriptFrameBytes.publicInit_eq]
        exact Or.inl ⟨root, rfl⟩
      · rw [← RawTranscriptFrameBytes.rowZero_eq]
        exact Or.inr (Or.inl ⟨s, 0, [0, 0, 0, 0, 0], by omega, rfl⟩)
    | payload b => exact ⟨squeeze_tframe40 P.statement _, fun _ => trivial⟩
    | c2 b w => exact ⟨squeeze_tframe40 P.statement _, fun _ => trivial⟩
    | second b w => exact ⟨squeeze_tframe40 P.statement _, fun _ => trivial⟩
  | succ row =>
    have payload (b : SelectedTranscriptParams.Message) :
        TReads40For P.statement (rename Addr.toBytes (UnifiedSampler.samp SelectedTranscriptParams.params
          (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (row + 1)
          (LiteralTranscript.erasePrefix P) (.payload b)).toProgram) := by
      simp only [UnifiedSampler.samp]
      split
      · refine ⟨absorb_tframe40 P.statement _ (row + 1) hrow b, fun s => ⟨squeeze_tframe40 P.statement s, fun _ =>
          ⟨advance_tframe40 P.statement s, fun x => ⟨?_, fun _ => trivial⟩⟩⟩⟩
        rw [← RawTranscriptFrameBytes.reseed_eq]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))
      · split
        · exact ⟨absorb_tframe40 P.statement _ (row + 1) hrow b, fun s => query_chain_treads40For P.statement _ 8 s [] []⟩
        · exact ⟨absorb_tframe40 P.statement _ (row + 1) hrow b, fun s => ⟨squeeze_tframe40 P.statement s, fun _ => ⟨advance_tframe40 P.statement s, fun _ => trivial⟩⟩⟩
    cases m with
    | initial root word => exact ⟨squeeze_tframe40 P.statement _, fun _ => trivial⟩
    | payload b => exact payload b
    | c2 b w => exact payload b
    | second b w => exact payload b

private theorem rows_treads40For (D : Decoder) (stored : Bytes) (pf : LiteralByteProtocol.Proof)
    (n row : Nat) (hbound : row + n ≤ 40) (P : LiteralTranscript.Prefix) :
    TReads40For P.statement (AspisR33.rowsR33 (AspisR33.pr D) stored pf n row P) := by
  induction n generalizing row P with
  | zero => trivial
  | succ n ih =>
    exact treads40For_bind P.statement _ _ (sampler_treads40For row (by omega) P _)
      (fun c => ih (row + 1) (by omega) (Prefix.ext P ((AspisR33.pr D).msg stored pf row P) c))

theorem rowsLog_transcriptFrame40 (D : Decoder) (H : Bytes → State) (i : Input) :
    ∀ av ∈ rowsLog D H i, TranscriptFrame40 i.statement av.1 :=
  allAsk_eval_for i.statement H _ (rows_treads40For D i.stored i.proof 40 0 (by omega) ⟨i.statement, []⟩)

/-! ### 3. Provider-local premises (F1, F3, F4) -/

/-- Universal over all oracle-answer sequences of an `HonestCall.Program`, accumulating the
`(query, answer)` pairs observed along the execution path. -/
def AllOutLog {Q A R : Type} (P : List (Q × A) → R → Prop) : HonestCall.Program Q A R → List (Q × A) → Prop
  | .done r, acc => P acc r
  | .ask q next, acc => ∀ a : A, AllOutLog P (next a) ((q, a) :: acc)

/-- Every honest call's statement (`P.publicOf d.family c r` on allowed `(c, r)`) obeys `StmtOK`
(notes item 17). -/
def HonestStatementsOK
    {Secrets Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets Pub Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (StmtOK : Pub → Prop) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ c r, P.allowed c r → StmtOK (P.publicOf d.family c r)

/-- F4 + notes item 17 repair: `DeliveredPatchGrammar` guarded by `i < n` and `StmtOK x`. -/
def DeliveredPatchGrammarOK
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (toIn : Publication → Input) (StmtOK : Pub → Prop) (n : Nat) : Prop :=
  ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (x : Pub), StmtOK x →
    ∀ (m : SimSample) (ss : SimStore) (cc : Seed),
      AllOut (fun w : (HonestCall.Reply Publication × Patch Bytes State) × SimStore =>
        match w.1.1 with
        | some pub => ∀ qa ∈ w.1.2,
            TranscriptFrame40 (toIn pub).statement qa.1 ∨
            HeadShape BindingShape qa.1 ∨
            RootShape qa.1
        | none => True)
        (RP.simulateP.code i c r x m ss cc)

/-- F3 repair: a call whose reply is `none` emits an empty patch. -/
def NoPatchOnFailure
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (StmtOK : Pub → Prop) (n : Nat) : Prop :=
  ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (x : Pub), StmtOK x →
    ∀ (m : SimSample) (ss : SimStore) (cc : Seed),
      AllOut (fun w : (HonestCall.Reply Publication × Patch Bytes State) × SimStore =>
        w.1.1 = none → w.1.2 = [])
        (RP.simulateP.code i c r x m ss cc)

/-- F3 shrunken hidden-read event: a patched read belonging to a WITHHELD (`deliver = false`),
PUBLISHING (`some pub`) call. Excludes delivered failed calls (`deliver = true, reply = none`). -/
def WithheldOnlyPointRead
    {Public Request Publication Q A Ctx : Type}
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ o q owner pub,
    Aux.patchedRead o q owner ∈ auxOf J ∧
    Entry.event (.replyReturned owner (some pub) false) ∈ entries J

/-- F1 repair (part 1): every patch answer emitted by call `i < n` belongs to a coin-only list
`labels i sc cc` of length at most `P`, independent of oracle, statement, store, context, and request. -/
def PatchAnswersCoinOnly
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (n P : Nat) (labels : Nat → Seed → Seed → List State) : Prop :=
  (∀ i < n, ∀ sc cc, (labels i sc cc).length ≤ P) ∧
  ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (x : Pub) (ss : SimStore) (sc cc : Seed),
    AllOut (fun sm : SimSample × SimStore =>
      AllOut (fun w : (HonestCall.Reply Publication × Patch Bytes State) × SimStore =>
        ∀ qa ∈ w.1.2, qa.2 ∈ labels i sc cc)
        (RP.simulateP.code i c r x sm.1 sm.2 cc))
      (RP.simulateP.sampler i c r x ss sc)

/-- Coin-only target list for `n` calls plus fixed `extra` constants: independent of `d.oracle`. -/
def coinTargets {Secrets Seed : Type} (n : Nat) (labels : Nat → Seed → Seed → List State)
    (extra : List State) (d : Draw Secrets Bytes State Seed) : List State :=
  extra ++ (List.finRange n).flatMap (fun i => labels i.val (d.simSamplerCoins i.val) (d.simCodeCoins i.val))

theorem coinTargets_length {Secrets Seed : Type} (n P : Nat)
    (labels : Nat → Seed → Seed → List State)
    (hcap : ∀ i < n, ∀ sc cc, (labels i sc cc).length ≤ P)
    (extra : List State) (d : Draw Secrets Bytes State Seed) :
    (coinTargets n labels extra d).length ≤ extra.length + n * P := by
  have h := AspisRR.BlitzGlue.flatMap_length_cap
    (fun i : Fin n => labels i.val (d.simSamplerCoins i.val) (d.simCodeCoins i.val)) P
    (List.finRange n) (fun i _ => hcap i.val i.isLt _ _)
  simpa only [coinTargets, List.length_append, List.length_finRange] using Nat.add_le_add_left h extra.length

theorem targetHitBound_of_coinOnly {Secrets Seed O : Type}
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (Nr n P : Nat) (labels : Nat → Seed → Seed → List State)
    (hcap : ∀ i < n, ∀ sc cc, (labels i sc cc).length ≤ P)
    (extra : List State)
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr) :
    TargetHitBound law prog (coinTargets n labels extra)
      ((Nr : ℚ) * ((extra.length + n * P : Nat) : ℚ) / Fintype.card State) :=
  targetHitBound_of law prog (coinTargets n labels extra) Nr (extra.length + n * P) hcount
    (fun d => coinTargets_length n P labels hcap extra d)

/-- F1 repair (part 2, pure provider-local): for any publishing call `i < n` with `StmtOK x`,
every non-head, non-start `TranscriptFrame40` patch address `q` whose exact duplex predecessor is
`duplexPred q = some s` has `s` EITHER in `extra ++ labels i sc cc`, OR equal to the answer
received on a read of `semanticStartAddress (toIn pub).statement root` during call `i`. -/
def DeliveredTranscriptPred
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (toIn : Publication → Input) (StmtOK : Pub → Prop) (n : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State) : Prop :=
  ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (x : Pub), StmtOK x →
    ∀ (ss : SimStore) (sc cc : Seed),
      AllOutLog (fun acc1 sm =>
        AllOutLog (fun acc2 w =>
          match w.1.1 with
          | some pub => ∀ qa ∈ w.1.2,
              TranscriptFrame40 (toIn pub).statement qa.1 →
              ¬ HeadShape BindingShape qa.1 →
              ¬ (∃ root, qa.1 = AspisRR.Fixed.semanticStartAddress (toIn pub).statement root) →
              ∀ s, duplexPred qa.1 = some s →
                s ∈ extra ++ labels i sc cc ∨
                ∃ root, (AspisRR.Fixed.semanticStartAddress (toIn pub).statement root, s) ∈ acc2
          | none => True)
          (RP.simulateP.code i c r x sm.1 sm.2 cc) acc1)
        (RP.simulateP.sampler i c r x ss sc) []

/-! ### 4. Journal provenance lemmas -/

section ProvHelpers
variable {Q A : Type}

private theorem findPatch_mem [DecidableEq Q] :
    ∀ (ps : List (Q × A × Nat)) (q : Q) (ans : A) (owner : Nat),
      findPatch ps q = some (ans, owner) → (q, ans, owner) ∈ ps
  | [], _, _, _, h => by simp [findPatch] at h
  | (q', ans', own') :: rest, q, ans, owner, h => by
    simp only [findPatch] at h
    split_ifs at h with heq
    · cases h; subst heq; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (findPatch_mem rest q ans owner h)

private theorem plift_patches_eq [DecidableEq Q] {Public Request Publication Ctx R : Type}
    (H : Q → A) (o : Origin) (p : HonestCall.Program Q A R) :
    ∀ s : OracleState Q A,
      ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o p).runFrom H s).final.patches = s.patches := by
  induction p with
  | done r => intro s; rfl
  | ask q next ih => intro s; exact ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }

private theorem plift_allOutLog [DecidableEq Q] {Public Request Publication Ctx R : Type}
    (H : Q → A) (o : Origin) (P : List (Q × A) → R → Prop) (p : HonestCall.Program Q A R) :
    ∀ (acc : List (Q × A)) (s : OracleState Q A),
      AllOutLog P p acc →
      let z := (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o p).runFrom H s
      ∃ acc', P acc' z.result ∧
        ∀ qa ∈ acc', qa ∈ acc ∨ qa ∈ pfTable (marked z.journal) ∨
          ∃ owner', (qa.1, qa.2, owner') ∈ s.patches := by
  induction p with
  | done r =>
    intro acc s h
    exact ⟨acc, h, fun qa hqa => Or.inl hqa⟩
  | ask q next ih =>
    intro acc s h
    let a := effective s.patches H q
    let s1 : OracleState Q A := { s with reads := (q, o) :: s.reads }
    obtain ⟨acc', hP, hmem⟩ := ih a ((q, a) :: acc) s1 (h a)
    refine ⟨acc', hP, ?_⟩
    intro qa hqa
    rcases hmem qa hqa with hacc | hraw | hpat
    · simp only [List.mem_cons] at hacc
      rcases hacc with rfl | hacc'
      · cases hfp : findPatch s.patches q with
        | none =>
          right; left
          have ha : a = H q := by simp [a, effective, hfp]
          have hmark : marked ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
              o (.ask q next)).runFrom H s).journal =
              (.read o q a, none) :: marked ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
              o (next a)).runFrom H s1).journal := by
            simp only [plift, embed, lift, PTrace.runFrom, hfp, List.nil_append]
            show (Entry.read o q a, hitOwner _) :: _ = _
            rw [hitOwner_runFrom]
          rw [hmark, pfTable_cons_none]
          exact List.mem_cons_self ..
        | some pair =>
          right; right
          have ha : a = pair.1 := by simp [a, effective, hfp]
          exact ⟨pair.2, ha ▸ findPatch_mem s.patches q pair.1 pair.2 hfp⟩
      · exact Or.inl hacc'
    · right; left
      cases hfp : findPatch s.patches q with
      | none =>
        have hmark : marked ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
            o (.ask q next)).runFrom H s).journal =
            (.read o q a, none) :: marked ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
            o (next a)).runFrom H s1).journal := by
          simp only [plift, embed, lift, PTrace.runFrom, hfp, List.nil_append]
          show (Entry.read o q a, hitOwner _) :: _ = _
          rw [hitOwner_runFrom]
        rw [hmark, pfTable_cons_none]
        exact List.mem_cons_of_mem _ hraw
      | some pair =>
        have hmark : marked ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
            o (.ask q next)).runFrom H s).journal =
            (.read o q a, some pair.2) :: marked ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
            o (next a)).runFrom H s1).journal := by
          simp only [plift, embed, lift, PTrace.runFrom, hfp, List.cons_append, List.nil_append]
          rfl
        rw [hmark, pfTable_cons_some]
        exact hraw
    · exact Or.inr (Or.inr hpat)

private theorem install_patches_inv [DecidableEq Q] (owner : Nat) (p : Patch Q A) (s : OracleState Q A)
    (T : List A) (hs : ∀ q a k, (q, a, k) ∈ s.patches → a ∈ T)
    (hp : ∀ qa ∈ p, qa.2 ∈ T) :
    ∀ q a k, (q, a, k) ∈ (install owner p s).1.patches → a ∈ T := by
  induction p generalizing s with
  | nil => exact hs
  | cons qa rest ih =>
    simp only [install]
    apply ih
    · cases classify s qa.1 with
      | installed =>
        intro q a k hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with h | h
        · cases h; exact hp qa (List.mem_cons_self ..)
        · exact hs q a k h
      | readBefore _ => exact hs
      | patchedBefore _ => exact hs
    · intro x hx; exact hp x (List.mem_cons_of_mem _ hx)

private theorem install_mem_of_installed [DecidableEq Q] (owner : Nat) (p : Patch Q A) (s : OracleState Q A)
    (k : Nat) (q : Q) (a : A) (out : PatchOutcome)
    (h : Aux.patch k q a out ∈ (install owner p s).2) :
    k = owner ∧ (q, a) ∈ p := by
  induction p generalizing s with
  | nil => simp [install] at h
  | cons qa rest ih =>
    simp only [install, List.mem_cons] at h
    rcases h with h1 | h2
    · injection h1 with hk hq ha _
      subst hk; subst hq; subst ha
      exact ⟨rfl, List.mem_cons_self ..⟩
    · obtain ⟨hk, hm⟩ := ih _ h2
      exact ⟨hk, List.mem_cons_of_mem _ hm⟩

private theorem install_patches_mem_or [DecidableEq Q] (owner : Nat) (p : Patch Q A) (s : OracleState Q A)
    (q : Q) (a : A) (k : Nat) (h : (q, a, k) ∈ (install owner p s).1.patches) :
    (q, a, k) ∈ s.patches ∨ Aux.patch k q a .installed ∈ (install owner p s).2 := by
  induction p generalizing s with
  | nil => exact Or.inl h
  | cons qa rest ih =>
    simp only [install] at h ⊢
    rcases ih _ h with h1 | h2
    · cases hc : classify s qa.1 with
      | installed =>
        rw [hc] at h1
        simp only [List.mem_cons] at h1
        rcases h1 with h1 | h1
        · cases h1
          exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h1
      | readBefore _ => rw [hc] at h1; exact Or.inl h1
      | patchedBefore _ => rw [hc] at h1; exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- Every `Aux.patchedRead o q owner` in a trace run from `OracleState.empty` is preceded in the
journal by `Aux.patch owner q a .installed`. -/
theorem runFrom_patchedRead_after_install [DecidableEq Q] {Public Request Publication Ctx R : Type}
    (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) (o : Origin) (q : Q) (owner : Nat),
      Aux.patchedRead o q owner ∈ auxOf (T.runFrom H s).journal →
      (∃ a, (q, a, owner) ∈ s.patches) ∨
      ∃ pre1 pre2 a,
        (T.runFrom H s).journal = pre1 ++ .inr (.patch owner q a .installed) :: pre2 ∧
        Aux.patchedRead o q owner ∈ auxOf pre2 := by
  induction T with
  | done r =>
    intro s o q owner h
    simp [PTrace.runFrom, auxOf] at h
  | mark e next ih =>
    intro s o q owner h
    simp only [PTrace.runFrom, auxOf] at h ⊢
    rcases ih s o q owner h with h1 | ⟨pre1, pre2, a, hj, hm⟩
    · exact Or.inl h1
    · exact Or.inr ⟨.inl (.event e) :: pre1, pre2, a, by rw [hj]; rfl, hm⟩
  | read o' q' next ih =>
    intro s o q owner h
    dsimp only [PTrace.runFrom] at h ⊢
    cases hfp : findPatch s.patches q' with
    | none =>
      rw [hfp] at h
      simp only [auxOf, List.nil_append] at h ⊢
      rcases ih (effective s.patches H q') { s with reads := (q', o') :: s.reads } o q owner h with
        h1 | ⟨pre1, pre2, a, hj, hm⟩
      · exact Or.inl h1
      · exact Or.inr ⟨.inl (.read o' q' (effective s.patches H q')) :: pre1, pre2, a, by rw [hj]; rfl, hm⟩
    | some pair =>
      rw [hfp] at h
      simp only [auxOf, List.cons_append, List.nil_append, List.mem_cons] at h ⊢
      rcases h with h1 | h2
      · injection h1 with _ hq hown
        subst hq; subst hown
        exact Or.inl ⟨pair.1, findPatch_mem s.patches _ pair.1 pair.2 hfp⟩
      · rcases ih (effective s.patches H q') { s with reads := (q', o') :: s.reads } o q owner h2 with
          h1 | ⟨pre1, pre2, a, hj, hm⟩
        · exact Or.inl h1
        · exact Or.inr ⟨.inl (.read o' q' (effective s.patches H q')) :: .inr (.patchedRead o' q' pair.2) :: pre1,
            pre2, a, by rw [hj]; rfl, hm⟩
  | program own' p next ih =>
    intro s o q owner h
    dsimp only [PTrace.runFrom] at h ⊢
    have hno : Aux.patchedRead o q owner ∉ (install own' p s).2 := by
      intro hmem
      have : ∀ (l : Patch Q A) (s0 : OracleState Q A), Aux.patchedRead o q owner ∉ (install own' l s0).2 := by
        intro l
        induction l with
        | nil => intro s0; simp [install]
        | cons qa rest ihl =>
          intro s0 hm
          simp only [install, List.mem_cons] at hm
          rcases hm with hm | hm
          · cases hm
          · exact ihl _ hm
      exact this p s hmem
    have auxOf_app : ∀ (j1 j2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)),
        auxOf (j1 ++ j2) = auxOf j1 ++ auxOf j2 := by
      intro j1 j2; induction j1 with
      | nil => rfl
      | cons x xs iha => cases x <;> simp [auxOf, iha]
    have auxOf_inr : ∀ (l : List (Aux Q A)),
        auxOf (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
          (l.map Sum.inr) = l := by
      intro l; induction l with
      | nil => rfl
      | cons x xs iha => simp [auxOf, iha]
    rw [auxOf_app, auxOf_inr, List.mem_append] at h
    rcases h with h1 | h2
    · exact (hno h1).elim
    · rcases ih (install own' p s).1 o q owner h2 with ⟨a, hpat⟩ | ⟨pre1, pre2, a, hj, hm⟩
      · rcases install_patches_mem_or own' p s q a owner hpat with hOld | hNew
        · exact Or.inl ⟨a, hOld⟩
        · obtain ⟨l1, l2, hl⟩ := List.append_of_mem hNew
          refine Or.inr ⟨l1.map Sum.inr, l2.map Sum.inr ++ (next.runFrom H (install own' p s).1).journal, a, ?_, ?_⟩
          · rw [hl, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
          · rw [auxOf_app, List.mem_append]
            exact Or.inr h2
      · exact Or.inr ⟨(install own' p s).2.map Sum.inr ++ pre1, pre2, a,
          by rw [hj, List.append_assoc], hm⟩

/-- Split of a list `l1 ++ l2 = pre1 ++ x :: pre2` where `x ∉ l1` implies `l1` is a prefix of `pre1`. -/
private theorem prefix_of_split_not_mem {α : Type} (l1 l2 pre1 pre2 : List α) (x : α)
    (heq : l1 ++ l2 = pre1 ++ x :: pre2) (hnot : x ∉ l1) :
    ∃ mid, pre1 = l1 ++ mid ∧ l2 = mid ++ x :: pre2 := by
  induction l1 generalizing pre1 with
  | nil => exact ⟨pre1, rfl, heq⟩
  | cons y ys ih =>
    cases pre1 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact (hnot (heq.1 ▸ List.mem_cons_self ..)).elim
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨mid, hm1, hm2⟩ := ih zs hrest (fun h => hnot (List.mem_cons_of_mem _ h))
      exact ⟨mid, by rw [hm1]; rfl, hm2⟩

/-- Symmetric split: if `x ∉ l2`, then `pre1 ++ [x]` is a prefix of `l1`. -/
private theorem split_in_left_of_not_mem_right {α : Type} (l1 l2 pre1 pre2 : List α) (x : α)
    (heq : l1 ++ l2 = pre1 ++ x :: pre2) (hnot : x ∉ l2) :
    ∃ mid, l1 = pre1 ++ x :: mid ∧ pre2 = mid ++ l2 := by
  induction pre1 generalizing l1 with
  | nil =>
    cases l1 with
    | nil =>
      simp only [List.nil_append] at heq
      exact (hnot (heq ▸ List.mem_cons_self ..)).elim
    | cons y ys =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact ⟨ys, by rw [heq.1]; rfl, heq.2.symm⟩
  | cons z zs ih =>
    cases l1 with
    | nil =>
      simp only [List.nil_append] at heq
      exact (hnot (heq ▸ List.mem_append_right _ (List.mem_cons_self ..))).elim
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨mid, hm1, hm2⟩ := ih ys hrest
      exact ⟨mid, by rw [hm1]; rfl, hm2⟩

private theorem auxOf_append_local {Public Request Publication Q A Ctx : Type}
    (j1 j2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    auxOf (j1 ++ j2) = auxOf j1 ++ auxOf j2 := by
  induction j1 with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [auxOf, ih]

private theorem auxOf_map_inr_local {Public Request Publication Q A Ctx : Type}
    (l : List (Aux Q A)) :
    auxOf (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (l.map Sum.inr) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [auxOf, ih]

private theorem entries_append_fixB {Public Request Publication Q A Ctx : Type}
    (j1 j2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    entries (j1 ++ j2) = entries j1 ++ entries j2 := by
  induction j1 with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [entries, ih]

private theorem entries_map_inr_fixB {Public Request Publication Q A Ctx : Type}
    (l : List (Aux Q A)) :
    entries (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (l.map Sum.inr) = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [entries, ih]

private theorem embed_patches_eq [DecidableEq Q] {Public Request Publication Ctx R : Type}
    (H : Q → A) (T : Trace Public Request Publication Q A Ctx R) :
    ∀ s : OracleState Q A, ((embed T).runFrom H s).final.patches = s.patches := by
  induction T with
  | done r => intro s; rfl
  | read o q next ih => intro s; exact ih _ { s with reads := (q, o) :: s.reads }
  | mark e next ih => intro s; exact ih s

private theorem embed_no_patch_fixB [DecidableEq Q] {Public Request Publication Ctx R : Type}
    (H : Q → A) (T : Trace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) k q a out,
      Aux.patch k q a out ∉ auxOf ((embed T).runFrom H s).journal := by
  induction T with
  | done r => intro s k q a out h; simp [embed, PTrace.runFrom, auxOf] at h
  | mark e next ih => intro s k q a out h; exact ih s k q a out h
  | read o q' next ih =>
    intro s k q a out h
    dsimp only [embed, PTrace.runFrom] at h
    cases hfp : findPatch s.patches q' with
    | none =>
      rw [hfp] at h; simp only [auxOf, List.nil_append] at h
      exact ih _ _ k q a out h
    | some pair =>
      rw [hfp] at h; simp only [auxOf, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih _ _ k q a out h2

private theorem plift_no_reply_fixB [DecidableEq Q] {Public Request Publication Ctx R : Type}
    (H : Q → A) (o : Origin) (p : HonestCall.Program Q A R) :
    ∀ (s : OracleState Q A) k rep del,
      Entry.event (.replyReturned k rep del) ∉
        entries ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
          o p).runFrom H s).journal := by
  induction p with
  | done r => intro s k rep del h; simp [plift, embed, lift, PTrace.runFrom, entries] at h
  | ask q next ih =>
    intro s k rep del h
    dsimp only [plift, embed, lift, PTrace.runFrom] at h
    cases hfp : findPatch s.patches q with
    | none =>
      rw [hfp] at h
      simp only [entries, List.nil_append, List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih _ _ k rep del h2
    | some pair =>
      rw [hfp] at h
      simp only [entries, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih _ _ k rep del h2

private theorem external_no_reply_fixB [DecidableEq Q]
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (o : Origin) (p : HonestCall.Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A) k rep del,
      Entry.event (.replyReturned k rep del) ∉
        entries ((embed (external P o p st ss)).runFrom H s).journal := by
  induction p with
  | done r => intro st ss s k rep del h; simp [external, embed, PTrace.runFrom, entries] at h
  | ask q next ih =>
    intro st ss s k rep del h
    dsimp only [external, embed, PTrace.runFrom] at h
    cases hfp : findPatch s.patches q with
    | none =>
      rw [hfp] at h
      simp only [entries, List.nil_append, List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih _ _ _ _ k rep del h2
    | some pair =>
      rw [hfp] at h
      simp only [entries, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih _ _ _ _ k rep del h2

private theorem plift_allOut_fixB [DecidableEq Q] {Public Request Publication Ctx R : Type}
    (H : Q → A) (o : Origin) (P : R → Prop) (p : HonestCall.Program Q A R)
    (hp : AllOut P p) :
    ∀ s : OracleState Q A,
      P ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o p).runFrom H s).result := by
  induction p with
  | done r => intro s; exact hp
  | ask q next ih => intro s; exact ih _ (hp _) _

end ProvHelpers

/-- Unified call-level properties of `simPhaseCall` under the FixB provider premises. -/
private theorem simPhaseCall_fixB_props
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (toIn : Publication → Input) (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (hgram : DeliveredPatchGrammarOK RP toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RP StmtOK n)
    (hCoin : PatchAnswersCoinOnly RP n P labels)
    (hPred : DeliveredTranscriptPred RP toIn StmtOK n labels extra)
    (H : Bytes → State) (d : Draw Secrets Bytes State Seed)
    (i : Nat) (hi : i < n) (c : Ctx) (r : Request) (x : Pub) (hx : StmtOK x)
    (ss : SimStore) (s : OracleState Bytes State)
    (hsT : ∀ q a k, (q, a, k) ∈ s.patches → a ∈ coinTargets n labels extra d) :
    let J := (simPhaseCall RP i c r x ss (d.simSamplerCoins i) (d.simCodeCoins i)).runFrom H s
    (∀ k rep del, Entry.event (.replyReturned k rep del) ∉ entries J.journal) ∧
    (∀ q a k, (q, a, k) ∈ J.final.patches → a ∈ coinTargets n labels extra d) ∧
    (∀ k q a out, Aux.patch k q a out ∈ auxOf J.journal →
      k = i ∧
      (∃ pub, J.result.1 = some pub ∧
        (TranscriptFrame40 (toIn pub).statement q ∨ HeadShape BindingShape q ∨ RootShape q))) ∧
    (∀ pre1 pre2 k q a pub s0,
      J.journal = pre1 ++ .inr (.patch k q a .installed) :: pre2 →
      J.result.1 = some pub →
      TranscriptFrame40 (toIn pub).statement q →
      ¬ HeadShape BindingShape q →
      ¬ (∃ root, q = AspisRR.Fixed.semanticStartAddress (toIn pub).statement root) →
      duplexPred q = some s0 →
      s0 ∈ coinTargets n labels extra d ∨
      ∃ root, (AspisRR.Fixed.semanticStartAddress (toIn pub).statement root, s0) ∈ pfTable (marked pre1)) := by
  let sc := d.simSamplerCoins i
  let cc := d.simCodeCoins i
  dsimp only [simPhaseCall, PTrace.runFrom]
  rw [runFrom_bind]
  set a1 := (plift (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s
  dsimp only [PTrace.runFrom]
  rw [runFrom_bind]
  set a2 := (plift (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator i .code) (RP.simulateP.code i c r x a1.result.1 a1.result.2 cc)).runFrom H a1.final
  dsimp only [PTrace.runFrom]
  have hp1 : a1.final.patches = s.patches := plift_patches_eq H (.simulator i .sampler) _ s
  have hp2 : a2.final.patches = s.patches := by
    rw [plift_patches_eq H (.simulator i .code) _ a1.final, hp1]
  have hsubLab : ∀ a, a ∈ labels i sc cc → a ∈ coinTargets n labels extra d := by
    intro a ha
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨i, hi⟩, List.mem_finRange _, ha⟩)
  have hcoin1 := plift_allOut_fixB (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    H (.simulator i .sampler) _ _ (hCoin.2 i hi c r x ss sc cc) s
  have hcoin2 := plift_allOut_fixB (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    H (.simulator i .code) _ _ hcoin1 a1.final
  have hgram2 := plift_allOut_fixB (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    H (.simulator i .code) _ _ (hgram i hi c r x hx a1.result.1 a1.result.2 cc) a1.final
  have hnf2 := plift_allOut_fixB (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    H (.simulator i .code) _ _ (hNoFail i hi c r x hx a1.result.1 a1.result.2 cc) a1.final
  obtain ⟨acc1, hpred1, hmem1⟩ :=
    plift_allOutLog (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      H (.simulator i .sampler) _ _ [] s (hPred i hi c r x hx ss sc cc)
  obtain ⟨acc2, hpred2, hmem2⟩ :=
    plift_allOutLog (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      H (.simulator i .code) _ _ acc1 a1.final hpred1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k rep del h
    simp only [entries, entries_append_fixB, entries_map_inr_fixB, List.mem_cons, List.mem_append,
      List.append_nil] at h
    rcases h with h | h | h | h
    · cases h
    · exact plift_no_reply_fixB H _ _ s k rep del h
    · cases h
    · exact plift_no_reply_fixB H _ _ a1.final k rep del h
  · intro q a k hmem
    exact install_patches_inv i a2.result.1.2 a2.final (coinTargets n labels extra d)
      (by rw [hp2]; exact hsT) (fun qa hqa => hsubLab qa.2 (hcoin2 qa hqa)) q a k hmem
  · intro k q a out h
    simp only [auxOf, auxOf_append_local, auxOf_map_inr_local, List.mem_append, List.append_nil] at h
    rcases h with h | h | h
    · exact (embed_no_patch_fixB H _ s k q a out h).elim
    · exact (embed_no_patch_fixB H _ a1.final k q a out h).elim
    · obtain ⟨rfl, hqa⟩ := install_mem_of_installed i a2.result.1.2 a2.final k q a out h
      cases hrep : a2.result.1.1 with
      | none =>
        have hempty := hnf2 hrep
        rw [hempty] at hqa
        simp at hqa
      | some pub =>
        rw [hrep] at hgram2
        exact ⟨rfl, ⟨pub, rfl, hgram2 (q, a) hqa⟩⟩
  · intro pre1 pre2 k q a pub s0 hsplit hrep hf40 hnh hns hdp
    let pref := .inl (.event (.samplerStarts i)) :: a1.journal ++
      (.inl (.event (.codeStarts i)) :: a2.journal)
    have hfull : pref ++ ((install i a2.result.1.2 a2.final).2.map Sum.inr) =
        pre1 ++ .inr (.patch k q a .installed) :: pre2 := by
      simpa only [pref, List.cons_append, List.append_assoc, List.append_nil] using hsplit
    have hnotPref : Sum.inr (.patch k q a .installed) ∉ pref := by
      intro hm
      have haux : Aux.patch k q a .installed ∈ auxOf pref := by
        have hmem_aux : ∀ (l : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State))
            (x : Aux Bytes State), Sum.inr x ∈ l → x ∈ auxOf l := by
          intro l x hx'
          induction l with
          | nil => simp at hx'
          | cons y ys ihl =>
            simp only [List.mem_cons] at hx'
            rcases hx' with rfl | hx'
            · simp [auxOf]
            · cases y <;> simp [auxOf, ihl hx']
        exact hmem_aux pref _ hm
      simp only [pref, auxOf, auxOf_append_local, List.mem_append] at haux
      rcases haux with h1 | h2
      · exact embed_no_patch_fixB H _ s k q a .installed h1
      · exact embed_no_patch_fixB H _ a1.final k q a .installed h2
    obtain ⟨mid, hpre1, hinstSplit⟩ := prefix_of_split_not_mem pref _ pre1 pre2 _ hfull hnotPref
    have hmemInst : Aux.patch k q a .installed ∈ (install i a2.result.1.2 a2.final).2 := by
      have hm1 : (Sum.inr (.patch k q a .installed) : Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State) ∈
          (install i a2.result.1.2 a2.final).2.map Sum.inr := by
        rw [hinstSplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hm1
      cases hyEq; exact hy
    obtain ⟨_, hqa⟩ := install_mem_of_installed i a2.result.1.2 a2.final k q a .installed hmemInst
    rw [hrep] at hpred2
    rcases hpred2 (q, a) hqa hf40 hnh hns s0 hdp with hlab | ⟨root, hacc2⟩
    · left
      simp only [List.mem_append] at hlab
      rcases hlab with hextra | hli
      · exact List.mem_append_left _ hextra
      · exact hsubLab s0 hli
    · have hmidHit : hitOwner mid = none := by
        cases hmid : mid with
        | nil => rfl
        | cons x xs =>
          have hm : x ∈ (install i a2.result.1.2 a2.final).2.map Sum.inr := by
            rw [hinstSplit, hmid]; exact List.mem_cons_self ..
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
          have hpat : ∃ k' q' a' out', y = Aux.patch k' q' a' out' := by
            have : ∀ (l : Patch Bytes State) (s0 : OracleState Bytes State),
                ∀ y ∈ (install i l s0).2, ∃ k' q' a' out', y = Aux.patch k' q' a' out' := by
              intro l
              induction l with
              | nil => intro s0 y hy; simp [install] at hy
              | cons qa rest ihl =>
                intro s0 y hy
                simp only [install, List.mem_cons] at hy
                rcases hy with rfl | hy
                · exact ⟨i, qa.1, qa.2, classify s0 qa.1, rfl⟩
                · exact ihl _ y hy
            exact this a2.result.1.2 a2.final y hy
          obtain ⟨k', q', a', out', rfl⟩ := hpat
          rfl
      have hmarkPre1 : marked pre1 =
          ((Entry.event (.samplerStarts i), none) :: marked a1.journal) ++
          ((Entry.event (.codeStarts i), none) :: marked a2.journal) ++ marked mid := by
        rw [hpre1, marked_append pref mid hmidHit]
        congr 1
        simp only [pref, List.cons_append]
        show (Entry.event (.samplerStarts i), hitOwner (a1.journal ++ (.inl (.event (.codeStarts i)) :: a2.journal))) ::
          marked (a1.journal ++ (.inl (.event (.codeStarts i)) :: a2.journal)) = _
        rw [hitOwner_append _ _ rfl, hitOwner_runFrom, marked_append_inl]
        congr 1
        congr 1
        show (Entry.event (.codeStarts i), hitOwner a2.journal) :: marked a2.journal = _
        rw [hitOwner_runFrom]
      have hpf1 : ∀ z ∈ pfTable (marked a1.journal), z ∈ pfTable (marked pre1) := by
        intro z hz
        rw [hmarkPre1, pfTable_append, pfTable_append]
        exact List.mem_append_left _ (List.mem_append_left _ (by rw [pfTable_cons_event]; exact hz))
      have hpf2 : ∀ z ∈ pfTable (marked a2.journal), z ∈ pfTable (marked pre1) := by
        intro z hz
        rw [hmarkPre1, pfTable_append, pfTable_append]
        exact List.mem_append_left _ (List.mem_append_right _ (by rw [pfTable_cons_event]; exact hz))
      rcases hmem2 _ hacc2 with hacc1 | hraw2 | hpat2
      · rcases hmem1 _ hacc1 with hnil | hraw1 | hpat1
        · simp at hnil
        · exact Or.inr ⟨root, hpf1 _ hraw1⟩
        · obtain ⟨own', hown'⟩ := hpat1
          exact Or.inl (hsT _ s0 own' hown')
      · exact Or.inr ⟨root, hpf2 _ hraw2⟩
      · obtain ⟨own', hown'⟩ := hpat2
        rw [hp1] at hown'
        exact Or.inl (hsT _ s0 own' hown')

/-- Unified campaign induction proving all FixB invariants on `pscheduled` in one pass. -/
private theorem pscheduled_fixB_invariants
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed)
    (toIn : Publication → Input) (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (hgram : DeliveredPatchGrammarOK RP toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RP StmtOK n)
    (hCoin : PatchAnswersCoinOnly RP n P labels)
    (hPred : DeliveredTranscriptPred RP toIn StmtOK n labels extra)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (hStmtD : ∀ c r, RP.base.allowed c r → StmtOK (RP.base.publicOf d.family c r))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) :
    ∀ c st ss i j o s,
      CallsOK (fun m => m < n) C i →
      (∀ q a k, (q, a, k) ∈ s.patches → a ∈ coinTargets n labels extra d) →
      let J := (pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s
      (∀ k rep del, Entry.event (.replyReturned k rep del) ∈ entries J.journal → i ≤ k) ∧
      (∀ k q a out, Aux.patch k q a out ∈ auxOf J.journal → i ≤ k) ∧
      (∀ k q a out, Aux.patch k q a out ∈ auxOf J.journal →
        ∃ pub del, Entry.event (.replyReturned k (some pub) del) ∈ entries J.journal) ∧
      (∀ k pub q a out,
        Entry.event (.replyReturned k (some pub) true) ∈ entries J.journal →
        Aux.patch k q a out ∈ auxOf J.journal →
        TranscriptFrame40 (toIn pub).statement q ∨ HeadShape BindingShape q ∨ RootShape q) ∧
      (∀ pre1 pre2 k q a pub s0,
        J.journal = pre1 ++ .inr (.patch k q a .installed) :: pre2 →
        Entry.event (.replyReturned k (some pub) true) ∈ entries J.journal →
        TranscriptFrame40 (toIn pub).statement q →
        ¬ HeadShape BindingShape q →
        ¬ (∃ root, q = AspisRR.Fixed.semanticStartAddress (toIn pub).statement root) →
        duplexPred q = some s0 →
        s0 ∈ coinTargets n labels extra d ∨
        ∃ root, (AspisRR.Fixed.semanticStartAddress (toIn pub).statement root, s0) ∈ pfTable (marked pre1)) := by
  induction C with
  | stop b =>
    intro c st ss i j o s _ _
    refine ⟨fun _ _ _ h => by simp [pscheduled, PTrace.runFrom, entries] at h,
      fun _ _ _ _ h => by simp [pscheduled, PTrace.runFrom, auxOf] at h,
      fun _ _ _ _ h => by simp [pscheduled, PTrace.runFrom, auxOf] at h,
      fun _ _ _ _ _ h _ => by simp [pscheduled, PTrace.runFrom, entries] at h,
      fun pre1 _ _ _ _ _ _ h _ _ _ _ _ => by simp [pscheduled, PTrace.runFrom] at h⟩
  | ask q next ih =>
    intro c st ss i j o s hok hsT
    dsimp only [pscheduled, PTrace.runFrom]
    have hih := ih (effective s.patches H q) c
      (RP.base.observeRead q (effective s.patches H q) st)
      (RP.base.simObserveRead q (effective s.patches H q) ss)
      i j o { s with reads := (q, .requester) :: s.reads } (hok (effective s.patches H q)) hsT
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k rep del h
      simp only [entries, entries_append_fixB, List.mem_cons, List.mem_append] at h
      rcases h with h | hhit | htail
      · cases h
      · split at hhit <;> simp [entries] at hhit
      · exact hih.1 k rep del htail
    · intro k q' a out h
      simp only [auxOf, auxOf_append_local, List.mem_append] at h
      rcases h with hhit | htail
      · split at hhit <;> simp [auxOf] at hhit
      · exact hih.2.1 k q' a out htail
    · intro k q' a out h
      simp only [auxOf, auxOf_append_local, List.mem_append] at h
      rcases h with hhit | htail
      · split at hhit <;> simp [auxOf] at hhit
      · obtain ⟨pub, del, hrep⟩ := hih.2.2.1 k q' a out htail
        refine ⟨pub, del, ?_⟩
        simp only [entries, entries_append_fixB, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr hrep)
    · intro k pub q' a out hrep hpat
      simp only [entries, entries_append_fixB, List.mem_cons, List.mem_append] at hrep
      simp only [auxOf, auxOf_append_local, List.mem_append] at hpat
      rcases hrep with h | hhit | hrep
      · cases h
      · split at hhit <;> simp [entries] at hhit
      · rcases hpat with hhit | hpat
        · split at hhit <;> simp [auxOf] at hhit
        · exact hih.2.2.2.1 k pub q' a out hrep hpat
    · intro pre1 pre2 k q' a pub s0 hsplit hrep hf40 hnh hns hdp
      simp only [entries, entries_append_fixB, List.mem_cons, List.mem_append] at hrep
      rcases hrep with h | hhit | hrep
      · cases h
      · split at hhit <;> simp [entries] at hhit
      · split at hsplit
        · rename_i p hfp
          simp only [List.cons_append, List.nil_append] at hsplit
          let hd : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State) :=
            [.inl (.read .requester q (effective s.patches H q)), .inr (.patchedRead .requester q p.2)]
          have hfull : hd ++ _ = pre1 ++ .inr (.patch k q' a .installed) :: pre2 := hsplit
          have hnotHd : Sum.inr (.patch k q' a .installed) ∉ hd := by simp [hd]
          obtain ⟨mid, hpre1, hzSplit⟩ := prefix_of_split_not_mem hd _ pre1 pre2 _ hfull hnotHd
          rcases hih.2.2.2.2 mid pre2 k q' a pub s0 hzSplit hrep hf40 hnh hns hdp with h1 | ⟨root, h2⟩
          · exact Or.inl h1
          · right; refine ⟨root, ?_⟩
            have hhitMid : hitOwner mid = none := by
              have h1 : hitOwner (mid ++ .inr (.patch k q' a .installed) :: pre2) = none := by
                rw [← hzSplit]; exact hitOwner_runFrom H _ _
              rwa [hitOwner_append mid (.inr (.patch k q' a .installed) :: pre2) rfl] at h1
            rw [hpre1, marked_append hd mid hhitMid, pfTable_append]
            exact List.mem_append_right _ h2
        · rename_i hfp
          simp only [List.nil_append] at hsplit
          let hd : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State) :=
            [.inl (.read .requester q (effective s.patches H q))]
          have hfull : hd ++ _ = pre1 ++ .inr (.patch k q' a .installed) :: pre2 := hsplit
          have hnotHd : Sum.inr (.patch k q' a .installed) ∉ hd := by simp [hd]
          obtain ⟨mid, hpre1, hzSplit⟩ := prefix_of_split_not_mem hd _ pre1 pre2 _ hfull hnotHd
          rcases hih.2.2.2.2 mid pre2 k q' a pub s0 hzSplit hrep hf40 hnh hns hdp with h1 | ⟨root, h2⟩
          · exact Or.inl h1
          · right; refine ⟨root, ?_⟩
            have hhitMid : hitOwner mid = none := by
              have h1 : hitOwner (mid ++ .inr (.patch k q' a .installed) :: pre2) = none := by
                rw [← hzSplit]; exact hitOwner_runFrom H _ _
              rwa [hitOwner_append mid (.inr (.patch k q' a .installed) :: pre2) rfl] at h1
            rw [hpre1, marked_append hd mid hhitMid, pfTable_append]
            exact List.mem_append_right _ h2
  | advance proposed next ih =>
    intro c st ss i j o s hok hsT
    dsimp only [pscheduled, PTrace.runFrom]
    have hih := ih (E.contextStep c proposed) st ss i j o s hok hsT
    set z := (pscheduled RP E (fun _ => .simulated) d next (E.contextStep c proposed) st ss i j o).runFrom H s
    refine ⟨?_, hih.2.1, ?_, ?_, ?_⟩
    · intro k rep del h
      simp only [entries, List.mem_cons] at h
      rcases h with h | h; · cases h
      · exact hih.1 k rep del h
    · intro k q a out h
      obtain ⟨pub, del, hrep⟩ := hih.2.2.1 k q a out h
      exact ⟨pub, del, List.mem_cons_of_mem _ hrep⟩
    · intro k pub q a out hrep hpat
      simp only [entries, List.mem_cons] at hrep
      rcases hrep with h | hrep; · cases h
      · exact hih.2.2.2.1 k pub q a out hrep hpat
    · intro pre1 pre2 k q a pub s0 hsplit hrep hf40 hnh hns hdp
      simp only [entries, List.mem_cons] at hrep
      rcases hrep with h | hrep; · cases h
      · cases pre1 with
        | nil => cases hsplit
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, hzSplit⟩ := hsplit
          rcases hih.2.2.2.2 ys pre2 k q a pub s0 hzSplit hrep hf40 hnh hns hdp with h1 | ⟨root, h2⟩
          · exact Or.inl h1
          · right; refine ⟨root, ?_⟩
            show _ ∈ pfTable ((.event (.contextChanged (E.contextStep c proposed)), hitOwner ys) :: marked ys)
            rw [pfTable_cons_event]; exact h2
  | prove x w next ih =>
    intro c st ss i j o s hok hsT
    dsimp only [pscheduled]
    rw [runFrom_bind]
    set z0 := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
       then E.ownProve c x w (d.ownCoins o) else .done none) st ss)).runFrom H s
    dsimp only [PTrace.runFrom]
    have hp0 : z0.final.patches = s.patches := embed_patches_eq H _ s
    have hih := ih z0.result.1 c z0.result.2.1 z0.result.2.2 i j (o + 1) z0.final (hok z0.result.1) (by rw [hp0]; exact hsT)
    set z := (pscheduled RP E (fun _ => .simulated) d (next z0.result.1) c z0.result.2.1 z0.result.2.2 i j (o + 1)).runFrom H z0.final
    have hnoR0 : ∀ k rep del, Entry.event (.replyReturned k rep del) ∉ entries z0.journal :=
      external_no_reply_fixB RP.base H (.ownProver o) _ st ss s
    have hnoP0 : ∀ k q a out, Aux.patch k q a out ∉ auxOf z0.journal := embed_no_patch_fixB H _ s
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k rep del h
      simp only [entries_append_fixB, entries, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact (hnoR0 k rep del h).elim
      · cases h
      · exact hih.1 k rep del h
    · intro k q a out h
      simp only [auxOf_append_local, auxOf, List.mem_append] at h
      rcases h with h | h
      · exact (hnoP0 k q a out h).elim
      · exact hih.2.1 k q a out h
    · intro k q a out h
      simp only [auxOf_append_local, auxOf, List.mem_append] at h
      rcases h with h | h
      · exact (hnoP0 k q a out h).elim
      · obtain ⟨pub, del, hrep⟩ := hih.2.2.1 k q a out h
        exact ⟨pub, del, by rw [entries_append_fixB]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hrep)⟩
    · intro k pub q a out hrep hpat
      simp only [entries_append_fixB, entries, List.mem_append, List.mem_cons] at hrep
      simp only [auxOf_append_local, auxOf, List.mem_append] at hpat
      rcases hrep with h | h | hrep
      · exact (hnoR0 k (some pub) true h).elim
      · cases h
      · rcases hpat with h | hpat
        · exact (hnoP0 k q a out h).elim
        · exact hih.2.2.2.1 k pub q a out hrep hpat
    · intro pre1 pre2 k q a pub s0 hsplit hrep hf40 hnh hns hdp
      simp only [entries_append_fixB, entries, List.mem_append, List.mem_cons] at hrep
      rcases hrep with h | h | hrep
      · exact (hnoR0 k (some pub) true h).elim
      · cases h
      · let hd := z0.journal ++ [.inl (.event (.ownReply x z0.result.1))]
        have hfull : hd ++ z.journal = pre1 ++ .inr (.patch k q a .installed) :: pre2 := by
          simpa only [hd, List.append_assoc, List.cons_append, List.nil_append] using hsplit
        have hnotHd : Sum.inr (.patch k q a .installed) ∉ hd := by
          intro hm
          simp only [hd, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · have hmem_aux : Aux.patch k q a .installed ∈ auxOf z0.journal := by
              have : ∀ (l : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State))
                  (y : Aux Bytes State), Sum.inr y ∈ l → y ∈ auxOf l := by
                intro l y hy; induction l with
                | nil => simp at hy
                | cons u us ihu =>
                  simp only [List.mem_cons] at hy
                  rcases hy with rfl | hy
                  · simp [auxOf]
                  · cases u <;> simp [auxOf, ihu hy]
              exact this z0.journal _ hm
            exact hnoP0 k q a .installed hmem_aux
          · cases hm
        obtain ⟨mid, hpre1, hzSplit⟩ := prefix_of_split_not_mem hd z.journal pre1 pre2 _ hfull hnotHd
        rcases hih.2.2.2.2 mid pre2 k q a pub s0 hzSplit hrep hf40 hnh hns hdp with h1 | ⟨root, h2⟩
        · exact Or.inl h1
        · right; refine ⟨root, ?_⟩
          have hhitMid : hitOwner mid = none := by
            have h1 : hitOwner (mid ++ .inr (.patch k q a .installed) :: pre2) = none := by
              rw [← hzSplit]; exact hitOwner_runFrom H _ _
            rwa [hitOwner_append mid (.inr (.patch k q a .installed) :: pre2) rfl] at h1
          rw [hpre1, marked_append hd mid hhitMid, pfTable_append]
          exact List.mem_append_right _ h2
  | submit code next ih =>
    intro c st ss i j o s hok hsT
    simp only [pscheduled, runFrom_bind, PTrace.runFrom]
    set z0 := (embed (external RP.base .requester code st ss)).runFrom H s
    set z1 := (embed (external RP.base (.verifier j) (E.verify z0.result.1) z0.result.2.1 z0.result.2.2)).runFrom H z0.final
    have hp0 : z0.final.patches = s.patches := embed_patches_eq H _ s
    have hp1 : z1.final.patches = s.patches := by rw [embed_patches_eq H _ z0.final, hp0]
    have hih := ih z1.result.1 c z1.result.2.1 z1.result.2.2 i (j + 1) o z1.final (hok z1.result.1) (by rw [hp1]; exact hsT)
    set z := (pscheduled RP E (fun _ => .simulated) d (next z1.result.1) c z1.result.2.1 z1.result.2.2 i (j + 1) o).runFrom H z1.final
    have hnoR0 := external_no_reply_fixB RP.base H .requester code st ss s
    have hnoR1 := external_no_reply_fixB RP.base H (.verifier j) (E.verify z0.result.1) z0.result.2.1 z0.result.2.2 z0.final
    have hnoP0 := embed_no_patch_fixB H (external RP.base .requester code st ss) s
    have hnoP1 := embed_no_patch_fixB H (external RP.base (.verifier j) (E.verify z0.result.1) z0.result.2.1 z0.result.2.2) z0.final
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k rep del h
      simp only [entries_append_fixB, entries, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h | h
      · exact (hnoR0 k rep del h).elim
      · exact (hnoR1 k rep del h).elim
      · cases h
      · exact hih.1 k rep del h
    · intro k q a out h
      simp only [auxOf_append_local, auxOf, List.mem_append] at h
      rcases h with h | h | h
      · exact (hnoP0 k q a out h).elim
      · exact (hnoP1 k q a out h).elim
      · exact hih.2.1 k q a out h
    · intro k q a out h
      simp only [auxOf_append_local, auxOf, List.mem_append] at h
      rcases h with h | h | h
      · exact (hnoP0 k q a out h).elim
      · exact (hnoP1 k q a out h).elim
      · obtain ⟨pub, del, hrep⟩ := hih.2.2.1 k q a out h
        exact ⟨pub, del, by simp only [entries_append_fixB, entries]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hrep))⟩
    · intro k pub q a out hrep hpat
      simp only [entries_append_fixB, entries, List.mem_append, List.mem_cons] at hrep
      simp only [auxOf_append_local, auxOf, List.mem_append] at hpat
      rcases hrep with h | h | h | hrep
      · exact (hnoR0 k (some pub) true h).elim
      · exact (hnoR1 k (some pub) true h).elim
      · cases h
      · rcases hpat with h | h | hpat
        · exact (hnoP0 k q a out h).elim
        · exact (hnoP1 k q a out h).elim
        · exact hih.2.2.2.1 k pub q a out hrep hpat
    · intro pre1 pre2 k q a pub s0 hsplit hrep hf40 hnh hns hdp
      simp only [entries_append_fixB, entries, List.mem_append, List.mem_cons] at hrep
      rcases hrep with h | h | h | hrep
      · exact (hnoR0 k (some pub) true h).elim
      · exact (hnoR1 k (some pub) true h).elim
      · cases h
      · let hd := z0.journal ++ z1.journal ++ [.inl (.event (.submitted j z0.result.1 z1.result.1))]
        have hfull : hd ++ z.journal = pre1 ++ .inr (.patch k q a .installed) :: pre2 := by
          simpa only [hd, List.append_assoc, List.cons_append, List.nil_append] using hsplit
        have hnotHd : Sum.inr (.patch k q a .installed) ∉ hd := by
          intro hm
          have hmem_aux : ∀ (l : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State))
              (y : Aux Bytes State), Sum.inr y ∈ l → y ∈ auxOf l := by
            intro l y hy; induction l with
            | nil => simp at hy
            | cons u us ihu =>
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · simp [auxOf]
              · cases u <;> simp [auxOf, ihu hy]
          simp only [hd, List.mem_append, List.mem_singleton] at hm
          rcases hm with (hm | hm) | hm
          · exact hnoP0 k q a .installed (hmem_aux _ _ hm)
          · exact hnoP1 k q a .installed (hmem_aux _ _ hm)
          · cases hm
        obtain ⟨mid, hpre1, hzSplit⟩ := prefix_of_split_not_mem hd z.journal pre1 pre2 _ hfull hnotHd
        rcases hih.2.2.2.2 mid pre2 k q a pub s0 hzSplit hrep hf40 hnh hns hdp with h1 | ⟨root, h2⟩
        · exact Or.inl h1
        · right; refine ⟨root, ?_⟩
          have hhitMid : hitOwner mid = none := by
            have h1 : hitOwner (mid ++ .inr (.patch k q a .installed) :: pre2) = none := by
              rw [← hzSplit]; exact hitOwner_runFrom H _ _
            rwa [hitOwner_append mid (.inr (.patch k q a .installed) :: pre2) rfl] at h1
          rw [hpre1, marked_append hd mid hhitMid, pfTable_append]
          exact List.mem_append_right _ h2
  | call r deliver next ih =>
    intro c st ss i j o s hok hsT
    obtain ⟨hi, hokNext⟩ := hok
    dsimp only [pscheduled]
    rw [runFrom_bind]
    set pc := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
    dsimp only [PTrace.runFrom]
    -- Call-level properties of `pc`
    have hpc :
        (∀ k rep del, Entry.event (.replyReturned k rep del) ∉ entries pc.journal) ∧
        (∀ q a k, (q, a, k) ∈ pc.final.patches → a ∈ coinTargets n labels extra d) ∧
        (∀ k q a out, Aux.patch k q a out ∈ auxOf pc.journal →
          k = i ∧ ∃ pub, pc.result.1 = some pub ∧
            (TranscriptFrame40 (toIn pub).statement q ∨ HeadShape BindingShape q ∨ RootShape q)) ∧
        (∀ pre1 pre2 k q a pub s0,
          pc.journal = pre1 ++ .inr (.patch k q a .installed) :: pre2 →
          pc.result.1 = some pub →
          TranscriptFrame40 (toIn pub).statement q →
          ¬ HeadShape BindingShape q →
          ¬ (∃ root, q = AspisRR.Fixed.semanticStartAddress (toIn pub).statement root) →
          duplexPred q = some s0 →
          s0 ∈ coinTargets n labels extra d ∨
          ∃ root, (AspisRR.Fixed.semanticStartAddress (toIn pub).statement root, s0) ∈ pfTable (marked pre1)) := by
      dsimp only [pc, pcheckedCall]
      by_cases hall : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true
      · have hallow : RP.base.allowed c r := @of_decide_eq_true _ (RP.base.allowedDecidable c r) hall
        have hx : StmtOK (RP.base.publicOf d.family c r) := hStmtD c r hallow
        simp only [hall, ↓reduceIte, PTrace.runFrom]
        rw [runFrom_bind]
        dsimp only [PTrace.runFrom]
        have hsp := simPhaseCall_fixB_props RP toIn StmtOK n P labels extra hgram hNoFail hCoin hPred
          H d i hi c r (RP.base.publicOf d.family c r) hx ss s hsT
        refine ⟨?_, hsp.2.1, ?_, ?_⟩
        · intro k rep del h
          simp only [entries, entries_append_fixB, List.mem_cons, List.mem_append, List.append_nil] at h
          rcases h with h | h | h
          · cases h
          · cases h
          · exact hsp.1 k rep del h
        · intro k q a out h
          simp only [auxOf, auxOf_append_local, List.append_nil] at h
          exact hsp.2.2.1 k q a out h
        · intro pre1 pre2 k q a pub s0 hsplit hrep hf40 hnh hns hdp
          let hd : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State) :=
            [.inl (.event (.request i r (RP.base.publicOf d.family c r))),
             .inl (.event (.checked i (RP.base.publicOf d.family c r) true))]
          have hfull : hd ++ ((simPhaseCall RP i c r (RP.base.publicOf d.family c r) ss
              (d.simSamplerCoins i) (d.simCodeCoins i)).runFrom H s).journal =
              pre1 ++ .inr (.patch k q a .installed) :: pre2 := by
            simpa only [hd, List.cons_append, List.nil_append, List.append_nil] using hsplit
          have hnotHd : Sum.inr (.patch k q a .installed) ∉ hd := by simp [hd]
          obtain ⟨mid, hpre1, hspSplit⟩ := prefix_of_split_not_mem hd _ pre1 pre2 _ hfull hnotHd
          rcases hsp.2.2.2 mid pre2 k q a pub s0 hspSplit hrep hf40 hnh hns hdp with h1 | ⟨root, h2⟩
          · exact Or.inl h1
          · right; refine ⟨root, ?_⟩
            have hhitMid : hitOwner mid = none := by
              have h1 : hitOwner (mid ++ .inr (.patch k q a .installed) :: pre2) = none := by
                rw [← hspSplit]; exact hitOwner_runFrom H _ _
              rwa [hitOwner_append mid (.inr (.patch k q a .installed) :: pre2) rfl] at h1
            rw [hpre1, marked_append hd mid hhitMid, pfTable_append]
            exact List.mem_append_right _ h2
      · simp only [hall, Bool.false_eq_true, ↓reduceIte, PTrace.runFrom]
        refine ⟨?_, hsT, ?_, ?_⟩
        · intro k rep del h
          simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> cases h
        · intro k q a out h; simp [auxOf] at h
        · intro pre1 pre2 k q a pub s0 hsplit
          have : Sum.inr (.patch k q a .installed) ∈
              ([.inl (.event (.request i r (RP.base.publicOf d.family c r))),
                .inl (.event (.checked i (RP.base.publicOf d.family c r) false))] :
                List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State)) := by
            rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
          simp at this
    have hih := ih (if deliver then some pc.result.1 else none) c pc.result.2.1 pc.result.2.2
      (i + 1) j o pc.final (hokNext _) hpc.2.1
    set z := (pscheduled RP E (fun _ => .simulated) d
      (next (if deliver then some pc.result.1 else none)) c pc.result.2.1 pc.result.2.2 (i + 1) j o).runFrom H pc.final
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k rep del h
      rw [entries_append_fixB, List.mem_append, entries, List.mem_cons] at h
      rcases h with h1 | h2 | h3
      · exact (hpc.1 k rep del h1).elim
      · cases h2; exact le_refl i
      · exact Nat.le_of_succ_le (hih.1 k rep del h3)
    · intro k q a out h
      rw [auxOf_append_local, List.mem_append] at h
      rcases h with h1 | h2
      · exact (hpc.2.2.1 k q a out h1).1 ▸ le_refl i
      · exact Nat.le_of_succ_le (hih.2.1 k q a out h2)
    · intro k q a out h
      rw [auxOf_append_local, List.mem_append] at h
      rcases h with h1 | h2
      · obtain ⟨rfl, pub, hrepEq, _⟩ := hpc.2.2.1 k q a out h1
        refine ⟨pub, deliver, ?_⟩
        rw [entries_append_fixB, entries, ← hrepEq]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      · obtain ⟨pub, del, hrep⟩ := hih.2.2.1 k q a out h2
        exact ⟨pub, del, by rw [entries_append_fixB, entries]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hrep)⟩
    · intro k pub q a out hrep hpat
      rw [entries_append_fixB, List.mem_append, entries, List.mem_cons] at hrep
      rw [auxOf_append_local, List.mem_append] at hpat
      rcases hrep with h1 | h2 | h3
      · exact (hpc.1 k (some pub) true h1).elim
      · injection h2 with h2'
        injection h2' with hk hrepEq _
        rcases hpat with hp1 | hp2
        · obtain ⟨_, pub', hrep', hgr⟩ := hpc.2.2.1 k q a out hp1
          have hpeq : pub' = pub := Option.some.inj (hrep'.symm.trans hrepEq.symm)
          exact hpeq ▸ hgr
        · have hge := hih.2.1 k q a out hp2
          omega
      · rcases hpat with hp1 | hp2
        · have hk := (hpc.2.2.1 k q a out hp1).1
          have hge := hih.1 k (some pub) true h3
          omega
        · exact hih.2.2.2.1 k pub q a out h3 hp2
    · intro pre1 pre2 k q a pub s0 hsplit hrep hf40 hnh hns hdp
      rw [entries_append_fixB, List.mem_append, entries, List.mem_cons] at hrep
      rcases hrep with h1 | h2 | h3
      · exact (hpc.1 k (some pub) true h1).elim
      · injection h2 with h2'
        injection h2' with hk hrepEq _
        -- Patch `k = i` cannot occur in `z.journal` (since `i + 1 ≤ k'` there)
        have hnotRight : Sum.inr (.patch k q a .installed) ∉
            (.inl (.event (.replyReturned i pc.result.1 deliver)) :: z.journal) := by
          intro hm
          simp only [List.mem_cons] at hm
          rcases hm with hm | hm
          · cases hm
          · have hmem_aux : Aux.patch k q a .installed ∈ auxOf z.journal := by
              have : ∀ (l : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State))
                  (y : Aux Bytes State), Sum.inr y ∈ l → y ∈ auxOf l := by
                intro l y hy; induction l with
                | nil => simp at hy
                | cons u us ihu =>
                  simp only [List.mem_cons] at hy
                  rcases hy with rfl | hy
                  · simp [auxOf]
                  · cases u <;> simp [auxOf, ihu hy]
              exact this z.journal _ hm
            have hge := hih.2.1 k q a .installed hmem_aux
            omega
        obtain ⟨mid, hpcSplit, _⟩ := split_in_left_of_not_mem_right pc.journal _ pre1 pre2 _ hsplit hnotRight
        exact hpc.2.2.2 pre1 mid k q a pub s0 hpcSplit hrepEq.symm hf40 hnh hns hdp
      · -- Reply `k` is in `z.journal`, so `i + 1 ≤ k`, hence patch `k` cannot be in `pc.journal`
        have hkgt : i + 1 ≤ k := hih.1 k (some pub) true h3
        let hd := pc.journal ++ [.inl (.event (.replyReturned i pc.result.1 deliver))]
        have hfull : hd ++ z.journal = pre1 ++ .inr (.patch k q a .installed) :: pre2 := by
          simpa only [hd, List.append_assoc, List.cons_append, List.nil_append] using hsplit
        have hnotHd : Sum.inr (.patch k q a .installed) ∉ hd := by
          intro hm
          simp only [hd, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · have hmem_aux : Aux.patch k q a .installed ∈ auxOf pc.journal := by
              have : ∀ (l : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State))
                  (y : Aux Bytes State), Sum.inr y ∈ l → y ∈ auxOf l := by
                intro l y hy; induction l with
                | nil => simp at hy
                | cons u us ihu =>
                  simp only [List.mem_cons] at hy
                  rcases hy with rfl | hy
                  · simp [auxOf]
                  · cases u <;> simp [auxOf, ihu hy]
              exact this pc.journal _ hm
            have hki := (hpc.2.2.1 k q a .installed hmem_aux).1
            omega
          · cases hm
        obtain ⟨mid, hpre1, hzSplit⟩ := prefix_of_split_not_mem hd z.journal pre1 pre2 _ hfull hnotHd
        rcases hih.2.2.2.2 mid pre2 k q a pub s0 hzSplit h3 hf40 hnh hns hdp with h1 | ⟨root, h2⟩
        · exact Or.inl h1
        · right; refine ⟨root, ?_⟩
          have hhitMid : hitOwner mid = none := by
            have h1 : hitOwner (mid ++ .inr (.patch k q a .installed) :: pre2) = none := by
              rw [← hzSplit]; exact hitOwner_runFrom H _ _
            rwa [hitOwner_append mid (.inr (.patch k q a .installed) :: pre2) rfl] at h1
          rw [hpre1, marked_append hd mid hhitMid, pfTable_append]
          exact List.mem_append_right _ h2

/-! ### 5. Public corollaries on `simJournal` -/

theorem delivered_patch_grammar_fixB
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (toIn : Publication → Input) (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (hCalls : CallsBelow n C)
    (hgram : DeliveredPatchGrammarOK RP toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RP StmtOK n)
    (hCoin : PatchAnswersCoinOnly RP n P labels)
    (hPred : DeliveredTranscriptPred RP toIn StmtOK n labels extra)
    (d : Draw Secrets Bytes State Seed)
    (hStmtD : ∀ c r, RP.base.allowed c r → StmtOK (RP.base.publicOf d.family c r))
    (k : Nat) (pub : Publication) (q : Bytes)
    (hdel : Entry.event (.replyReturned k (some pub) true) ∈ entries (simJournal RP E ctx C d))
    (hinst : InstalledBy (simJournal RP E ctx C d) k q) :
    TranscriptFrame40 (toIn pub).statement q ∨ HeadShape BindingShape q ∨ RootShape q := by
  obtain ⟨a, ha⟩ := hinst
  exact (pscheduled_fixB_invariants RP E toIn StmtOK n P labels extra hgram hNoFail hCoin hPred
    d d.oracle hStmtD C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty hCalls
    (fun _ _ _ h => by simp [OracleState.empty] at h)).2.2.2.1 k pub q a .installed hdel ha

theorem delivered_transcript_pred_journal
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (toIn : Publication → Input) (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (hCalls : CallsBelow n C)
    (hgram : DeliveredPatchGrammarOK RP toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RP StmtOK n)
    (hCoin : PatchAnswersCoinOnly RP n P labels)
    (hPred : DeliveredTranscriptPred RP toIn StmtOK n labels extra)
    (d : Draw Secrets Bytes State Seed)
    (hStmtD : ∀ c r, RP.base.allowed c r → StmtOK (RP.base.publicOf d.family c r))
    (pre1 pre2 : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State))
    (k : Nat) (q : Bytes) (a : State) (pub : Publication) (s0 : State)
    (hsplit : simJournal RP E ctx C d = pre1 ++ .inr (.patch k q a .installed) :: pre2)
    (hdel : Entry.event (.replyReturned k (some pub) true) ∈ entries (simJournal RP E ctx C d))
    (hf40 : TranscriptFrame40 (toIn pub).statement q)
    (hnh : ¬ HeadShape BindingShape q)
    (hns : ¬ (∃ root, q = AspisRR.Fixed.semanticStartAddress (toIn pub).statement root))
    (hdp : duplexPred q = some s0) :
    s0 ∈ coinTargets n labels extra d ∨
    ∃ root, (AspisRR.Fixed.semanticStartAddress (toIn pub).statement root, s0) ∈ pfTable (marked pre1) :=
  (pscheduled_fixB_invariants RP E toIn StmtOK n P labels extra hgram hNoFail hCoin hPred
    d d.oracle hStmtD C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty hCalls
    (fun _ _ _ h => by simp [OracleState.empty] at h)).2.2.2.2
    pre1 pre2 k q a pub s0 hsplit hdel hf40 hnh hns hdp

/-- Under `NoPatchOnFailure`, `WithheldPointRead` implies the strictly narrower `WithheldOnlyPointRead`
(only genuinely withheld `deliver = false` publishing `some pub` calls can trigger it). -/
theorem withheldPointRead_imp_only
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (toIn : Publication → Input) (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (hCalls : CallsBelow n C)
    (hgram : DeliveredPatchGrammarOK RP toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RP StmtOK n)
    (hCoin : PatchAnswersCoinOnly RP n P labels)
    (hPred : DeliveredTranscriptPred RP toIn StmtOK n labels extra)
    (d : Draw Secrets Bytes State Seed)
    (hStmtD : ∀ c r, RP.base.allowed c r → StmtOK (RP.base.publicOf d.family c r))
    (hw : WithheldPointRead (simJournal RP E ctx C d)) :
    WithheldOnlyPointRead (simJournal RP E ctx C d) := by
  obtain ⟨o, q, owner, hpr, hnotShown⟩ := hw
  have hinst : InstalledBy (simJournal RP E ctx C d) owner q :=
    patchedRead_implies_installed RP E ctx C d o q owner hpr
  obtain ⟨a, ha⟩ := hinst
  obtain ⟨pub, del, hrep⟩ :=
    (pscheduled_fixB_invariants RP E toIn StmtOK n P labels extra hgram hNoFail hCoin hPred
      d d.oracle hStmtD C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty hCalls
      (fun _ _ _ h => by simp [OracleState.empty] at h)).2.2.1 owner q a .installed ha
  cases del with
  | true => exact (hnotShown ⟨pub, hrep⟩).elim
  | false => exact ⟨o, q, owner, pub, hpr, hrep⟩

/-- Plugs a `WithheldOnlyPointRead` bound into `HiddenReadBoundW` under `NoPatchOnFailure`. -/
theorem hiddenReadBoundW_of_withheldOnly
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (toIn : Publication → Input) (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (extract : Coins → Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (hCalls : CallsBelow n C)
    (hStmtOK : HonestStatementsOK RP.base law StmtOK)
    (hgram : DeliveredPatchGrammarOK RP toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RP StmtOK n)
    (hCoin : PatchAnswersCoinOnly RP n P labels)
    (hPred : DeliveredTranscriptPred RP toIn StmtOK n labels extra)
    (B3 : ℚ)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RP E ctx C d)) ≤ B3) :
    HiddenReadBoundW RP E V ctx extract law C B3 := by
  apply hiddenReadBoundW_of_withheldPointRead RP E V ctx extract law C B3
  refine le_trans ?_ hWithheld
  -- `mass_mono` only needs pointwise implication on `law.weights`
  have hle : ∀ l : List (Draw Secrets Bytes State Seed × ℚ),
      (∀ z ∈ l, 0 ≤ z.2) →
      (∀ z ∈ l, WithheldPointRead (simJournal RP E ctx C z.1) →
        WithheldOnlyPointRead (simJournal RP E ctx C z.1)) →
      (l.map fun z => @ite ℚ (WithheldPointRead (simJournal RP E ctx C z.1)) (Classical.propDecidable _) z.2 0).sum ≤
      (l.map fun z => @ite ℚ (WithheldOnlyPointRead (simJournal RP E ctx C z.1)) (Classical.propDecidable _) z.2 0).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons z zs ih =>
      intro h0 himp
      have htail := ih (fun w hw => h0 w (List.mem_cons_of_mem _ hw))
        (fun w hw => himp w (List.mem_cons_of_mem _ hw))
      have hz0 := h0 z (List.mem_cons_self ..)
      have hzh := himp z (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons]
      by_cases hp : WithheldPointRead (simJournal RP E ctx C z.1)
      · have hq := hzh hp
        simp only [if_pos hp, if_pos hq]; linarith
      · simp only [if_neg hp]
        by_cases hq : WithheldOnlyPointRead (simJournal RP E ctx C z.1)
        · simp only [if_pos hq]; linarith
        · simp only [if_neg hq]; linarith
  exact hle law.weights law.nonnegative (fun z hz hw =>
    withheldPointRead_imp_only RP E ctx toIn StmtOK n P labels extra C hCalls hgram hNoFail hCoin hPred z.1
      (hStmtOK z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩)) hw)

#check @duplexPred
#check @row_ordered_duplexPred
#check @domainPrefixHit_lazy
#check @rowsLog_transcriptFrame40
#check @DeliveredPatchGrammarOK
#check @NoPatchOnFailure
#check @PatchAnswersCoinOnly
#check @DeliveredTranscriptPred
#check @delivered_transcript_pred_journal
#check @hiddenReadBoundW_of_withheldOnly
#print axioms row_ordered_duplexPred
#print axioms domainPrefixHit_lazy
#print axioms rowsLog_transcriptFrame40
#print axioms delivered_transcript_pred_journal
#print axioms hiddenReadBoundW_of_withheldOnly
end AspisRR.FixB
end
