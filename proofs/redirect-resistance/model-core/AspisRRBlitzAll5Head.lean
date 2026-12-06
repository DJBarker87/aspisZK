import AspisRRBlitzAll4Third
import AspisRRBlitzBoundaryHead
import AspisRRBlitzB2cW2Chain

/-! Fifth integration (C): Head-case discharge and non-hidden root routing for
an arbitrary publication type at `clsL TranscriptShape BindingShape`.

Every read of `rowsLog` satisfies `TranscriptShape`, so an uncovered row read in
`third_wave_transcript_split_pub` is always unshown (hidden), never `.head` or `.root`.
Combined with `head_failure_transcript` (`verifier_reads` + `verifierShape_head_absorb` +
`transcript_coverage`), every shown `.head` failure reduces directly to
`TargetHit ∨ HiddenPatchFailureC`, eliminating `hHead` with no new premises and
tightening the bound from `2 * kappa Nr + 3 * beta` to `kappa Nr + 2 * beta`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll5
open FS FS2 FS2.Duplex AspisR1
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealDelivered
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealKSBridge AspisRR.RealReuse AspisRR.RealReuseKS
open AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3 AspisRR.BlitzB2a
open AspisRR.BlitzB2d (TranscriptShape BindingShape AbsorbShape VerifierShape verifier_reads verifierShape_head_absorb transcript_coverage)
open AspisRR.BlitzB2cW2 (QueryRead)
open AspisRR.BlitzBoundary (mapProg extPub head_failure_transcript)
open AspisRR.BlitzAll4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortStoredExperimentC4
open AspisR1.BinCombinedMerkleCollision
open AspisRR.RealCaseR (Req EventAt ValidReq kernelC)
attribute [local instance] Classical.propDecidable

/-! ### 1. Every read of `rowsLog` and every `QueryRead` has `TranscriptShape` -/

theorem allAsk_eval {O : Type} (V : Bytes → Prop) (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State O) (hp : AllAsk V (toHC p)) :
    ∀ av ∈ (eval H p).1, V av.1 := by
  induction p with
  | done _ => intro av hav; simp [eval] at hav
  | ask q next ih =>
    intro av hav
    simp only [eval, List.mem_cons] at hav
    rcases hav with rfl | hav
    · exact hp.1
    · exact ih (H q) (hp.2 (H q)) av hav

private abbrev TReads {O : Type} (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State O) :=
  AllAsk TranscriptShape (toHC p)

private theorem treads_bind {O R : Type}
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State O)
    (f : O → AspisV8R19.MemoizedProgramLaw.Program Bytes State R)
    (hp : TReads p) (hf : ∀ o, TReads (f o)) : TReads (bind p f) := by
  induction p with
  | done o => exact hf o
  | ask q next ih => exact ⟨hp.1, fun a => ih a (hp.2 a)⟩

private theorem squeeze_tshape (s : State) :
    TranscriptShape (squeezeA SelectedTranscriptParams.params s).toBytes := by
  rw [squeezeA, Addr.toBytes_ofBytes]
  exact Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))

private theorem advance_tshape (s : State) :
    TranscriptShape (advanceA SelectedTranscriptParams.params s).toBytes := by
  rw [advanceA, Addr.toBytes_ofBytes]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))

private theorem absorb_tshape (s : State) (row : Nat) (payload : SelectedTranscriptParams.Message) :
    TranscriptShape (absorbA SelectedTranscriptParams.params s
      (SelectedTranscriptParams.params.lbl row) (SelectedTranscriptParams.params.enc payload)
      (SelectedTranscriptParams.params.encLen payload)).toBytes := by
  rw [← RawTranscriptFrameBytes.absorb_eq]
  exact Or.inl ⟨s, row, payload.val, rfl⟩

private theorem query_chain_treads {O : Type} (out : List State → List State → O)
    (n : Nat) (s : State) (bs xs : List State) :
    TReads (rename Addr.toBytes (QuerySampler.chain SelectedTranscriptParams.params out n s bs xs).toProgram) := by
  induction n generalizing s bs xs with
  | zero => trivial
  | succ n ih =>
    exact ⟨squeeze_tshape s, fun b => ⟨advance_tshape s, fun x => ih x _ _⟩⟩

private theorem sampler_treads (row : Nat) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    TReads (LiteralByteSampler.samp row P m).toProgram := by
  unfold LiteralByteSampler.samp ProgramSamplerMap.map
  rw [ProgramSamplerMap.toProgram_fromProgram]
  unfold LiteralTranscript.samp
  cases row with
  | zero =>
    cases m with
    | initial root word =>
      refine ⟨?_, fun s => ⟨?_, fun a => ⟨squeeze_tshape a, fun _ => ⟨advance_tshape a, fun _ => trivial⟩⟩⟩⟩
      · rw [← RawTranscriptFrameBytes.publicInit_eq]
        exact Or.inr (Or.inl ⟨P.statement, root, rfl⟩)
      · rw [← RawTranscriptFrameBytes.rowZero_eq]
        exact Or.inl ⟨s, 0, [0, 0, 0, 0, 0], rfl⟩
    | payload b => exact ⟨squeeze_tshape _, fun _ => trivial⟩
    | c2 b w => exact ⟨squeeze_tshape _, fun _ => trivial⟩
    | second b w => exact ⟨squeeze_tshape _, fun _ => trivial⟩
  | succ row =>
    have payload (b : SelectedTranscriptParams.Message) :
        TReads (rename Addr.toBytes (UnifiedSampler.samp SelectedTranscriptParams.params
          (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (row+1)
          (LiteralTranscript.erasePrefix P) (.payload b)).toProgram) := by
      simp only [UnifiedSampler.samp]
      split
      · refine ⟨absorb_tshape _ _ b, fun s => ⟨squeeze_tshape s, fun _ => ⟨advance_tshape s, fun x => ⟨?_, fun _ => trivial⟩⟩⟩⟩
        rw [← RawTranscriptFrameBytes.reseed_eq]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, x, rfl⟩)))
      · split
        · exact ⟨absorb_tshape _ _ b, fun s => query_chain_treads _ 8 s [] []⟩
        · exact ⟨absorb_tshape _ _ b, fun s => ⟨squeeze_tshape s, fun _ => ⟨advance_tshape s, fun _ => trivial⟩⟩⟩
    cases m with
    | initial root word => exact ⟨squeeze_tshape _, fun _ => trivial⟩
    | payload b => exact payload b
    | c2 b w => exact payload b
    | second b w => exact payload b

private theorem rows_treads (D : Decoder) (stored : Bytes) (pf : LiteralByteProtocol.Proof)
    (n row : Nat) (P : LiteralTranscript.Prefix) :
    TReads (AspisR33.rowsR33 (AspisR33.pr D) stored pf n row P) := by
  induction n generalizing row P with
  | zero => trivial
  | succ n ih =>
    exact treads_bind _ _ (sampler_treads _ _ _) (fun c => ih _ _)

theorem rowsLog_transcript (D : Decoder) (H : Bytes → State) (i : Input) :
    ∀ av ∈ rowsLog D H i, TranscriptShape av.1 :=
  allAsk_eval TranscriptShape H _ (rows_treads D i.stored i.proof 40 0 ⟨i.statement, []⟩)

theorem queryRead_transcript (a : Bytes) (h : QueryRead a) : TranscriptShape a := by
  rcases h with ⟨x, hf⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · cases hf
    exact Or.inl ⟨_, _, _, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))

/-! ### 2. Tightened third-wave routing and full head discharge -/

section Routing
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)

abbrev clsAll5 : Classification Bytes := clsL TranscriptShape BindingShape

/-- At `clsAll5`, an uncovered row read always has `TranscriptShape`, so it is
necessarily unshown (hidden); neither `.head` nor `.root` can appear as output. -/
theorem third_wave_transcript_split_all5
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RP toIn clsAll5)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (pad : Input) (k : Nat)
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (T : List State)
    (cover : ParsedTargetCover
      (fun q => ∃ owner, ShownBy RP (simJournal RP E ctx C {d with oracle := H}) owner q ∧ clsAll5 .transcript q) T)
    (c : Coins)
    (failure : ShownKindFailureC RP V RelS (extPub toIn D c) clsAll5 .transcript
      (simJournal RP E ctx C {d with oracle := H})) :
    TargetHit T (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) := by
  let J := simJournal RP E ctx C {d with oracle := H}
  change ShownKindFailureC RP V RelS (extPub toIn D c) clsAll5 .transcript J at failure
  obtain ⟨pos, j, pub, hf, q, owner, hp, hs, ht⟩ := failure
  obtain ⟨ps, segment⟩ := simJournal_segment_pub D toIn RP E ctx hver C {d with oracle := H} pos j pub hf.1
  have raw := rawJournalEmbedding_ks_pub RP E ctx D toIn hver C d H pad k pos j pub hf.1 budget
  obtain ⟨accepted, read, embed⟩ := segment_model_receipt_pub RP.base D toIn H J pos j pub ps q owner _ segment hf.1 hp raw
  rcases shown_contact_frontier D H ps (toIn pub) _ accepted embed _ T cover q ⟨owner, hs, ht⟩ with front | hit
  · rcases new_frontier_uncovered_pub RP V D toIn clsAll5 hstmt parser frames
      J c pos j pub H ps q hf ⟨owner, hs, ht⟩ front with terminal | uncovered
    · obtain ⟨shown, _, exposed⟩ := hs
      exact (terminal (frame40_read_is_row D (effective ps H) (toIn pub) q read (toIn shown).statement
        (frames shown q exposed ht))).elim
    · obtain ⟨a, u, ha, hpatched, huncovered⟩ := uncovered
      have har : a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst := by
        obtain ⟨tail, he⟩ := verifier_rows_split D (effective ps H) (toIn pub)
        rw [he]
        exact List.mem_map.mpr ⟨(a, u), List.mem_append_left _ ha, rfl⟩
      have htr : clsAll5 .transcript a := rowsLog_transcript D (effective ps H) (toIn pub) (a, u) ha
      cases hfind : findPatch ps a with
      | none => exact (hpatched hfind).elim
      | some pair =>
        obtain ⟨answer, owner'⟩ := pair
        have marker := segment_patch_marker_pub RP.base D toIn H J pos j pub ps segment a answer owner' har hfind
        have hnotshown : ¬ ShownBy RP J owner' a := fun hsh => huncovered ⟨owner', hsh, htr⟩
        exact Or.inr ⟨pos, j, pub, hf, a, owner', marker, hnotshown⟩
  · exact Or.inl hit

/-- Every shown head contact at `clsAll5` reduces via `head_failure_transcript` and
`third_wave_transcript_split_all5` to `TargetHit ∨ HiddenPatchFailureC`. -/
theorem head_split_all5
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RP toIn clsAll5)
    (classified : ProviderClassified clsAll5 RP)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (pad : Input) (k : Nat)
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (T : List State)
    (cover : ParsedTargetCover
      (fun q => ∃ owner, ShownBy RP (simJournal RP E ctx C {d with oracle := H}) owner q ∧ clsAll5 .transcript q) T)
    (c : Coins)
    (failure : ShownKindFailureC RP V RelS (extPub toIn D c) clsAll5 .head
      (simJournal RP E ctx C {d with oracle := H})) :
    TargetHit T (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) :=
  third_wave_transcript_split_all5 RP E V ctx D toIn C hver hstmt parser frames d H pad k budget T cover c
    (head_failure_transcript RP E V ctx D toIn C TranscriptShape hver classified transcript_coverage c _ failure)

def ResidualTranscriptNH
    (J : JLogP Publication Request Ctx) (c : Coins) : Prop :=
  ShownKindFailureC RP V RelS (extPub toIn D c) clsAll5 .transcript J ∧
  ¬ HiddenPatchFailureC RP V RelS (extPub toIn D c) J

def ShownRootNH
    (J : JLogP Publication Request Ctx) (c : Coins) : Prop :=
  ShownKindFailureC RP V RelS (extPub toIn D c) clsAll5 .root J ∧
  ¬ HiddenPatchFailureC RP V RelS (extPub toIn D c) J

def RootInclusionNH {O : Type}
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownRootNH RP V D toIn (simJournal RP E ctx C {d with oracle := H}) c →
      (∃ j, EventAt (sel d) iv Q [] j (eval H (prog d))) ∨
      Coll iv Q (eval H (prog d)) ∨
      TargetHit (tgt d) (eval H (prog d))

/-- Four-way split of `FreshFailureC`: head contacts merge into transcript via
`head_failure_transcript`, and both transcript and root carry `¬ HiddenPatchFailureC`. -/
theorem residual_split_all5 (d : Draw Secrets Bytes State Seed) (c : Coins)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (classified : ProviderClassified clsAll5 RP) :
    FreshFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d) →
    VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d) ∨
    ResidualTranscriptNH RP V D toIn (simJournal RP E ctx C d) c ∨
    ShownRootNH RP V D toIn (simJournal RP E ctx C d) c ∨
    HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d) := by
  intro failure
  by_cases hidden : HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)
  · exact Or.inr (Or.inr (Or.inr hidden))
  rcases split3C RP V RelS (extPub toIn D c) _ failure with vp | shown | hid
  · exact Or.inl vp
  · rcases shownReuse_split RP V RelS (extPub toIn D c) clsAll5 _
      (patched_classified RP E ctx clsAll5 classified C d) shown with tr | hd | rt
    · exact Or.inr (Or.inl ⟨tr, hidden⟩)
    · exact Or.inr (Or.inl ⟨head_failure_transcript RP E V ctx D toIn C TranscriptShape
        hver classified transcript_coverage c d hd, hidden⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rt, hidden⟩))
  · exact (hidden hid).elim

private theorem mass_or4_le {X : Type} (law : HonestCall.Law X) (A B C D : X → Prop) :
    law.mass (fun x => A x ∨ B x ∨ C x ∨ D x) ≤
      law.mass A + law.mass B + law.mass C + law.mass D := by
  have h1 := mass_or_le law A (fun x => B x ∨ C x ∨ D x)
  have h2 := mass_or_le law B (fun x => C x ∨ D x)
  have h3 := mass_or_le law C D
  linarith

theorem third_wave_fresh_bound_all5
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RP toIn clsAll5)
    (classified : ProviderClassified clsAll5 RP)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (targets : Draw Secrets Bytes State Seed → List State)
    (cover : FixedShownTargetCoverP RP E ctx law C clsAll5 targets)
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
    (hRt : RootInclusionNH RP E V ctx D toIn C law
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []) sel iv N targets)
    (h1 : cmean (fun c : Coins => law.mass (fun d => VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤ B1)
    (h3 : cmean (fun c : Coins => law.mass (fun d => HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤ B3) :
    cmean (fun c : Coins => law.mass (fun d => FreshFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤
      B1 + ((N : ℚ) * kernelC 264 + kappa N + 2 * beta) + B3 := by
  let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []
  have ht : cmean (fun c : Coins => law.mass (fun d =>
      ResidualTranscriptNH RP V D toIn (simJournal RP E ctx C d) c)) ≤ 0 + 0 + beta :=
    cmean_le_lazy3 law olaw hI prog hG _ (fun _ _ => False) (fun _ _ => False)
      (fun d v => TargetHit (targets d) v) 0 0 beta
      (fun c d hd H hf => Or.inr (Or.inr
        ((third_wave_transcript_split_all5 RP E V ctx D toIn C hver hstmt parser frames
          d H (pad d) k (budget d hd H) (targets d) (cover d hd H) c hf.1).resolve_right hf.2)))
      (fun d _ => lazy_false (prog d)) (fun d _ => lazy_false (prog d)) hTgt
  have hr : cmean (fun c : Coins => law.mass (fun d =>
      ShownRootNH RP V D toIn (simJournal RP E ctx C d) c)) ≤
        (N : ℚ) * kernelC 264 + kappa N + beta :=
    cmean_le_lazy3 law olaw hI prog hG _ (fun d v => ∃ j, EventAt (sel d) iv N [] j v)
      (fun _ v => Coll iv N v) (fun d v => TargetHit (targets d) v) _ (kappa N) beta
      (fun c d hd H h => hRt d hd H c h)
      (fun d hd => caseR_lazy (sel d) iv N (hvalid d) (prog d) (hcount d hd))
      (fun d hd => coll_lazy iv N (prog d) (hcount d hd)) hTgt
  have hs : ∀ c : Coins, law.mass (fun d => FreshFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) ≤
      law.mass (fun d => VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) +
      law.mass (fun d => ResidualTranscriptNH RP V D toIn (simJournal RP E ctx C d) c) +
      law.mass (fun d => ShownRootNH RP V D toIn (simJournal RP E ctx C d) c) +
      law.mass (fun d => HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) := by
    intro c
    exact le_trans (mass_mono law _ _ (fun d hf => residual_split_all5 RP E V ctx D toIn C d c hver classified hf))
      (mass_or4_le law _ _ _ _)
  have hm := cmean_mono hs
  simp only [cmean_add] at hm
  linarith

end Routing
end AspisRR.BlitzAll5
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.rowsLog_transcript
#print axioms AspisRR.BlitzAll5.rowsLog_transcript
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.queryRead_transcript
#print axioms AspisRR.BlitzAll5.queryRead_transcript
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.third_wave_transcript_split_all5
#print axioms AspisRR.BlitzAll5.third_wave_transcript_split_all5
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.head_split_all5
#print axioms AspisRR.BlitzAll5.head_split_all5
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.third_wave_fresh_bound_all5
#print axioms AspisRR.BlitzAll5.third_wave_fresh_bound_all5
end
