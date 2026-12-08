import AspisRRPageOut3Sim7

/-!
# AspisRRPageOut3Sim7Inv — Dynamic `callerFreshLive ≤ b.work + 7 * b.calls` Invariant under `¬ ProgrammingFailure`

Proves:
1. `walletPostProg7_freshNonDead_le_42`: unconditional `≤ 42` fresh non-dead read bound for
   `walletPostProg7 hmapQ` (used to discharge `hCallerFreshAll` in `redirect_resistance_table_wallet_7_of_pf`).
2. `pcheckedCall_sim_agrees_of_no_pf`: for any allowed simulated call of `MultiRpl.provider`
   (over `compiledRows schedule`, `payloadSerializer compactProofVecOfPublication`) that returns
   `some pubw` with no `ProgrammingFailure` in its journal, there exist `(pub', tc)` such that
   `CompactPrepRecordsOK pub'.records`, `pubw.proofBytes = payloadSerializer compactProofVecOfPublication pub'`,
   and `AgreesWithTranscriptLog (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) pub' tc
     (effective res.final.patches H) (S ∪ patchAddrSet res.final.patches)`.
3. `callerFreshLive_pageOutMaskWrap2_7_of_no_pf`: dynamic invariant carried through `pscheduled`
   over `pageOutMaskWrap2 (walletPostProg7 hmapQ)`: whenever
   `¬ ProgrammingFailure (simJournal RPL Env () Cmod_s { d with oracle := H })`,
   `callerFreshLive ∅ ((mapProg ... (coupledOf RPL Env () Cmod_s d)).run (verifyI D) H) ≤ b.work + 7 * b.calls`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3Sim7Inv

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PTOP PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Facts PTOP.R2L.Fix31Live PTOP.R2L.Fix32Core
open PTOP.R2L.WrapDCore PTOP.Satisfier
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeReadback50P PTOP.ComposeFactor33P
open PTOP.ComposeChallenge40P PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.CallLawPivot PTOP.AspisPrivacyCertificate50P V1Close
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.PublicSampler
open AspisRR.Table AspisRR.TableEnv AspisRREnv
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealNativeDead AspisRR.RealKSBridge
open AspisRR.BlitzBoundary (mapProg run_map)
open AspisRR.RoundKSW4 (NodeDec)
open AspisRR.RustGame AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRPageOut
open AspisRefine.Stage2 (EntryContext)
open AspisRRPageOut2Call AspisRRPageOut2Parse AspisRRPageOut2FreshSim
open AspisRRPageOut3Call AspisRRPageOut3FreshSim AspisRRPageOut3PrepParse
open AspisRRPageOut3PrepProg (AgreesWithTranscriptLog ViewMatchesPub prepareViewProgTracked
  evalProgram_prepareViewProgTracked queries_prepareViewProgTracked_le
  freshNonDeadPairs_prepareViewProgTracked_le_35 freshNonDeadPairs_prepareViewProgTracked_zero
  walletPostProg7 evalProgram_walletPostProg7 queries_walletPostProg7_le walletPostProg7_freshNonDead_le_7)
open AspisRRPageOut3RecordsOK AspisRRPageOut3Sim7

attribute [-instance] Subtype.instDecidableEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private theorem compactProofVecOfPublication_val_nil_of_not_le (pub' : PVSim.Causal.Publication)
    (hfit : ¬ (compactProofBytesOfPublication pub').length ≤ Usize.max) :
    (compactProofVecOfPublication pub').val = [] := by
  unfold compactProofVecOfPublication
  have hlen : ¬ ((compactProofBytesOfPublication pub').map byteToU8).length ≤ Usize.max := by
    simpa [List.length_map] using hfit
  simp only [hlen, ↓reduceDIte]
  rfl

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication
  callDraw callStore tapeExpect simLaw Finset.univ Fintype.card

private abbrev RplWire := ManySpend2.AspisPublication.Publication
private abbrev WireI := AspisRRIdxGame.WireI

/-! ## 1. Unconditional `≤ 42` Bound for `walletPostProg7` -/

private theorem freshNonDeadPairs_progBindConstRes_le' {α β : Type} (H : Hash) (S : Finset Bytes)
    (r : Result α) (f : α → HonestCall.Program Bytes State (Result β)) (k : Nat)
    (hf : ∀ a, r = ok a → freshNonDeadPairs S (progReadPairs H (f a)) ≤ k) :
    freshNonDeadPairs S (progReadPairs H (progBindConstRes r f)) ≤ k := by
  cases r with
  | ret a =>
    have heq : progReadPairs H (progBindConstRes (ok a) f) = progReadPairs H (f a) := by
      simp [progBindConstRes, progBindRes, progBind, progReadPairs, ManySpend.TraceFold.evalProgram]
    rw [heq]; exact hf a rfl
  | vis i k' => simp [progBindConstRes, progBindRes, progBind, progReadPairs, freshNonDeadPairs]
  | div => simp [progBindConstRes, progBindRes, progBind, progReadPairs, freshNonDeadPairs]

theorem walletPackProg7_freshNonDead_le_42 (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (rawSlice : Slice U8) (H : Hash) (S : Finset Bytes) :
    freshNonDeadPairs S (progReadPairs H (walletPackProg (prepareViewProgTracked hmapQ) pub rawSlice)) ≤ 42 := by
  unfold walletPackProg
  refine freshNonDeadPairs_progBindConstRes_le' H S _ _ 42 fun r _ =>
    freshNonDeadPairs_progBindConstRes_le' H S _ _ 42 fun cf _ => ?_
  cases cf with
  | Break _ => simp [progReadPairs, freshNonDeadPairs]
  | Continue _ =>
    refine freshNonDeadPairs_progBindConstRes_le' H S _ _ 42 fun r1 _ =>
      freshNonDeadPairs_progBindConstRes_le' H S _ _ 42 fun cf1 _ => ?_
    cases cf1 with
    | Break _ => simp [progReadPairs, freshNonDeadPairs]
    | Continue _ =>
      have hprep35 : freshNonDeadPairs S (progReadPairs H
          (walletPreparePackedProg (prepareViewProgTracked hmapQ) pub rawSlice
            verifier.candidate.one_tx.Hook.NONE
            (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO))) ≤ 35 := by
        unfold walletPreparePackedProg
        refine freshNonDeadPairs_progBindConstRes_le' H S _ _ 35 fun rv _ => ?_
        cases rv with
        | Err _ => simp [progReadPairs, freshNonDeadPairs]
        | Ok v =>
          exact freshNonDeadPairs_prepareViewProgTracked_le_35 hmapQ pub v _ _ H S
      unfold progBindRes
      rw [progReadPairs_progBind, freshNonDeadPairs_append]
      have hle42 : ∀ a b : Nat, a ≤ 35 → b ≤ 7 → a + b ≤ 42 := fun _ _ ha hb => by omega
      refine hle42 _ _ hprep35 ?_
      cases hpr : (ManySpend.TraceFold.evalProgram H
          (walletPreparePackedProg (prepareViewProgTracked hmapQ) pub rawSlice
            verifier.candidate.one_tx.Hook.NONE
            (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO))).match with
      | vis _ _ => simp [progReadPairs, freshNonDeadPairs]
      | div => simp [progReadPairs, freshNonDeadPairs]
      | ok pr2 =>
        refine freshNonDeadPairs_progBindConstRes_le' H _ _ _ 7 fun rvec _ =>
          freshNonDeadPairs_progBindConstRes_le' H _ _ _ 7 fun cfvec _ => ?_
        cases cfvec with
        | Break _ => simp [progReadPairs, freshNonDeadPairs]
        | Continue val =>
          rcases val with ⟨p, claim, rhs2, f, relation, query⟩
          dsimp only
          rw [progReadPairs_progBind, freshNonDeadPairs_append]
          have hle := freshNonDeadPairs_le_count
            (S ∪ pairsAddrSet (progReadPairs H (walletPreparePackedProg (prepareViewProgTracked hmapQ)
              pub rawSlice verifier.candidate.one_tx.Hook.NONE
              (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO))))
            (progReadPairs H (finalSumcheckRoundsProg p claim rhs2 f
              (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query)))
          rw [← AspisRRPageOut3Call.progCountQueries_eq_filter_length] at hle
          have h7 := hle.trans (progCountQueries_finalSumcheckRoundsProg_nonDead_le
            p claim rhs2 f (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query) H)
          cases (ManySpend.TraceFold.evalProgram H (finalSumcheckRoundsProg p claim rhs2 f
            (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query))).match <;>
            simpa [progReadPairs, freshNonDeadPairs] using h7

theorem walletPostProg7_freshNonDead_le_42 (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) (H : Hash) (S : Finset Bytes) :
    freshNonDeadPairs S (progReadPairs H (walletPostProg7 hmapQ payment compiled w)) ≤ 42 := by
  unfold walletPostProg7 walletPostProg
  cases hraw : bytesToSlice w.1.proofBytes with
  | none => simp [progReadPairs, freshNonDeadPairs]
  | some rawSlice =>
    dsimp only
    rw [progReadPairs_progBind, freshNonDeadPairs_append]
    have hpack42 : freshNonDeadPairs S
        (progReadPairs H (walletPackProg (prepareViewProgTracked hmapQ)
          (WrapDCore.publicOfPayment payment compiled) rawSlice)) ≤ 42 :=
      walletPackProg7_freshNonDead_le_42 hmapQ (WrapDCore.publicOfPayment payment compiled) rawSlice H S
    refine (Nat.add_le_add hpack42 (Nat.le_of_eq (m := 0) ?_)).trans (by decide)
    cases hpk : ManySpend.TraceFold.evalProgram H (walletPackProg (prepareViewProgTracked hmapQ)
        (WrapDCore.publicOfPayment payment compiled) rawSlice) with
    | vis i k =>
      cases i
      change freshNonDeadPairs _ (progReadPairs H (.done none)) = 0
      simp [progReadPairs, freshNonDeadPairs]
    | div =>
      change freshNonDeadPairs _ (progReadPairs H (.done none)) = 0
      simp [progReadPairs, freshNonDeadPairs]
    | ret r =>
      have hmatch : (ok r : Result (core.result.Result (alloc.vec.Vec U8) verifier.Error)).match = .ok r := rfl
      rw [hmatch]
      cases r with
      | Err _ => simp [progReadPairs, freshNonDeadPairs]
      | Ok packed =>
        rw [progReadPairs_progBind, freshNonDeadPairs_append]
        have hV0 : freshNonDeadPairs
            (S ∪ pairsAddrSet (progReadPairs H (walletPackProg (prepareViewProgTracked hmapQ)
              (WrapDCore.publicOfPayment payment compiled) rawSlice)))
            (progReadPairs H (walletVerifyProg (prepareViewProgTracked hmapQ)
              (WrapDCore.publicOfPayment payment compiled) (alloc.vec.Vec.deref packed))) = 0 := by
          have hpack_eq : verifier.candidate.one_tx.pack Asm.oracleDigest
              (WrapDCore.publicOfPayment payment compiled) rawSlice H =
              ok (core.result.Result.Ok packed) := by
            rw [← evalProgram_walletPackProg (prepareViewProgTracked hmapQ) (evalProgram_prepareViewProgTracked hmapQ)]
            exact hpk
          obtain ⟨V_nm, M, hV, hpref, hMdead⟩ :=
            walletVerifyProg_reads_prefix_append_dead (prepareViewProgTracked hmapQ)
              (evalProgram_prepareViewProgTracked hmapQ)
              H (WrapDCore.publicOfPayment payment compiled) rawSlice packed hpack_eq
          rw [hV, freshNonDeadPairs_append]
          have hVnm0 : freshNonDeadPairs
              (S ∪ pairsAddrSet (progReadPairs H (walletPackProg (prepareViewProgTracked hmapQ)
                (WrapDCore.publicOfPayment payment compiled) rawSlice))) V_nm = 0 := by
            refine freshNonDeadPairs_eq_zero_of_subset _ _ fun pr hpr => ?_
            exact Finset.mem_union_right _
              ((mem_pairsAddrSet_iff pr.1 _).mpr ⟨pr.2, hpref.subset hpr⟩)
          rw [hVnm0, freshNonDeadPairs_eq_zero_of_dead _ _ hMdead]
        rw [hV0, Nat.zero_add]
        cases (ManySpend.TraceFold.evalProgram H
            (walletVerifyProg (prepareViewProgTracked hmapQ) (WrapDCore.publicOfPayment payment compiled)
              (alloc.vec.Vec.deref packed))).match with
        | ok r1 => cases r1 <;> rfl
        | vis _ _ => rfl
        | div => rfl

/-! ## 2. `NoPFJournal`, `plift`, and Per-Call Agreement Lemma -/

/-- No non-installed `Aux.patch` event appears in a journal. -/
def NoPFJournal {Public Request Publication Ctx : Type}
    (J : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)) : Prop :=
  ∀ owner q a out, Aux.patch owner q a out ∈ auxOf J → out = .installed

private theorem noPFJournal_of_not_pf {Public Request Publication Ctx : Type}
    {J : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)}
    (h : ¬ ProgrammingFailure J) : NoPFJournal J := by
  intro owner q a out hmem
  by_contra hne
  exact h ⟨owner, q, a, out, hmem, hne⟩

private theorem auxOf_append {Public Request Publication Ctx : Type} :
    ∀ (J1 J2 : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)),
      auxOf (J1 ++ J2) = auxOf J1 ++ auxOf J2
  | [], _ => rfl
  | .inl _ :: tl, J2 => auxOf_append tl J2
  | .inr a :: tl, J2 => by simp only [List.cons_append, auxOf, auxOf_append tl J2]

private theorem auxOf_map_inr {Public Request Publication Ctx : Type} :
    ∀ (evs : List (Aux Bytes State)),
      auxOf (evs.map (Sum.inr : Aux Bytes State → Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)) = evs
  | [] => rfl
  | a :: tl => by simp only [List.map_cons, auxOf, auxOf_map_inr tl]

private theorem noPFJournal_append {Public Request Publication Ctx : Type}
    {J1 J2 : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)}
    (h : NoPFJournal (J1 ++ J2)) : NoPFJournal J1 ∧ NoPFJournal J2 := by
  refine ⟨fun o q a out hm => h o q a out (by rw [auxOf_append]; exact List.mem_append_left _ hm),
          fun o q a out hm => h o q a out (by rw [auxOf_append]; exact List.mem_append_right _ hm)⟩

private theorem noPFJournal_of_cons_inl {Public Request Publication Ctx : Type}
    {e : Entry Public Request Publication Bytes State Ctx}
    {J : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)}
    (h : NoPFJournal (.inl e :: J)) : NoPFJournal J :=
  fun o q a out hm => h o q a out hm

private theorem noPFJournal_of_read_cont {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (o : Origin) (q : Bytes)
    (k : State → PTrace Public Request Publication Bytes State Ctx R)
    (s : OracleState Bytes State)
    (h : NoPFJournal ((PTrace.read o q k).runFrom H s).journal) :
    NoPFJournal ((k (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).journal := by
  intro owner q' a' out' hm
  apply h owner q' a' out'
  rw [runFrom_read_eq]
  simp only [auxOf]
  rw [auxOf_append]
  exact List.mem_append_right _ hm

private def progEvalSim {Q A R : Type} (O : Q → A) : HonestCall.Program Q A R → List (Q × A) × R
  | .done r => ([], r)
  | .ask q next =>
    let z := progEvalSim O (next (O q))
    ((q, O q) :: z.1, z.2)

private theorem progEvalSim_bind {Q A R S : Type} (O : Q → A)
    (p : HonestCall.Program Q A R) (f : R → HonestCall.Program Q A S) :
    progEvalSim O (p.bind f) =
      ((progEvalSim O p).1 ++ (progEvalSim O (f (progEvalSim O p).2)).1,
       (progEvalSim O (f (progEvalSim O p).2)).2) := by
  induction p with
  | done r => simp [HonestCall.Program.bind, progEvalSim]
  | ask q next ih => simp [HonestCall.Program.bind, progEvalSim, ih (O q)]

private theorem progEvalSim_readTasks (O : Bytes → State) (tasks : List ManySpend.Rpl.Task)
    (tr : ManySpend.Rpl.TreeReader) :
    (progEvalSim O (ManySpend.Rpl.readTasks tasks tr)).1 =
      (ManySpend.Rpl.B2c.execute O tasks tr).2.map Prod.snd ∧
    (progEvalSim O (ManySpend.Rpl.readTasks tasks tr)).2 =
      (ManySpend.Rpl.B2c.execute O tasks tr).1 := by
  induction tasks generalizing tr with
  | nil => exact ⟨rfl, rfl⟩
  | cons task rest ih =>
    simp only [ManySpend.Rpl.readTasks, progEvalSim, ManySpend.Rpl.B2c.execute, List.map_cons]
    obtain ⟨h1, h2⟩ := ih (ManySpend.Rpl.setLabel tr task.target (O (task.address tr)))
    exact ⟨congrArg (List.cons _) h1, h2⟩

private theorem plift_runFrom_patches_and_value {Public Request Publication Ctx R : Type}
    (o : Origin) (H : Bytes → State) :
    ∀ (p : HonestCall.Program Bytes State R) (s : OracleState Bytes State),
      ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o p).runFrom H s).final.patches = s.patches ∧
      ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o p).runFrom H s).result = (progEvalSim (effective s.patches H) p).2
  | .done r, s => ⟨rfl, rfl⟩
  | .ask q next, s => by
    change ((PTrace.read o q (fun a => plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o (next a))).runFrom H s).final.patches = s.patches ∧
           ((PTrace.read o q (fun a => plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o (next a))).runFrom H s).result =
             (progEvalSim (effective s.patches H) (.ask q next)).2
    have hread : ((PTrace.read o q (fun a => plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o (next a))).runFrom H s).final =
        ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o (next (effective s.patches H q))).runFrom H { s with reads := (q, o) :: s.reads }).final ∧
        ((PTrace.read o q (fun a => plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o (next a))).runFrom H s).result =
        ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o (next (effective s.patches H q))).runFrom H { s with reads := (q, o) :: s.reads }).result := by
      simp [PTrace.runFrom]
    rw [hread.1, hread.2]
    exact plift_runFrom_patches_and_value o H (next (effective s.patches H q)) { s with reads := (q, o) :: s.reads }

private theorem preparePackedParse_ne_ok_of_nil (rawSlice : Slice U8) (v : verifier.View)
    (hnil : rawSlice.val = []) :
    preparePackedParse rawSlice ≠ ok (.Ok v) := by
  intro hparse
  obtain ⟨ls, hls, _⟩ := compact_logical_semantic_val platformWord_holds
  obtain ⟨⟨offY1, hoffY1, hoffY1v⟩, _, _, _, _, _, _, _⟩ := compact_all_offsets_exact platformWord_holds
  unfold preparePackedParse at hparse
  rw [hls] at hparse
  simp only [bind_ok, Aeneas.Std.lift] at hparse
  obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
  obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
  obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
  obtain ⟨cf0, _, hparse⟩ := res_bind_eq_ok hparse
  cases cf0 with
  | Break residual =>
    cases residual with
    | Ok n => cases n
    | Err _ =>
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hparse
      obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
      cases Result.ok_injective hparse
  | Continue _ =>
    obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
    rw [hoffY1] at hparse; simp only [bind_ok] at hparse
    obtain ⟨s1, hi_s1, _⟩ := res_bind_eq_ok hparse
    have hle := (slice_index_range_val rawSlice s1 compact.OFF_SEMANTIC offY1 hi_s1).2.1
    rw [hnil] at hle
    simp only [List.length_nil] at hle
    omega

/-- Abstract `pcheckedCall` reduction for ANY `ProgProvider`: avoids unfolding concrete providers
like `MultiRpl.provider` in the kernel. -/
private theorem pcheckedCall_sim_runFrom_of_allowed
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Bytes State Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Bytes → State) (s : OracleState Bytes State)
    (hallow : RP.base.allowed c r)
    {zSamp : SimSample × SimStore}
    (hsamp : RP.simulateP.sampler i c r (RP.base.publicOf d.family c r) ss (d.simSamplerCoins i) = .done zSamp)
    {codeProg : HonestCall.Program Bytes State ((Reply Publication × Patch Bytes State) × SimStore)}
    (hcode : RP.simulateP.code i c r (RP.base.publicOf d.family c r) zSamp.1 zSamp.2 (d.simCodeCoins i) = codeProg) :
    let res := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
    let codeRun := (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (.simulator i .code) codeProg).runFrom H s
    res.final = (install i codeRun.result.1.2 codeRun.final).1 ∧
    res.result.1 = codeRun.result.1.1 ∧
    (NoPFJournal res.journal →
      ∀ o q a out, Aux.patch o q a out ∈ (install i codeRun.result.1.2 codeRun.final).2 → out = .installed) := by
  intro res codeRun
  have hdec : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true :=
    @decide_eq_true _ (RP.base.allowedDecidable c r) hallow
  have hpc : pcheckedCall RP .simulated d i c r st ss =
      PTrace.mark (.request i r (RP.base.publicOf d.family c r))
        (PTrace.mark (.checked i (RP.base.publicOf d.family c r) true)
          ((PTrace.mark (.samplerStarts i)
            ((PTrace.done zSamp).bind fun z =>
              PTrace.mark (.codeStarts i)
                ((plift (.simulator i .code)
                    (RP.simulateP.code i c r (RP.base.publicOf d.family c r) z.1 z.2 (d.simCodeCoins i))).bind
                  fun w0 => PTrace.program i w0.1.2 (.done (w0.1.1, w0.2))))).bind
            fun z => PTrace.done (z.1, st, z.2))) := by
    unfold pcheckedCall simPhaseCall
    simp only [hdec, ↓reduceIte, hsamp]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [res, codeRun]
    rw [hpc]
    simp only [PTrace.runFrom, runFrom_bind, hcode]
  · dsimp only [res, codeRun]
    rw [hpc]
    simp only [PTrace.runFrom, runFrom_bind, hcode]
  · intro hNoPF o q a out hmem
    apply hNoPF o q a out
    dsimp only [res, codeRun] at hmem ⊢
    rw [hpc]
    simp only [PTrace.runFrom, runFrom_bind, hcode, List.nil_append, List.append_nil,
      auxOf, auxOf_append, auxOf_map_inr]
    exact List.mem_append_right _ hmem

/-- Polymorphic per-call decomposition for `MultiRpl.provider` (abstract in `F, E, pivot, rows, serialize`
so the kernel never unfolds `compiledRows` or `compactProofVecOfPublication`). -/
private theorem pcheckedCall_sim_decomp_of_no_pf
    {F' E' : Type} [Field F'] [Field E'] [Fintype F'] [Fintype E']
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F' E') (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : RplWire → List Bytes)
    (d : Draw Unit Bytes State (MultiTable.Seed rows))
    (i : Nat) (r : ManySpend.Request) (st ss : WalletStore)
    (H : Bytes → State) (s : OracleState Bytes State)
    (pubw : RplWire)
    (j : Fin m) (hj : j = Multi.lookup rows fallback r.publicInput) :
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let res := (pcheckedCall RPL .simulated d i () r st ss).runFrom H s
    RPL.base.allowed () r →
    NoPFJournal res.journal →
    res.result.1 = some pubw →
    ∃ (j_sel : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State)),
      callDraw pivot (rows j).protocol.g (rows j).protocol.base (rows j).protocol.words
        (protocolLayout (rows j).protocol) (rows j).protocol.tower (rows j).protocol.ext
        (rows j).protocol.terminal (rows j).protocol.queryPoint (rows j).protocol.foldPoint
        (rows j).protocol.earlyGuard (rows j).protocol.traceGuard (rows j).protocol.guard4
        (adapterView (multiRowParams rows serialize j).variant (multiRowParams rows serialize j).available
          r.publicInput ss)
        (d.simSamplerCoins i).simCoins (effective s.patches H r.publicInput.pubBytes) id
        ((d.simSamplerCoins i).tapes j) =
        .inr (some (j_sel, pub, replay)) ∧
      (pubw = ManySpend2.AspisPublication.wire serialize r.publicInput
          (ManySpend.Rpl.replacePublication
            (ManySpend.Rpl.B2c.execute (effective s.patches H) (ManySpend.Rpl.treeTasks pub)
              (finiteReader
                (publicTRPositions (decodePublic40 (publicTCReader (((d.simSamplerCoins i).tapes j) j_sel).tc)).queries)
                (((d.simSamplerCoins i).tapes j) j_sel).tr)).1
            pub)
          (publicCoins (d.simSamplerCoins i).simCoins j_sel.val).1 ∧
       ∀ qa ∈ transcriptLogX r.publicInput
           (ManySpend.Rpl.replacePublication
             (ManySpend.Rpl.B2c.execute (effective s.patches H) (ManySpend.Rpl.treeTasks pub)
               (finiteReader
                 (publicTRPositions (decodePublic40 (publicTCReader (((d.simSamplerCoins i).tapes j) j_sel).tc)).queries)
                 (((d.simSamplerCoins i).tapes j) j_sel).tr)).1
             pub)
           (publicTCReader (((d.simSamplerCoins i).tapes j) j_sel).tc),
         findPatch res.final.patches qa.1 = some (qa.2, i)) := by
  subst hj
  intro RPL res hallow hNoPF hval
  let j := Multi.lookup rows fallback r.publicInput
  let prm := multiRowParams rows serialize
  let sc := d.simSamplerCoins i
  let cc := d.simCodeCoins i
  let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
  have hpubOf : RPL.base.publicOf d.family () r = r.publicInput := rfl
  have hsamp : RPL.simulateP.sampler i () r (RPL.base.publicOf d.family () r) ss sc =
      .done ((sc.simCoins, sc.tapes), ss) :=
    rd.sampler_eq i () r r.publicInput ss sc
  have hcode : RPL.simulateP.code i () r (RPL.base.publicOf d.family () r) (sc.simCoins, sc.tapes) ss cc =
      (prm j).phases.code i () r r.publicInput (sc.simCoins, sc.tapes j) ss
        (Multi.projectSeed (MultiTable.protocols rows) j cc) :=
    rd.code_eq i () r r.publicInput (sc.simCoins, sc.tapes) ss cc
  obtain ⟨hres_final, hres_val, hall_fn⟩ :=
    pcheckedCall_sim_runFrom_of_allowed RPL d i () r st ss H s hallow hsamp hcode
  let codeRun := (plift (Public := AspisRR.Public) (Request := ManySpend.Request)
    (Publication := RplWire) (Ctx := Unit)
    (.simulator i .code)
    ((prm j).phases.code i () r r.publicInput (sc.simCoins, sc.tapes j) ss
      (Multi.projectSeed (MultiTable.protocols rows) j cc))).runFrom H s
  let s1 := codeRun.final
  let w := codeRun.result
  have hall_inst : ∀ o q a out, Aux.patch o q a out ∈ (install i w.1.2 s1).2 → out = .installed :=
    hall_fn hNoPF
  have hfp_all : ∀ qa ∈ w.1.2, findPatch res.final.patches qa.1 = some (qa.2, i) := by
    rw [hres_final]
    exact findPatch_install_all_installed i w.1.2 s1 hall_inst
  have hw_eval : w = (progEvalSim (effective s.patches H)
      ((prm j).phases.code i () r r.publicInput (sc.simCoins, sc.tapes j) ss
        (Multi.projectSeed (MultiTable.protocols rows) j cc))).2 :=
    (plift_runFrom_patches_and_value (.simulator i .code) H _ s).2
  have hcode_eq_ask : (prm j).phases.code i () r r.publicInput (sc.simCoins, sc.tapes j) ss
      (Multi.projectSeed (MultiTable.protocols rows) j cc) =
      .ask r.publicInput.pubBytes (fun dig =>
        ManySpend.Rpl.adapterProgram pivot (prm j).g (prm j).base (prm j).words
          (prm j).layout (prm j).tower (prm j).ext (prm j).terminal (prm j).queryPoint
          (prm j).foldPoint (prm j).earlyGuard (prm j).traceGuard (prm j).guard4
          (prm j).serialize (prm j).variant (prm j).available
          r.publicInput ss sc.simCoins (sc.tapes j) dig) := rfl
  rw [hcode_eq_ask] at hw_eval
  have hw_eval2 : w = (progEvalSim (effective s.patches H)
      (ManySpend.Rpl.adapterProgram pivot (prm j).g (prm j).base (prm j).words
        (prm j).layout (prm j).tower (prm j).ext (prm j).terminal (prm j).queryPoint
        (prm j).foldPoint (prm j).earlyGuard (prm j).traceGuard (prm j).guard4
        (prm j).serialize (prm j).variant (prm j).available
        r.publicInput ss sc.simCoins (sc.tapes j) (effective s.patches H r.publicInput.pubBytes))).2 :=
    hw_eval
  cases ho : callDraw pivot (prm j).g (prm j).base (prm j).words (prm j).layout
      (prm j).tower (prm j).ext (prm j).terminal (prm j).queryPoint (prm j).foldPoint
      (prm j).earlyGuard (prm j).traceGuard (prm j).guard4
      (adapterView (prm j).variant (prm j).available r.publicInput ss)
      sc.simCoins (effective s.patches H r.publicInput.pubBytes) id (sc.tapes j) with
  | inl _ =>
    exfalso
    rw [hres_val] at hval
    change w.1.1 = some pubw at hval
    rw [hw_eval2] at hval
    unfold ManySpend.Rpl.adapterProgram at hval
    dsimp only at hval
    rw [ho] at hval
    simp only [progEvalSim, ManySpend.PublicSampler.adapterResult, ho, wireReply] at hval
    cases hval
  | inr opt =>
    cases opt with
    | none =>
      exfalso
      rw [hres_val] at hval
      change w.1.1 = some pubw at hval
      rw [hw_eval2] at hval
      unfold ManySpend.Rpl.adapterProgram at hval
      dsimp only at hval
      rw [ho] at hval
      simp only [progEvalSim, ManySpend.PublicSampler.adapterResult, ho, wireReply] at hval
      cases hval
    | some trip =>
      rcases trip with ⟨j_sel, pub, replay⟩
      let before := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader ((sc.tapes j) j_sel).tc)).queries)
        ((sc.tapes j) j_sel).tr
      let after := (ManySpend.Rpl.B2c.execute (effective s.patches H) (ManySpend.Rpl.treeTasks pub) before).1
      let pub' := ManySpend.Rpl.replacePublication after pub
      let tc := publicTCReader ((sc.tapes j) j_sel).tc
      have hw_eq : w =
          ((some (ManySpend2.AspisPublication.wire serialize r.publicInput pub'
              (publicCoins sc.simCoins j_sel.val).1),
            transcriptLogX r.publicInput pub' tc ++
              headReadsX r.publicInput (adapterView (prm j).variant (prm j).available r.publicInput ss).variant
                (effective s.patches H r.publicInput.pubBytes) (publicCoins sc.simCoins j_sel.val).1 after ++
              ManySpend.Rpl.topPatches after),
           (adapterResult pivot (prm j).g (prm j).base (prm j).words (prm j).layout
             (prm j).tower (prm j).ext (prm j).terminal (prm j).queryPoint (prm j).foldPoint
             (prm j).earlyGuard (prm j).traceGuard (prm j).guard4 (prm j).variant (prm j).available
             serialize r.publicInput ss sc.simCoins (sc.tapes j)
             (effective s.patches H r.publicInput.pubBytes)).2) := by
        rw [hw_eval2]
        unfold ManySpend.Rpl.adapterProgram
        dsimp only
        rw [ho, progEvalSim_bind]
        obtain ⟨_, hresTR⟩ := progEvalSim_readTasks (effective s.patches H) (ManySpend.Rpl.treeTasks pub) before
        rw [hresTR]
        rfl
      have hpubw_eq : pubw = ManySpend2.AspisPublication.wire serialize r.publicInput pub'
          (publicCoins sc.simCoins j_sel.val).1 := by
        rw [hres_val] at hval
        change w.1.1 = some pubw at hval
        rw [hw_eq] at hval
        exact (Option.some.inj hval).symm
      refine ⟨j_sel, pub, replay, ho, hpubw_eq, ?_⟩
      intro qa hqa
      have hqa_mem : qa ∈ w.1.2 := by
        rw [hw_eq]
        dsimp only
        exact List.mem_append_left _ (List.mem_append_left _ hqa)
      exact hfp_all qa hqa_mem

/-- Per-call dynamic agreement lemma: when an allowed simulated call of `MultiRpl.provider`
returns `some pubw` with no `ProgrammingFailure`, the post-call state `(effective res.final.patches H,
S ∪ patchAddrSet res.final.patches)` agrees with `transcriptLogX` of a `CompactPrepRecordsOK`
publication `pub'` whose compact proof bytes match `pubw.proofBytes`. -/
theorem pcheckedCall_sim_agrees_of_no_pf
    (schedule : List CompiledPayment) (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun j => (compiledRows schedule j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows schedule)))
    (i : Nat) (r : ManySpend.Request) (st ss : WalletStore)
    (H : Bytes → State) (s : OracleState Bytes State) (S : Finset Bytes)
    (pubw : RplWire) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let res := (pcheckedCall RPL .simulated d i () r st ss).runFrom H s
    RPL.base.allowed () r →
    NoPFJournal res.journal →
    res.result.1 = some pubw →
    let j := Multi.lookup rows fallback r.publicInput
    let c := schedule[j.val]'j.isLt
    ∃ (pub' : PVSim.Causal.Publication) (tc : Reader40),
      CompactPrepRecordsOK pub'.records ∧
      pubw.proofBytes = serialize pub' ∧
      AgreesWithTranscriptLog (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) pub' tc
        (effective res.final.patches H) (S ∪ patchAddrSet res.final.patches) := by
  intro rows serialize RPL res hallow hNoPF hval j c
  have hx_eq : r.publicInput = Compile.sourcePublic (I3.publicOf32 c.payment c.compiled) := by
    have hj : j = entry r.note := Multi.allowed_lookup rows fallback entry distinct r hallow
    have hx : r.publicInput = (rows j).publicInput := by rw [hallow.2, hj]
    exact hx
  have hdec := pcheckedCall_sim_decomp_of_no_pf (F' := F) (E' := E) rows fallback entry side
    initial simInitial cost charges serialize exposed d i r st ss H s pubw j rfl hallow hNoPF hval
  rcases hdec with ⟨j_sel, pub, replay, ho, hpubw_eq, hfp_tr⟩
  let sc := d.simSamplerCoins i
  let before := finiteReader
    (publicTRPositions (decodePublic40 (publicTCReader ((sc.tapes j) j_sel).tc)).queries)
    ((sc.tapes j) j_sel).tr
  let after := (ManySpend.Rpl.B2c.execute (effective s.patches H) (ManySpend.Rpl.treeTasks pub) before).1
  let pub' := ManySpend.Rpl.replacePublication after pub
  let tc := publicTCReader ((sc.tapes j) j_sel).tc
  have hrec : CompactPrepRecordsOK pub.records :=
    compactPrepRecordsOK_of_callDraw schedule j _ sc.simCoins _ (sc.tapes j) j_sel pub replay ho
  have hrec' : CompactPrepRecordsOK pub'.records := hrec
  refine ⟨pub', tc, hrec', by rw [hpubw_eq]; rfl, ?_⟩
  intro qa hqa
  rw [← hx_eq] at hqa
  have hfp := hfp_tr qa hqa
  refine ⟨Finset.mem_union_right S
    ((findPatch_isSome_iff_mem_patchAddrSet qa.1 res.final.patches).mp (by rw [hfp]; rfl)), ?_⟩
  unfold effective
  rw [hfp]

/-- Combining `pcheckedCall_sim_agrees_of_no_pf` with `viewMatchesPub_of_preparePackedParse` and
`walletPostProg7_freshNonDead_le_7`: immediately after an allowed simulated call returning `some pubw`
with no `ProgrammingFailure`, `walletPostProg7 hmapQ c.payment c.compiled (pubw, k)` makes at most
`7` fresh non-dead reads. -/
theorem walletPostProg7_freshNonDead_le_7_after_call
    (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (schedule : List CompiledPayment) (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun j => (compiledRows schedule j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows schedule)))
    (i : Nat) (r : ManySpend.Request) (st ss : WalletStore)
    (H : Bytes → State) (s : OracleState Bytes State) (S : Finset Bytes)
    (pubw : RplWire) (kTag : Nat) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let res := (pcheckedCall RPL .simulated d i () r st ss).runFrom H s
    RPL.base.allowed () r →
    NoPFJournal res.journal →
    res.result.1 = some pubw →
    let j := Multi.lookup rows fallback r.publicInput
    let c := schedule[j.val]'j.isLt
    freshNonDeadPairs (S ∪ patchAddrSet res.final.patches)
      (progReadPairs (effective res.final.patches H)
        (walletPostProg7 hmapQ c.payment c.compiled (pubw, kTag))) ≤ 7 := by
  intro rows serialize RPL res hallow hNoPF hval j c
  obtain ⟨pub', tc, hrec', hbytes, hag⟩ :=
    pcheckedCall_sim_agrees_of_no_pf schedule fallback entry distinct side initial simInitial
      cost charges exposed d i r st ss H s S pubw hallow hNoPF hval
  refine walletPostProg7_freshNonDead_le_7 hmapQ c.payment c.compiled (pubw, kTag)
    (effective res.final.patches H) (S ∪ patchAddrSet res.final.patches)
    (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) pub' tc ?_ hag
  intro rawSlice v hraw hparse
  have hmap : rawSlice.val.map Asm.sourceByte = (compactProofVecOfPublication pub').val.map Asm.sourceByte := by
    rw [bytesToSlice_map_sourceByte pubw.proofBytes rawSlice hraw, hbytes]
    rfl
  by_cases hfit : (compactProofBytesOfPublication pub').length ≤ Usize.max
  · have hraw' : rawSlice.val.map Asm.sourceByte = compactProofBytesOfPublication pub' := by
      rw [hmap]
      exact compactProofVecOfPublication_bytes pub' hfit
    exact viewMatchesPub_of_preparePackedParse c.payment c.compiled pub' hrec' rawSlice hraw' v hparse
  · exfalso
    have hvec_nil : (compactProofVecOfPublication pub').val = [] :=
      compactProofVecOfPublication_val_nil_of_not_le pub' hfit
    rw [hvec_nil, List.map_nil] at hmap
    have hnil : rawSlice.val = [] := List.map_eq_nil_iff.mp hmap
    exact preparePackedParse_ne_ok_of_nil rawSlice v hnil hparse

/-! ## 3. Dynamic `pscheduled` Bound for `pageOutMaskWrap2 (walletPostProg7 hmapQ)` -/

private theorem umFreshLive_embed_external_nonCaller'
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (ho : (segOf o).toSeg ≠ .caller) (H : Bytes → State) :
    ∀ (p : HonestCall.Program Bytes State R) (st : Store) (ss : SimStore) (s : OracleState Bytes State)
      (S : Finset Bytes),
      umFreshLive S (marked ((embed (external P o p st ss)).runFrom H s).journal) = 0
  | .done _, _, _, _, _ => rfl
  | .ask q next, st, ss, s, S => by
    change umFreshLive S (marked ((PTrace.read o q (fun a =>
      embed (external P o (next a) (P.observeRead q a st) (P.simObserveRead q a ss)))).runFrom H s).journal) = 0
    rw [runFrom_read_eq]
    dsimp only [marked]
    rw [hitOwner_hitList_append _ _ _ _ (hitOwner_runFrom_none H _ _), marked_hitList_append]
    cases findPatch s.patches q with
    | some _ =>
      simp only [Option.map_some, umFreshLive]
      exact umFreshLive_embed_external_nonCaller' P o ho H (next _) _ _ _ S
    | none =>
      simp only [Option.map_none, umFreshLive, ho, false_and, ↓reduceIte, Nat.zero_add]
      exact umFreshLive_embed_external_nonCaller' P o ho H (next _) _ _ _ _

private theorem umFreshLive_plift_nonCaller'
    {Public Request Publication Ctx R : Type}
    (o : Origin) (ho : (segOf o).toSeg ≠ .caller) (H : Bytes → State) :
    ∀ (p : HonestCall.Program Bytes State R) (s : OracleState Bytes State) (S : Finset Bytes),
      umFreshLive S (marked ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o p).runFrom H s).journal) = 0
  | .done _, _, _ => rfl
  | .ask q next, s, S => by
    change umFreshLive S (marked ((PTrace.read o q (fun a => plift o (next a))).runFrom H s).journal) = 0
    rw [runFrom_read_eq]
    dsimp only [marked]
    rw [hitOwner_hitList_append _ _ _ _ (hitOwner_runFrom_none H _ _), marked_hitList_append]
    cases findPatch s.patches q with
    | some _ =>
      simp only [Option.map_some, umFreshLive]
      exact umFreshLive_plift_nonCaller' o ho H (next _) _ S
    | none =>
      simp only [Option.map_none, umFreshLive, ho, false_and, ↓reduceIte, Nat.zero_add]
      exact umFreshLive_plift_nonCaller' o ho H (next _) _ _

private theorem umFreshLive_pcheckedCall_sim'
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Bytes State Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Bytes → State) (s : OracleState Bytes State) (S : Finset Bytes) :
    umFreshLive S (marked ((pcheckedCall RP .simulated d i c r st ss).runFrom H s).journal) = 0 := by
  simp only [pcheckedCall, PTrace.runFrom, marked, umFreshLive]
  split
  · simp only [PTrace.runFrom, marked, umFreshLive, simPhaseCall]
    rw [runFrom_bind]
    dsimp only
    rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
    simp only [PTrace.runFrom, marked, umFreshLive, Nat.zero_add]
    rw [runFrom_bind]
    dsimp only
    rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
    rw [umFreshLive_plift_nonCaller' (.simulator i .sampler) (by simp [segOf, CASeg.toSeg]) H, Nat.zero_add]
    simp only [PTrace.runFrom, marked, umFreshLive]
    rw [runFrom_bind]
    dsimp only
    rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
    rw [umFreshLive_plift_nonCaller' (.simulator i .code) (by simp [segOf, CASeg.toSeg]) H, Nat.zero_add]
    simp only [PTrace.runFrom]
    rw [marked_append_of_hitOwner_none _ _ rfl, marked_map_inr, List.nil_append]
    simp only [marked, umFreshLive]
  · simp only [PTrace.runFrom, marked, umFreshLive]

private theorem umFreshLive_campInlineProgFuel_le_noPF
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (fallbackVal : R) (c : Ctx) (i j o : Nat) :
    ∀ (fuel : Nat) (p : HonestCall.Program Bytes State R)
      (cont : R → Campaign Public Witness Request Publication Bytes State Ctx)
      (q : Nat)
      (_hcont : ∀ r st ss s S,
        NoPFJournal ((pscheduled RP E (fun _ => .simulated) d (cont r) c st ss i j o).runFrom H s).journal →
        umFreshLive S (marked ((pscheduled RP E (fun _ => .simulated) d (cont r) c st ss i j o).runFrom H s).journal) ≤ q)
      (st : Store) (ss : SimStore)
      (s : OracleState Bytes State) (S : Finset Bytes),
      NoPFJournal ((pscheduled RP E (fun _ => .simulated) d (campInlineProgFuel fallbackVal fuel p cont) c st ss i j o).runFrom H s).journal →
      umFreshLive S (marked ((pscheduled RP E (fun _ => .simulated) d (campInlineProgFuel fallbackVal fuel p cont) c st ss i j o).runFrom H s).journal) ≤
        freshNonDeadPairs (S ∪ patchAddrSet s.patches) (progReadPairsFuel fuel (effective s.patches H) p) + q
  | fuel, .done r, cont, q, hcont, st, ss, s, S, hnpf => by
    cases fuel <;>
    · simp only [campInlineProgFuel, progReadPairsFuel, freshNonDeadPairs, Nat.zero_add] at hnpf ⊢
      exact hcont r st ss s S hnpf
  | 0, .ask _ _, cont, q, hcont, st, ss, s, S, hnpf => by
    simp only [campInlineProgFuel, progReadPairsFuel, freshNonDeadPairs, Nat.zero_add] at hnpf ⊢
    exact hcont fallbackVal st ss s S hnpf
  | fuel + 1, .ask qry next, cont, q, hcont, st, ss, s, S, hnpf => by
    simp only [campInlineProgFuel, pscheduled] at hnpf ⊢
    have hnpf' := noPFJournal_of_read_cont H .requester qry _ s hnpf
    rw [runFrom_read_eq]
    dsimp only [marked]
    rw [hitOwner_hitList_append _ _ _ _ (hitOwner_runFrom_none H _ _), marked_hitList_append]
    simp only [progReadPairsFuel, freshNonDeadPairs]
    have hnext := umFreshLive_campInlineProgFuel_le_noPF RP E d H fallbackVal c i j o fuel
      (next (effective s.patches H qry)) cont q hcont
      (RP.base.observeRead qry (effective s.patches H qry) st)
      (RP.base.simObserveRead qry (effective s.patches H qry) ss)
      { s with reads := (qry, .requester) :: s.reads }
    cases hf : findPatch s.patches qry with
    | some p0 =>
      have hmem : qry ∈ patchAddrSet s.patches :=
        (findPatch_isSome_iff_mem_patchAddrSet qry s.patches).mp (by simp [hf])
      have hmemU : qry ∈ S ∪ patchAddrSet s.patches := Finset.mem_union_right S hmem
      have hins : insert qry (S ∪ patchAddrSet s.patches) = S ∪ patchAddrSet s.patches :=
        Finset.insert_eq_of_mem hmemU
      simp only [Option.map, umFreshLive, hmemU, not_true_eq_false, and_false, ↓reduceIte,
        Nat.zero_add, hins]
      exact hnext S hnpf'
    | none =>
      have hnmem : qry ∉ patchAddrSet s.patches := fun hm => by
        have := (findPatch_isSome_iff_mem_patchAddrSet qry s.patches).mpr hm
        simp [hf] at this
      have hiff : qry ∉ S ∪ patchAddrSet s.patches ↔ qry ∉ S := by
        simp [hnmem]
      have hins : insert qry S ∪ patchAddrSet s.patches = insert qry (S ∪ patchAddrSet s.patches) := by
        ext x; simp [or_left_comm, or_comm]
      have hseg : (segOf Origin.requester).toSeg = .caller := rfl
      have hnv : (CSeg.caller = CSeg.verifier) = False := by decide
      simp only [Option.map, umFreshLive, hseg, hnv, true_and, ↓reduceIte, hiff]
      have ih := hnext (insert qry S) hnpf'
      dsimp only at ih
      rw [hins] at ih
      omega

private theorem umFreshLive_askProg_le_noPF
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (c : Ctx) (i j o : Nat) :
    ∀ {q1 q2 : Nat} (p : HonestCall.Program Bytes State R)
      (cont : R → Campaign Public Witness Request Publication Bytes State Ctx),
      ProgReadsBounded q1 p →
      (∀ r st ss s S,
        NoPFJournal ((pscheduled RP E (fun _ => .simulated) d (cont r) c st ss i j o).runFrom H s).journal →
        umFreshLive S (marked ((pscheduled RP E (fun _ => .simulated) d (cont r) c st ss i j o).runFrom H s).journal) ≤ q2) →
      ∀ (st : Store) (ss : SimStore)
        (s : OracleState Bytes State) (S : Finset Bytes),
        NoPFJournal ((pscheduled RP E (fun _ => .simulated) d (askProg p cont) c st ss i j o).runFrom H s).journal →
        umFreshLive S (marked ((pscheduled RP E (fun _ => .simulated) d (askProg p cont) c st ss i j o).runFrom H s).journal) ≤
          q1 + q2
  | q1, q2, .done r, cont, _, hcont, st, ss, s, S, hnpf =>
      (hcont r st ss s S hnpf).trans (Nat.le_add_left q2 q1)
  | 0, _, .ask _ _, _, hp, _, _, _, _, _, _ => False.elim hp
  | q1 + 1, q2, .ask qry next, cont, hp, hcont, st, ss, s, S, hnpf => by
      simp only [askProg, pscheduled] at hnpf ⊢
      have hnpf' := noPFJournal_of_read_cont H .requester qry _ s hnpf
      rw [runFrom_read_eq]
      dsimp only [marked]
      rw [hitOwner_hitList_append _ _ _ _ (hitOwner_runFrom_none H _ _), marked_hitList_append]
      have hih := umFreshLive_askProg_le_noPF RP E d H c i j o (next (effective s.patches H qry)) cont
        (hp (effective s.patches H qry)) hcont
        (RP.base.observeRead qry (effective s.patches H qry) st)
        (RP.base.simObserveRead qry (effective s.patches H qry) ss)
        { s with reads := (qry, .requester) :: s.reads }
      cases findPatch s.patches qry with
      | some _ =>
        simp only [Option.map, umFreshLive]
        have h1 := hih S hnpf'
        omega
      | none =>
        simp only [Option.map, umFreshLive]
        have h1 := hih (if (segOf Origin.requester).toSeg = .verifier then S else insert qry S) hnpf'
        by_cases hc : (segOf Origin.requester).toSeg = .caller ∧ ¬ DeadAddr NodeDec qry ∧ qry ∉ S
        · rw [if_pos hc]; omega
        · rw [if_neg hc]; omega

private theorem inlineFree_inlineProgFuel_l' {Public W Request Publication Sub Q A Ctx R : Type}
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication))
    (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Q A R)
      (cont : R → OwnCampaign Public W Request Publication Sub Q A Ctx)
      (c : Ctx) (o : Nat),
      inlineFree contextStep own (inlineProgFuel fallbackVal fuel p cont) c o =
        ctxInlineProgFuel fallbackVal fuel p (fun r => inlineFree contextStep own (cont r) c o)
  | fuel, .done _, _, _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _, _, _ => rfl
  | fuel + 1, .ask q next, cont, c, o => by
    simp only [inlineProgFuel, inlineFree, ctxInlineProgFuel]
    congr 1; funext a
    exact inlineFree_inlineProgFuel_l' contextStep own fallbackVal fuel (next a) cont c o

private theorem untagCtx_ctxInlineProgFuel_l' {Sub Ctx R : Type}
    (tag : State → Nat) (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Bytes State R)
      (cont : R → CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx),
      untagCtx tag (ctxInlineProgFuel fallbackVal fuel p cont) =
        ctxInlineProgFuel fallbackVal fuel p (fun r => untagCtx tag (cont r))
  | fuel, .done _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _ => rfl
  | fuel + 1, .ask q next, cont => by
    simp only [ctxInlineProgFuel, untagCtx]
    congr 1; funext a
    exact untagCtx_ctxInlineProgFuel_l' tag fallbackVal fuel (next a) cont

private theorem toModel_ctxInlineProgFuel_l' {Public W Request Publication Sub Q A Ctx R : Type}
    (pubOf : Sub → Publication) (adm : Sub → Bool) (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Q A R)
      (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx),
      toModel (Witness := W) pubOf adm (ctxInlineProgFuel fallbackVal fuel p cont) =
        campInlineProgFuel fallbackVal fuel p (fun r => toModel (Witness := W) pubOf adm (cont r))
  | fuel, .done _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _ => rfl
  | fuel + 1, .ask q next, cont => by
    simp only [ctxInlineProgFuel, toModel, campInlineProgFuel]
    congr 1; funext a
    exact toModel_ctxInlineProgFuel_l' pubOf adm fallbackVal fuel (next a) cont

private theorem toModel_inlineCtxProg_l' {Public W Request Publication Sub Q A Ctx R : Type}
    (pubOf : Sub → Publication) (adm : Sub → Bool) :
    ∀ (p : HonestCall.Program Q A R)
      (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx),
      toModel (Witness := W) pubOf adm (inlineCtxProg p cont) =
        askProg p (fun r => toModel (Witness := W) pubOf adm (cont r))
  | .done _, _ => rfl
  | .ask q next, cont => by
    simp only [inlineCtxProg, toModel, askProg]
    congr 1; funext a
    exact toModel_inlineCtxProg_l' pubOf adm (next a) cont

private theorem untagCtx_inlineCtxProg_l' {Sub Ctx R : Type}
    (tag : State → Nat) :
    ∀ (p : HonestCall.Program Bytes State R)
      (cont : R → CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx),
      untagCtx tag (inlineCtxProg p cont) =
        inlineCtxProg p (fun r => untagCtx tag (cont r))
  | .done _, _ => rfl
  | .ask q next, cont => by
    simp only [inlineCtxProg, untagCtx]
    congr 1; funext a
    exact untagCtx_inlineCtxProg_l' tag (next a) cont

private theorem inlineFree_ctxToOwn_l' {Public W Request Publication Sub Q A Ctx : Type}
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication)) :
    ∀ (C : CtxCampaign Public Request Publication Sub Q A Ctx) (c : Ctx) (o : Nat),
      inlineFree contextStep own (ctxToOwn C) c o = C
  | .stop _, _, _ => rfl
  | .ask q next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1; funext a
    exact inlineFree_ctxToOwn_l' contextStep own (next a) c o
  | .call r deliver next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1; funext y
    exact inlineFree_ctxToOwn_l' contextStep own (next y) c o
  | .submit code next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1; funext v
    exact inlineFree_ctxToOwn_l' contextStep own (next v) c o
  | .advance prop next, c, o => by
    simp only [ctxToOwn, inlineFree]
    exact congrArg (CtxCampaign.advance prop) (inlineFree_ctxToOwn_l' contextStep own next (contextStep c prop) o)

private theorem pscheduled_sim_with_oracle
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) :
    ∀ (C : Campaign Public Witness Request Publication Bytes State Ctx)
      (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      pscheduled RP E (fun _ => .simulated) { d with oracle := H } C c st ss i j o =
        pscheduled RP E (fun _ => .simulated) d C c st ss i j o
  | .stop _, _, _, _, _, _, _ => rfl
  | .ask q next, c, st, ss, i, j, o => by
    simp only [pscheduled]; congr 1; funext a
    exact pscheduled_sim_with_oracle RP E d H (next a) c _ _ i j o
  | .call r deliver next, c, st, ss, i, j, o => by
    simp only [pscheduled, pcheckedCall]; congr 1; funext z; congr 1
    exact pscheduled_sim_with_oracle RP E d H (next _) c _ _ (i + 1) j o
  | .prove x w next, c, st, ss, i, j, o => by
    simp only [pscheduled]; congr 1; funext z; congr 1
    exact pscheduled_sim_with_oracle RP E d H (next _) c _ _ i j (o + 1)
  | .submit code next, c, st, ss, i, j, o => by
    simp only [pscheduled]; congr 1; funext z; congr 1; funext v; congr 1
    exact pscheduled_sim_with_oracle RP E d H (next _) c _ _ i (j + 1) o
  | .advance prop next, c, st, ss, i, j, o => by
    simp only [pscheduled]; congr 1
    exact pscheduled_sim_with_oracle RP E d H next _ st ss i j o

private theorem truncateReply_eq_some {cap : Nat} {rep : Reply WireI} {w : WireI}
    (h : truncateReply cap rep = some w) : rep = some w := by
  cases rep with
  | none => cases h
  | some p =>
    rcases p with ⟨pub, k⟩
    by_cases hlt : k < cap
    · simp only [truncateReply, hlt, ↓reduceIte] at h
      exact h
    · simp only [truncateReply, hlt, ↓reduceIte] at h
      cases h

private theorem umFreshLive_pscheduled_pageOutMaskWrap2_le_7
    {W UA : Type}
    (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (schedule : List CompiledPayment) (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun j => (compiledRows schedule j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (tagFn : State → Nat)
    (pubOf : EntryContext → RplWire) (adm : EntryContext → Bool)
    (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows schedule)))
    (H : Bytes → State) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI) :=
      fun c w => walletPostProg7 hmapQ c.payment c.compiled w
    ∀ (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (q k n idx oIn : Nat) (u : UA)
      (st ss : WalletStore) (i j oPs : Nat) (s : OracleState Bytes State) (S : Finset Bytes),
      OwnCampBounded own q k n A →
      NoPFJournal ((pscheduled RPL Env (fun _ => .simulated) d
        (toModel (Witness := ManySpend.Witness F) pubOf adm
          (untagCtx tagFn
            (inlineFree (fun _ _ => ()) own
              (pageOutMaskWrap2 postProg schedule fallback RPL.base.allowed RPL.base.allowedDecidable
                rngCap aC ioOk ioNext A idx u)
              () oIn)))
        () st ss i j oPs).runFrom H s).journal →
      umFreshLive S (marked ((pscheduled RPL Env (fun _ => .simulated) d
        (toModel (Witness := ManySpend.Witness F) pubOf adm
          (untagCtx tagFn
            (inlineFree (fun _ _ => ()) own
              (pageOutMaskWrap2 postProg schedule fallback RPL.base.allowed RPL.base.allowedDecidable
                rngCap aC ioOk ioNext A idx u)
              () oIn)))
        () st ss i j oPs).runFrom H s).journal) ≤
        q + 7 * n := by
  intro rows serialize RPL Env postProg A
  induction A with
  | stop bOut =>
    intro q k n idx oIn u st ss i j oPs s S _ _
    simp [pageOutMaskWrap2, inlineFree, untagCtx, toModel, pscheduled, PTrace.runFrom, marked, umFreshLive]
  | ask qry next ih =>
    intro q k n idx oIn u st ss i j oPs s S hB hnpf
    cases q with
    | zero => exact False.elim hB
    | succ q' =>
      simp only [pageOutMaskWrap2, inlineFree, untagCtx, toModel, pscheduled] at hnpf ⊢
      have hnpf' := noPFJournal_of_read_cont H .requester qry _ s hnpf
      rw [runFrom_read_eq]
      dsimp only [marked]
      rw [hitOwner_hitList_append _ _ _ _ (hitOwner_runFrom_none H _ _), marked_hitList_append]
      cases findPatch s.patches qry with
      | some _ =>
        simp only [Option.map, umFreshLive]
        have h1 := ih (effective s.patches H qry) q' k n idx oIn u
          (RPL.base.observeRead qry (effective s.patches H qry) st)
          (RPL.base.simObserveRead qry (effective s.patches H qry) ss)
          i j oPs { s with reads := (qry, .requester) :: s.reads } S (hB _) hnpf'
        omega
      | none =>
        simp only [Option.map, umFreshLive]
        have h1 := ih (effective s.patches H qry) q' k n idx oIn u
          (RPL.base.observeRead qry (effective s.patches H qry) st)
          (RPL.base.simObserveRead qry (effective s.patches H qry) ss)
          i j oPs { s with reads := (qry, .requester) :: s.reads }
          (if (segOf Origin.requester).toSeg = .verifier then S else insert qry S) (hB _) hnpf'
        by_cases hc : (segOf Origin.requester).toSeg = .caller ∧ ¬ DeadAddr NodeDec qry ∧ qry ∉ S
        · rw [if_pos hc]; omega
        · rw [if_neg hc]; omega
  | call r deliver next ih =>
    intro q k n idx oIn u st ss i j oPs s S hB hnpf
    cases n with
    | zero => exact False.elim hB
    | succ n' =>
      unfold pageOutMaskWrap2 at hnpf ⊢
      by_cases hallow_dec : @decide (RPL.base.allowed () r) (RPL.base.allowedDecidable () r) = true
      · have hallow : RPL.base.allowed () r := of_decide_eq_true hallow_dec
        simp only [hallow_dec, ↓reduceIte, inlineFree, untagCtx, toModel, pscheduled] at hnpf ⊢
        rw [runFrom_bind] at hnpf ⊢
        dsimp only at hnpf ⊢
        obtain ⟨hnpf_call, hnpf_rest⟩ := noPFJournal_append hnpf
        have hnpf_cont := noPFJournal_of_cons_inl hnpf_rest
        rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
        rw [umFreshLive_pcheckedCall_sim' RPL d i () r st ss H s S, Nat.zero_add]
        simp only [PTrace.runFrom, marked, umFreshLive]
        set callRes := (pcheckedCall RPL .simulated d i () r st ss).runFrom H s with hcallRes_def
        set S_after := S ∪ umNonVerSet (marked callRes.journal)
        -- Case split directly on `callRes.result.1`
        cases hcv : callRes.result.1 with
        | none =>
          simp only [hcv, Option.map_some, Option.map_none, truncateReply] at hnpf_cont ⊢
          have h1 := ih (if deliver then some none else none) q k n' (idx + 1) oIn _
            callRes.result.2.1 callRes.result.2.2 (i + 1) j oPs callRes.final S_after (hB _) hnpf_cont
          omega
        | some pubw =>
          by_cases hlt : tagFn pubw.usedKey < min (min (rngCap idx) aC) (storeCapFrom ioOk ioNext 8 u)
          · simp only [hcv, Option.map_some, truncateReply, hlt, ↓reduceIte] at hnpf_cont ⊢
            let jRow := Multi.lookup rows fallback r.publicInput
            let cRow := schedule[jRow.val]'jRow.isLt
            rw [inlineFree_inlineProgFuel_l', untagCtx_ctxInlineProgFuel_l', toModel_ctxInlineProgFuel_l'] at hnpf_cont ⊢
            have hpost7 : freshNonDeadPairs (S_after ∪ patchAddrSet callRes.final.patches)
                (progReadPairs (effective callRes.final.patches H) (postProg cRow (pubw, tagFn pubw.usedKey))) ≤ 7 := by
              rw [hcallRes_def]
              exact walletPostProg7_freshNonDead_le_7_after_call hmapQ schedule fallback entry distinct
                side initial simInitial cost charges exposed d i r st ss H s S_after pubw (tagFn pubw.usedKey)
                hallow hnpf_call hcv
            have hfuel := umFreshLive_campInlineProgFuel_le_noPF RPL Env d H none () (i + 1) j oPs
              pubFinishQueriesCore (postProg cRow (pubw, tagFn pubw.usedKey)) _ (q + 7 * n')
              (fun visPage st' ss' s' S' hnpf' =>
                ih (if deliver then some visPage else none) q k n' (idx + 1) oIn _
                  st' ss' (i + 1) j oPs s' S' (hB _) hnpf')
              callRes.result.2.1 callRes.result.2.2 callRes.final S_after hnpf_cont
            have hle7 := (freshNonDeadPairs_fuel_le pubFinishQueriesCore (effective callRes.final.patches H)
              (S_after ∪ patchAddrSet callRes.final.patches) (postProg cRow (pubw, tagFn pubw.usedKey))).trans hpost7
            exact hfuel.trans ((Nat.add_le_add_right hle7 _).trans (by omega))
          · simp only [hcv, Option.map_some, truncateReply, hlt, ↓reduceIte] at hnpf_cont ⊢
            have h1 := ih (if deliver then some none else none) q k n' (idx + 1) oIn _
              callRes.result.2.1 callRes.result.2.2 (i + 1) j oPs callRes.final S_after (hB _) hnpf_cont
            omega
      · have hallow_f : @decide (RPL.base.allowed () r) (RPL.base.allowedDecidable () r) = false :=
          Bool.eq_false_iff.mpr hallow_dec
        simp only [hallow_f, Bool.false_eq_true, ↓reduceIte, inlineFree, untagCtx, toModel, pscheduled] at hnpf ⊢
        rw [runFrom_bind] at hnpf ⊢
        dsimp only at hnpf ⊢
        obtain ⟨_, hnpf_rest⟩ := noPFJournal_append hnpf
        have hnpf_cont := noPFJournal_of_cons_inl hnpf_rest
        rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
        rw [umFreshLive_pcheckedCall_sim' RPL d i () r st ss H s S, Nat.zero_add]
        simp only [PTrace.runFrom, marked, umFreshLive]
        have h1 := ih _ q k n' idx oIn u _ _ (i + 1) j oPs _
          (S ∪ umNonVerSet (marked ((pcheckedCall RPL .simulated d i () r st ss).runFrom H s).journal))
          (hB _) hnpf_cont
        exact h1.trans (by omega)
  | prove x w next ih =>
    intro q k n idx oIn u st ss i j oPs s S hB hnpf
    rcases hB with ⟨q1, q2, hle, hown, hnext⟩
    simp only [pageOutMaskWrap2, inlineFree] at hnpf ⊢
    rw [untagCtx_inlineCtxProg_l', toModel_inlineCtxProg_l'] at hnpf ⊢
    have h1 := umFreshLive_askProg_le_noPF RPL Env d H () i j oPs (own oIn () x w) _ (hown oIn ())
      (fun rep st' ss' s' S' hnpf' =>
        ih rep q2 k n idx (oIn + 1) u st' ss' i j oPs s' S' (hnext rep) hnpf')
      st ss s S hnpf
    exact h1.trans (by omega)
  | submit code next ih =>
    intro q k n idx oIn u st ss i j oPs s S hB hnpf
    cases k with
    | zero => exact False.elim hB
    | succ k' =>
      rcases hB with ⟨q1, q2, hle, hcode, hnext⟩
      simp only [pageOutMaskWrap2, inlineFree, untagCtx, toModel] at hnpf ⊢
      have h1 := umFreshLive_askProg_le_noPF RPL Env d H () i j oPs code _ hcode
        (fun sSub st' ss' s' S' hnpf' => by
          simp only [pscheduled] at hnpf' ⊢
          rw [runFrom_bind] at hnpf' ⊢
          dsimp only at hnpf' ⊢
          obtain ⟨_, hnpf1⟩ := noPFJournal_append hnpf'
          rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
          simp only [external, embed, PTrace.runFrom, marked, umFreshLive, Nat.zero_add]
          rw [runFrom_bind] at hnpf1 ⊢
          dsimp only at hnpf1 ⊢
          obtain ⟨_, hnpf2⟩ := noPFJournal_append hnpf1
          have hnpf3 := noPFJournal_of_cons_inl hnpf2
          rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
          rw [umFreshLive_embed_external_nonCaller' RPL.base (.verifier j) (by simp [segOf, CASeg.toSeg]) H, Nat.zero_add]
          simp only [PTrace.runFrom, marked, umFreshLive]
          exact ih _ q2 k' n idx oIn u _ _ i (j + 1) oPs _ _ (hnext _) hnpf3)
        st ss s S hnpf
      omega
  | advance prop next ih =>
    intro q k n idx oIn u st ss i j oPs s S hB hnpf
    simp only [pageOutMaskWrap2, inlineFree, untagCtx, toModel, pscheduled, PTrace.runFrom, marked, umFreshLive] at hnpf ⊢
    exact ih q k n idx oIn u st ss i j oPs s S hB (noPFJournal_of_cons_inl hnpf)

/-- **Master `hCallerFreshNoPF` Theorem for `walletPostProg7`**:
Whenever `¬ ProgrammingFailure (simJournal RPL Env () Cmod_s { d with oracle := H })`,
the coupled campaign for `pageOutMaskWrap2 (walletPostProg7 hmapQ)` makes at most
`b.work + 7 * b.calls` fresh non-dead caller queries. -/
theorem callerFreshLive_pageOutMaskWrap2_7_of_no_pf {W UA : Type}
    (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (schedule : List CompiledPayment) (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun j => (compiledRows schedule j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (tagFn : State → Nat)
    (pubOf : EntryContext → RplWire) (adm : EntryContext → Bool)
    (b : HonestCall.Budget) (u0 : UA)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA : OwnInClass own b A)
    (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows schedule)))
    (H : Bytes → State) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI) :=
      fun c w => walletPostProg7 hmapQ c.payment c.compiled w
    let A' := pageOutMaskWrap2 postProg schedule fallback RPL.base.allowed RPL.base.allowedDecidable
      rngCap aC ioOk ioNext A 0 u0
    let A_s := untag (W' := Unit) tagFn (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) pubOf adm Cctx_s
    ¬ ProgrammingFailure (simJournal RPL Env () Cmod_s { d with oracle := H }) →
    callerFreshLive ∅
      ((mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () Cmod_s d)).run (verifyI D) H) ≤
      b.work + 7 * b.calls := by
  intro rows serialize RPL Env postProg A' A_s Cctx_s Cmod_s hNoPF
  rw [run_map (ManySpend.RplPrem.toInput parse) Env.verify (verifyI D) (fun _ => rfl) H]
  rw [callerFreshLive_map_mapEntry]
  unfold coupledOf
  rw [coupleT_run Env.verify H]
  simp only [stopK, CProg.run, List.append_nil]
  rw [cjour_emitV_emitC RPL Env d H Cmod_s]
  rw [callerFreshLive_cjour_emitC]
  have hCctx_eq : Cctx_s = untagCtx tagFn (inlineFree (fun _ _ => ()) own A' () 0) :=
    inlineFree_ctxToOwn_l' (fun _ _ => ()) ownTriv _ () 0
  have hnpf0 : NoPFJournal ((pscheduled RPL Env (fun _ => .simulated) d Cmod_s ()
      RPL.base.initial RPL.base.simInitial 0 0 0).runFrom H OracleState.empty).journal := by
    have h1 := noPFJournal_of_not_pf hNoPF
    unfold simJournal pexecution pscheduledExecution at h1
    rw [pscheduled_sim_with_oracle RPL Env d H Cmod_s () RPL.base.initial RPL.base.simInitial 0 0 0] at h1
    exact h1
  dsimp only [Cmod_s] at hnpf0 ⊢
  rw [hCctx_eq] at hnpf0 ⊢
  exact umFreshLive_pscheduled_pageOutMaskWrap2_le_7 hmapQ schedule fallback entry distinct side
    initial simInitial cost charges exposed D parse rngCap aC ioOk ioNext own tagFn pubOf adm d H
    A b.work b.submissions b.calls 0 0 u0 RPL.base.initial RPL.base.simInitial 0 0 0 OracleState.empty ∅ hA hnpf0

end AspisRRPageOut3Sim7Inv

#check @AspisRRPageOut3Sim7Inv.walletPostProg7_freshNonDead_le_42
#check @AspisRRPageOut3Sim7Inv.pcheckedCall_sim_agrees_of_no_pf
#check @AspisRRPageOut3Sim7Inv.callerFreshLive_pageOutMaskWrap2_7_of_no_pf
#print axioms AspisRRPageOut3Sim7Inv.walletPostProg7_freshNonDead_le_42
#print axioms AspisRRPageOut3Sim7Inv.callerFreshLive_pageOutMaskWrap2_7_of_no_pf
end
