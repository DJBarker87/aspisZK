import PlatformWord
import CpAlignTerminalBridge
import CpAlignStage24Pub
import CpAlignEmittedBase
import R2LRepairJoinEvents
import R2LAsmRetry
import CpLinkSafety

/-!
# CpAlign Final Composition Helpers (`CpAlignFinalHelpers`)

Small modular bridge lemmas connecting `CpAlignComposed`, `CpAlignEmittedRun`,
`CpAlignModelOpen`, `CpAlignTerminalBridge`, `CpAlignStage24`, `R2LFinCompose`, and
`CpLinkSafety`:

1. `attemptInput_publicInput_eq_pub`: `(attemptInput c pc).publicInput = pub`.
2. `WR_index_variant_transfer` & `WR_index_variant_withdrawal`: `(WR c).index` and `(WR c).variant`.
3. `attemptInput_priorRecords_lt27`: all prior records of `body27` have `row < 27`.
4. `publicChecks_sourceSemantic_transfer` & `publicChecks_sourceSemantic_withdrawal`:
   `TerminalW10.PublicChecks (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled))`.
5. `retrying_pub_bounds_and_entered`: unconditionally from any `Ok rp` of
   `prover.prove_masked_retrying_from_timed_with_digest` with `PublicationSecrets` (`entered = 0`),
   `1 ≤ rp.attempts.val ∧ rp.attempts.val ≤ 8 ∧ p'.entered = rp.attempts`.
6. `finish_publication_ok_of_pack_verify`: direct `finish_publication` liveness from `pack`,
   `verify_unobserved`, `length = 55815`, and `frame_for_publication`.
7. `retrying_congr_unit_check`: congruence of `prove_masked_retrying_from_timed_with_digest`
   when two `(digest, check)` pairs agree on `prove_masked_attempt_timed_with_digest`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine AspisRefine.Semantic AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisRefine.WalletW11 AspisRefine.TransitionW11 AspisRefine.TerminalW10
open PVSim PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Causal
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PTOP.AspisPrivacyCertificate50P
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Repair PTOP.R2L.Asm
open ManySpend.Multi ManySpend.Quick
open CpLink CpLink.VerifyBridge CpTrace CpVerif.TerminalBridge

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-! ## 1. Public Input, Witness Index, and Witness Variant Alignment -/

private theorem modelByte_eq_byteAbs (b : U8) : Compile.modelByte b = AspisRefine.Semantic.byteAbs b := by
  apply Fin.ext
  simp [Compile.modelByte, AspisRefine.Semantic.byteAbs, Nat.mod_eq_of_lt b.hBounds]

theorem attemptInput_publicInput_eq_pub
    (c : CompiledPayment) (pc : PC50)
    (out : alloc.vec.Vec U8) (pub : AspisRR.Public)
    (hout : r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out))
    (hpubBytes : pub.pubBytes = out.val.map byteAbs)
    (htag : pub.tag = 2) :
    (attemptInput c pc).publicInput = pub := by
  have hbytes : (attemptInput c pc).publicInput.pubBytes = out.val.map Compile.modelByte := by
    change (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes = _
    exact Compile.source_public_bytes (I3.publicOf32 c.payment c.compiled) out hout
  have hmap : out.val.map Compile.modelByte = out.val.map byteAbs := by
    apply List.map_congr_left
    intro b _
    exact modelByte_eq_byteAbs b
  have htag0 : (attemptInput c pc).publicInput.tag = 2 := rfl
  cases hpub0 : (attemptInput c pc).publicInput with
  | mk bs0 hlen0 t0 =>
    cases pub with
    | mk bs1 hlen1 t1 =>
      rw [hpub0] at hbytes htag0
      dsimp only at hbytes htag0 hpubBytes htag
      have hbs : bs0 = bs1 := by rw [hbytes, hmap, ← hpubBytes]
      have ht : t0 = t1 := by rw [htag0, htag]
      subst hbs; subst ht; rfl

theorem WR_index_variant_transfer
    (c : CompiledPayment) (p : PoolV1PrivateTransferPublicV1)
    (hpay : c.payment = .PrivateTransfer p) :
    (WR c).index = (pubOfTransfer p c.compiled).nextPairIndex ∧
    (WR c).variant = (pubOfTransfer p c.compiled).variant := by
  constructor
  · rfl
  · change I3.modelVariantOf48 c.payment = .privateTransfer
    rw [hpay]; rfl

theorem WR_index_variant_withdrawal
    (c : CompiledPayment) (p : PoolV1WithdrawalPublicV1)
    (hpay : c.payment = .Withdrawal p) :
    (WR c).index = (pubOfWithdrawal p c.compiled).nextPairIndex ∧
    (WR c).variant = (pubOfWithdrawal p c.compiled).variant := by
  constructor
  · rfl
  · change I3.modelVariantOf48 c.payment = .withdrawal
    rw [hpay]; rfl

/-! ## 2. Prior Records `< 27` (Public Version for `CpAlignFinalComposed`) -/

theorem attemptInput_priorRecords_lt27
    (c : CompiledPayment) (pc : PC50) (H : Hash) (k : Fin 8) (st_k : Store)
    (modelPub : Publication)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k) modelPub) :
    ∀ rec ∈ priorRecords (body27 H (attemptInput27 H (attemptInput c pc) k.val st_k)
      (attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k)).2, rec.row < 27 := by
  let s := attemptInput c pc
  let s7 := attemptInput27 H s k.val st_k
  let d := attemptData7 (backbone21 s).data k.val st_k
  let o := (body27 H s7 d).2
  have hpre_store : (eval H (preludeProgram14m d (backbone21 s).publicInput)).2.outcome = .Accepted q.ready := q.accepted
  have hpad_eq : s7.padding = (rowOf c realModelGuard4).padding (restrictReady21 q.ready) := by
    change paddingAt14m H (backbone21 s) (padding21 s) d = _
    unfold paddingAt14m selectPadding14m
    rw [hpre_store]
    dsimp only [padding21]
    have hsp : s.padding = (rowOf c realModelGuard4).padding := rfl
    have hrr : restrictReady21 (restrictReady q.ready) = restrictReady21 q.ready := rfl
    rw [hsp, hrr]
  have hm4 := (prefix_materials26 H s7 d q.ready q.sem q.accepted q.semantic).1
  have h4closed := honestCode4_closed (fun _ : Unit => d) () s7.publicInput s7.history H
    s7.helper s7.padding s7.encodeC2 s7.maskSum s7.arith4
  dsimp only at h4closed
  rw [hm4] at h4closed
  obtain ⟨sc_act, hpath, h4eq⟩ := h4closed
  obtain ⟨hsc_eq, hsc_cut, hcirc_eq⟩ := stage_sumcheck27 H s7 d modelPub q
  have hsc_act_eq : sc_act = q.sc := by
    have hsum_eq := congrArg Prod.snd (sumcheckCode_path _ _ _ _ _ _ _ _ _ hpath)
    dsimp only at hsum_eq
    exact hsum_eq.symm.trans hsc_eq.symm
  subst hsc_act_eq
  have ho_prior : o.priorResult = finishCircle4
      (eval H (honestCode3 (fun _ : Unit => d) () s7.publicInput s7.history
        s7.helper s7.padding s7.encodeC2 s7.maskSum)).2 q.sc q.circ := by
    have h6 := six_priorResult26 H s7 d
    change o.priorResult = _ at h6
    rw [h6, h4eq]
    simp only [closedSuffix4, hsc_cut]
    have hcir_ev := congrArg Prod.snd (circleCode_eval s7.arith4
      (s7.arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
      s7.publicInput H q.sc.cursor)
    dsimp only at hcir_ev
    rw [← hcir_ev, ← hcirc_eq]
  have hjcall := honestCode3_val_eq_call3 s H st_k
    (eval H (preludeProgram14m d s.publicInput)).2.store k.val q.ready q.accepted rfl
  have hinv := stage8_rows_invariants_of_accepted c realModelGuard4 s.publicInput H
    (received (eval H (preludeProgram14m d s.publicInput)).1) s.history (nonceId d.coins.1)
    d.coins (eval H (preludeProgram14m d s.publicInput)).2.store q.ready
    (eval H (preludeProgram14m d s.publicInput)).2.trace
    (backbone21 s).encodeC2 (backbone21 s).maskSum q.sem
    (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)
    o.opening
    (by
      have hsem := q.semantic
      unfold semanticRun26 at hsem
      dsimp only at hsem
      rw [hpad_eq] at hsem
      exact hsem)
    (by
      have hcut' : (eval H (sumcheckCode s7.arith4
          (s7.arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
          q.sem s7.publicInput 10 0
          (initialCursor4 s7.arith4
            (s7.arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
            q.sem))).2.cut = none := by
        rw [← hsc_eq]; exact hsc_cut
      exact hcut')
  have hr4_eq : o.priorResult =
      finishCircle4
        (call3 s.publicInput s.history (received (eval H (preludeProgram14m d s.publicInput)).1)
          (eval H (preludeProgram14m d s.publicInput)).2.trace.length
          (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
            (eval H (preludeProgram14m d s.publicInput)).2.store q.ready
            (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) q.ready) 18)).2)
            ((eval H (preludeProgram14m d s.publicInput)).2.trace.map EEvent.read ++
              (eval H (treeCode s.publicInput (input (nonceId d.coins.1) q.ready) 18)).2.events.map
                (fun e => .structured (relocate (eval H (preludeProgram14m d s.publicInput)).2.trace.length e)))
            (rowOf c realModelGuard4).helper
            (Semantic.applyPadding ((rowOf c realModelGuard4).padding (restrictReady21 q.ready)))
            (backbone21 s).encodeC2 (backbone21 s).maskSum)).2)
        (eval H (sumcheckCode (backbone21 (rowOf c realModelGuard4)).arith4
          ((backbone21 (rowOf c realModelGuard4)).arith4.columns
            (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
          q.sem s.publicInput 10 0
          (initialCursor4 (backbone21 (rowOf c realModelGuard4)).arith4
            ((backbone21 (rowOf c realModelGuard4)).arith4.columns
              (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
            q.sem))).2
        (eval H (circleCode (backbone21 (rowOf c realModelGuard4)).arith4
          ((backbone21 (rowOf c realModelGuard4)).arith4.columns
            (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
          s.publicInput
          (eval H (sumcheckCode (backbone21 (rowOf c realModelGuard4)).arith4
            ((backbone21 (rowOf c realModelGuard4)).arith4.columns
              (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
            q.sem s.publicInput 10 0
            (initialCursor4 (backbone21 (rowOf c realModelGuard4)).arith4
              ((backbone21 (rowOf c realModelGuard4)).arith4.columns
                (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
              q.sem))).2.cursor)).2 := by
    rw [ho_prior, hcirc_eq, hsc_eq]
    have hjc : (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
        s.helper s7.padding (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 = _ := hjcall
    change finishCircle4 (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
        s.helper s7.padding (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 _ _ = _
    rw [hjc]
    have hmp : Model.modelPad s H st_k k.val = (rowOf c realModelGuard4).padding (restrictReady21 q.ready) := hpad_eq
    have hd_eq : Model.modelAttemptData s k.val st_k = d := rfl
    have hh_eq : s.helper = (rowOf c realModelGuard4).helper := rfl
    have ha4_eq : s7.arith4 = (backbone21 (rowOf c realModelGuard4)).arith4 := rfl
    have hsp_eq : s7.publicInput = s.publicInput := rfl
    rw [hmp, hd_eq, hh_eq, ha4_eq, hsp_eq]
  have hlt_rows : ∀ z ∈ o.priorResult.rows, z.row < 27 := by
    rw [hr4_eq]; exact hinv.1
  exact priorRecords_rows_lt27 o hlt_rows

/-! ## 3. `TerminalW10.PublicChecks` on `trSemanticPublic (CompileB.sourceSemantic ...)` -/

private theorem late_append_index_facts_fh
    (records : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_builder.CopyRecords)
    (snapshot : PoolV1PairLiveSnapshotV1)
    (op : Array ProverAspis.aspis_core.field.M31 8#usize)
    (afterstate : ProverAspis.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (h : late_append records snapshot op = ok (.Ok afterstate)) :
    snapshot.sequence = snapshot.next_pair_index ∧
    snapshot.next_pair_index.val < 1048576 ∧
    afterstate.next_pair_index.val = snapshot.next_pair_index.val + 1 := by
  unfold late_append at h
  split at h; · cases Result.ok_injective h
  rename_i hseq_ne
  have hseq : snapshot.sequence = snapshot.next_pair_index :=
    UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hseq_ne)
  obtain ⟨empty, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
  unfold core.result.Result.map_err at hr1
  rcases r with val0 | e0
  swap; · obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1; cases Result.ok_injective hr1
  have hval_eq : val0 = val := core.result.Result.Ok.inj (Result.ok_injective hr1); subst hval_eq
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.from_parts_with_empty_roots at hr
  obtain ⟨rfp, hrfp, hr⟩ := I1.bind_returns _ _ _ hr
  rcases rfp with vim | ef; swap; · cases Result.ok_injective hr
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.into_inner at hr
  simp only [bind_ok] at hr
  have hval_def : vim.inner = val0 := core.result.Result.Ok.inj (Result.ok_injective hr)
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts at hrfp
  obtain ⟨rv, hrv, hrfp⟩ := I1.bind_returns _ _ _ hrfp
  rcases rv with ⟨⟩ | ev
  swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrfp
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrfp
  have hvim : ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.mk
      (ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.mk
        snapshot.next_pair_index snapshot.current_root snapshot.frontier) empty = vim :=
    core.result.Result.Ok.inj (Result.ok_injective hrfp)
  have hval_fields : val0 = ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.mk
      snapshot.next_pair_index snapshot.current_root snapshot.frontier := by rw [← hval_def, ← hvim]
  subst hval_fields
  obtain ⟨hidx_le, _⟩ := validate_with_empty_roots_facts _ empty hrv
  obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with val1 | e1
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
  unfold core.result.Result.map_err at hr3
  rcases r2 with val1' | e2
  swap; · obtain ⟨_, _, hr3⟩ := I1.bind_returns _ _ _ hr3; cases Result.ok_injective hr3
  have hval1_eq : val1' = val1 := core.result.Result.Ok.inj (Result.ok_injective hr3); subst hval1_eq
  rcases val1' with ⟨next, recpt⟩
  dsimp only at h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b_ne, _, h⟩ := I1.bind_returns _ _ _ h
  cases b_ne; swap; · cases Result.ok_injective h
  have hafter : afterstate = { next_pair_index := next.next_leaf_index, next_root := next.root, next_frontier := next.frontier } :=
    (core.result.Result.Ok.inj (Result.ok_injective h)).symm
  subst hafter
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_with_empty_roots at hr2
  obtain ⟨rfp2, hrfp2, hr2⟩ := I1.bind_returns _ _ _ hr2
  rcases rfp2 with vim2 | ef2
  swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr2
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts at hrfp2
  obtain ⟨rv2, _, hrfp2⟩ := I1.bind_returns _ _ _ hrfp2
  rcases rv2 with ⟨⟩ | ev2
  swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrfp2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrfp2
  have hvim2 : { inner := { next_leaf_index := snapshot.next_pair_index, root := snapshot.current_root, frontier := snapshot.frontier }, empty := empty } = vim2 :=
    core.result.Result.Ok.inj (Result.ok_injective hrfp2)
  subst hvim2
  obtain ⟨ra, hra, hr2⟩ := I1.bind_returns _ _ _ hr2
  rcases ra with ⟨vim3, rec3⟩ | ea; swap; · simp [core.result.Result.map, core.result.Result.Insts.CoreOpsTry.branch] at hr2
  unfold core.result.Result.map at hr2
  obtain ⟨⟨next', recpt'⟩, hcl, hr2⟩ := I1.bind_returns _ _ _ hr2
  have hnext_eq : next' = next := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hr2))).1
  subst hnext_eq
  simp only [ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_with_empty_roots.closure.Insts.CoreOpsFunctionFnOnceTuplePairValidatedIncrementalMerkleTreeV1AppendOneV1PairIncrementalMerkleTreeV1AppendOneV1.call_once,
    ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.into_inner, bind_ok] at hcl
  have hvim3 : vim3.inner = next' := (Prod.mk.inj (Result.ok_injective hcl)).1
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.append_one at hra
  obtain ⟨rcore, hcore, hra⟩ := I1.bind_returns _ _ _ hra
  rcases rcore with ⟨inner3, rec3'⟩ | ecore; swap; · cases Result.ok_injective hra
  have hinner3 : inner3 = next' := by
    have := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hra))).1; rw [← hvim3, ← this]
  subst hinner3
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1 at hcore
  rw [pool_leaf_capacity_val, bind_ok] at hcore
  split at hcore; · cases Result.ok_injective hcore
  rename_i hne_full
  have hidx_lt : snapshot.next_pair_index.val < 1048576 := by
    have hne' : snapshot.next_pair_index.val ≠ 1048576 := fun heq => hne_full (UScalar.eq_of_val_eq heq)
    have hle' : snapshot.next_pair_index.val ≤ 1048576 := hidx_le
    omega
  obtain ⟨⟨fr', car', l'⟩, _, hcore⟩ := I1.bind_returns _ _ _ hcore
  obtain ⟨next_leaf_index, hnext_idx, hcore⟩ := I1.bind_returns _ _ _ hcore
  have hnext_idx' : next_leaf_index = U64.wrapping_add snapshot.next_pair_index 1#u64 :=
    (Result.ok_injective hnext_idx).symm
  subst hnext_idx'
  rw [I2.POOL_DEPTH_val30] at hcore
  have hnl : inner3.next_leaf_index = U64.wrapping_add snapshot.next_pair_index 1#u64 := by
    split at hcore
    · obtain ⟨_, _, hcore⟩ := I1.bind_returns _ _ _ hcore
      have := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hcore))).1
      rw [← this]
    · obtain ⟨_, _, hcore⟩ := I1.bind_returns _ _ _ hcore
      obtain ⟨r_rec, _, hcore⟩ := I1.bind_returns _ _ _ hcore
      rcases r_rec with root1 | _; swap; · cases Result.ok_injective hcore
      obtain ⟨_, _, hcore⟩ := I1.bind_returns _ _ _ hcore
      have := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hcore))).1
      rw [← this]
  refine ⟨hseq, hidx_lt, ?_⟩
  change inner3.next_leaf_index.val = snapshot.next_pair_index.val + 1
  rw [hnl, U64.wrapping_add_val_eq]
  simp only [UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem compile_forest_from_copies_index_facts
    {input_note : PoolV1PairForestInputNoteWitnessV1}
    {out_value : U32}
    {rec_note : Option PoolV1OutputNoteWitnessV1}
    {chg_note : PoolV1OutputNoteWitnessV1}
    {pub : ForestPublic}
    {lane_anchor : Array ProverAspis.aspis_core.field.M31 8#usize}
    {s : PoolV1PairLiveSnapshotV1}
    {compiled : I1.Compilation}
    (hcf : compile_forest_from_copies input_note out_value rec_note chg_note pub lane_anchor s = ok (.Ok compiled)) :
    compiled.public_statement.live_snapshot = s ∧
    s.sequence = s.next_pair_index ∧
    s.next_pair_index.val < 1048576 ∧
    compiled.public_statement.candidate_afterstate.next_pair_index.val = s.next_pair_index.val + 1 := by
  unfold compile_forest_from_copies at hcf
  obtain ⟨records, _, hcf⟩ := I1.bind_returns _ _ _ hcf
  obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
  obtain ⟨b0, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b0; swap; · cases Result.ok_injective hcf
  obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
  obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
  obtain ⟨r1, _, hcf⟩ := I1.bind_returns _ _ _ hcf
  obtain ⟨cf0, hcf0, hcf⟩ := I1.bind_returns _ _ _ hcf
  rcases r1 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0; subst hcf0; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0; subst hcf0
  obtain ⟨b1, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b1; swap; · cases Result.ok_injective hcf
  obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
  obtain ⟨b2, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b2; swap; · cases Result.ok_injective hcf
  obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
  obtain ⟨b3, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b3; swap; · cases Result.ok_injective hcf
  obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
  obtain ⟨b4, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b4; swap; · cases Result.ok_injective hcf
  cases hrc : pub.recipient_commitment with
  | none =>
    rw [hrc] at hcf; dsimp only at hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b5, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b5; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨r3, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf1, hcf1, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r3 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    obtain ⟨op, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨r4, hr4, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf2, hcf2, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r4 with afterstate | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    obtain ⟨nc, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases nc; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b7, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b7; swap; · cases Result.ok_injective hcf
    obtain ⟨ob, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    cases ob with
    | none => cases Result.ok_injective hcf
    | some _ =>
      obtain ⟨r5, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨cf3, hcf3, hcf⟩ := I1.bind_returns _ _ _ hcf
      rcases r5 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      have hc_eq := core.result.Result.Ok.inj (Result.ok_injective hcf)
      have hps : compiled.public_statement = { live_snapshot := s, candidate_afterstate := afterstate } := by rw [← hc_eq]
      obtain ⟨hsq, hlt, hnx⟩ := late_append_index_facts_fh records s op afterstate hr4
      rw [hps]; exact ⟨rfl, hsq, hlt, hnx⟩
  | some _ =>
    rw [hrc] at hcf; dsimp only at hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b5, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b5; swap; · cases Result.ok_injective hcf
    obtain ⟨b6, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b6; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨r3, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf1, hcf1, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r3 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    obtain ⟨op, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨r4, hr4, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf2, hcf2, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r4 with afterstate | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    obtain ⟨nc, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases nc; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b7, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b7; swap; · cases Result.ok_injective hcf
    obtain ⟨ob, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    cases ob with
    | none => cases Result.ok_injective hcf
    | some _ =>
      obtain ⟨r5, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨cf3, hcf3, hcf⟩ := I1.bind_returns _ _ _ hcf
      rcases r5 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      have hc_eq := core.result.Result.Ok.inj (Result.ok_injective hcf)
      have hps : compiled.public_statement = { live_snapshot := s, candidate_afterstate := afterstate } := by rw [← hc_eq]
      obtain ⟨hsq, hlt, hnx⟩ := late_append_index_facts_fh records s op afterstate hr4
      rw [hps]; exact ⟨rfl, hsq, hlt, hnx⟩

theorem publicChecks_sourceSemantic_transfer
    (c : CompiledPayment)
    (p : PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .PrivateTransfer p)
    (hcompile : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c.compiled))
    (out : alloc.vec.Vec U8)
    (hout : r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out))
    (hwh : WalletHonest20 (pubOfTransfer p c.compiled) (absWitnessTransfer w)) :
    TerminalW10.PublicChecks (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)) := by
  let pubPA := I3.publicOf32 c.payment c.compiled
  let spPA := CompileB.sourceSemantic c.payment c.compiled
  let spX1 := trSemanticPublic spPA
  have hsemPA : r0.Public.semantic pubPA = ok spPA := pa_r0_semantic_eq_sourceSemantic c
  have hpubFee := canonPublicFee_of_pa_public_bytes pubPA out hout
  have hpc : AspisRefine.TerminalW7.PubCanon spX1 := pubCanon_of_canonSemanticPublic spPA (hpubFee.1 spPA hsemPA)
  obtain ⟨_, _, _, _, _, _, hfee, _, _, _, _, _, _, _, _, _, _, hcf⟩ :=
    compile_transfer_checks p w ctx s c.compiled hcompile
  have ⟨hpool_eq, hdom_eq⟩ : s.pool = p.pool ∧ s.deployment_domain = p.deployment_domain := by
    have h := hcompile
    unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
    obtain ⟨r0, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r0 with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r2, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r2 with ⟨⟩ | _
    swap
    · obtain ⟨r2', hr2', h⟩ := I1.bind_returns _ _ _ h
      unfold core.result.Result.map_err at hr2'
      obtain ⟨_, _, hr2'⟩ := I1.bind_returns _ _ _ hr2'
      have h2 := Result.ok_injective hr2'; subst h2
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r4, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r4 with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h; cases b; swap; · cases Result.ok_injective h
    obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
    rw [array_u8_ne_decide s.pool p.pool] at hb
    rw [array_u8_ne_decide s.deployment_domain p.deployment_domain] at hb1
    exact ⟨by simpa [decide_eq_false_iff_not] using Result.ok_injective hb,
           by simpa [decide_eq_false_iff_not] using Result.ok_injective hb1⟩
  have ⟨hps_live, hseq_eq, hidx_lt, hnext_eq⟩ := compile_forest_from_copies_index_facts hcf
  have hpub_map : AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed (AspisRefine.Semantic.semanticPublic spX1) =
      AspisRefine.WideW1X.pubE (pubOfTransfer p c.compiled) := by
    change AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed
      (AspisRefine.Semantic.semanticPublic (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled))) = _
    rw [hpay]; rfl
  have hprov : AspisRefine.TransitionW11.SourceTransitionProvenance spX1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.pool =
        (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).pool
      rw [hpay]; change c.compiled.public_statement.live_snapshot.pool = p.pool
      rw [hps_live]; exact hpool_eq
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.deployment_domain =
        (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).deployment_domain
      rw [hpay]; change c.compiled.public_statement.live_snapshot.deployment_domain = p.deployment_domain
      rw [hps_live]; exact hdom_eq
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.sequence =
        (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.next_pair_index
      rw [hpay]; change c.compiled.public_statement.live_snapshot.sequence = c.compiled.public_statement.live_snapshot.next_pair_index
      rw [hps_live]; exact hseq_eq
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.next_pair_index.val < 2 ^ 20
      rw [hpay]; change c.compiled.public_statement.live_snapshot.next_pair_index.val < 2 ^ 20
      rw [hps_live]; exact hidx_lt
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.candidate_afterstate.next_pair_index.val =
        (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.next_pair_index.val + 1
      rw [hpay]; change c.compiled.public_statement.candidate_afterstate.next_pair_index.val =
        c.compiled.public_statement.live_snapshot.next_pair_index.val + 1
      rw [hps_live]; exact hnext_eq
  have hfeeCanon : AspisRefine.Semantic.CanonicalFee spX1.fee_amount spX1.fee_payout_token_account := by
    change AspisRefine.Semantic.CanonicalFee
      (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).fee_amount
      (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).fee_payout_token_account
    rw [hpay]; exact hfee
  exact AspisRefine.PublicW12.publicChecks_of_wallet_w12 spX1
    (pubOfTransfer p c.compiled) (absWitnessTransfer w) hwh.1 hpub_map hpc hprov hfeeCanon

theorem publicChecks_sourceSemantic_withdrawal
    (c : CompiledPayment)
    (p : PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .Withdrawal p)
    (hcompile : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c.compiled))
    (out : alloc.vec.Vec U8)
    (hout : r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out))
    (hwh : WalletHonest20 (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w)) :
    TerminalW10.PublicChecks (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)) := by
  let pubPA := I3.publicOf32 c.payment c.compiled
  let spPA := CompileB.sourceSemantic c.payment c.compiled
  let spX1 := trSemanticPublic spPA
  have hsemPA : r0.Public.semantic pubPA = ok spPA := pa_r0_semantic_eq_sourceSemantic c
  have hpubFee := canonPublicFee_of_pa_public_bytes pubPA out hout
  have hpc : AspisRefine.TerminalW7.PubCanon spX1 := pubCanon_of_canonSemanticPublic spPA (hpubFee.1 spPA hsemPA)
  obtain ⟨_, _, _, _, _, _, hfee, _, _, _, _, _, _, _, _, _, _, hcf⟩ :=
    compile_withdrawal_checks p w ctx s c.compiled hcompile
  have ⟨hpool_eq, hdom_eq⟩ : s.pool = p.pool ∧ s.deployment_domain = p.deployment_domain := by
    have h := hcompile
    unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
    obtain ⟨r0, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r0 with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r2, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r2 with ⟨⟩ | _
    swap
    · obtain ⟨r2', hr2', h⟩ := I1.bind_returns _ _ _ h
      unfold core.result.Result.map_err at hr2'
      obtain ⟨_, _, hr2'⟩ := I1.bind_returns _ _ _ hr2'
      have h2 := Result.ok_injective hr2'; subst h2
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r4, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r4 with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h; cases b; swap; · cases Result.ok_injective h
    obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
    rw [array_u8_ne_decide s.pool p.pool] at hb
    rw [array_u8_ne_decide s.deployment_domain p.deployment_domain] at hb1
    exact ⟨by simpa [decide_eq_false_iff_not] using Result.ok_injective hb,
           by simpa [decide_eq_false_iff_not] using Result.ok_injective hb1⟩
  have ⟨hps_live, hseq_eq, hidx_lt, hnext_eq⟩ := compile_forest_from_copies_index_facts hcf
  have hpub_map : AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed (AspisRefine.Semantic.semanticPublic spX1) =
      AspisRefine.WideW1X.pubE (pubOfWithdrawal p c.compiled) := by
    change AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed
      (AspisRefine.Semantic.semanticPublic (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled))) = _
    rw [hpay]; rfl
  have hprov : AspisRefine.TransitionW11.SourceTransitionProvenance spX1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.pool =
        (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).pool
      rw [hpay]; change c.compiled.public_statement.live_snapshot.pool = p.pool
      rw [hps_live]; exact hpool_eq
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.deployment_domain =
        (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).deployment_domain
      rw [hpay]; change c.compiled.public_statement.live_snapshot.deployment_domain = p.deployment_domain
      rw [hps_live]; exact hdom_eq
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.sequence =
        (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.next_pair_index
      rw [hpay]; change c.compiled.public_statement.live_snapshot.sequence = c.compiled.public_statement.live_snapshot.next_pair_index
      rw [hps_live]; exact hseq_eq
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.next_pair_index.val < 2 ^ 20
      rw [hpay]; change c.compiled.public_statement.live_snapshot.next_pair_index.val < 2 ^ 20
      rw [hps_live]; exact hidx_lt
    · change (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.candidate_afterstate.next_pair_index.val =
        (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).transition.live_snapshot.next_pair_index.val + 1
      rw [hpay]; change c.compiled.public_statement.candidate_afterstate.next_pair_index.val =
        c.compiled.public_statement.live_snapshot.next_pair_index.val + 1
      rw [hps_live]; exact hnext_eq
  have hfeeCanon : AspisRefine.Semantic.CanonicalFee spX1.fee_amount spX1.fee_payout_token_account := by
    change AspisRefine.Semantic.CanonicalFee
      (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).fee_amount
      (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)).fee_payout_token_account
    rw [hpay]; exact hfee
  exact AspisRefine.PublicW12.publicChecks_of_wallet_w12 spX1
    (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w) hwh.1 hpub_map hpc hprov hfeeCanon

/-! ## 4. Unconditional `retrySpec` Attempt Bounds, `finish_publication` Liveness, & Congruence -/

private theorem pub_secrets_step_entered_fh {E : Type}
    (entInst : EntropySource E)
    (self : RealR1_client.publication.PublicationSecrets E) (k : Usize)
    (r : core.result.Result StateOnlyAttemptSecrets verifier.Error)
    (self' : RealR1_client.publication.PublicationSecrets E)
    (hstep :
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        entInst).attempt_secrets self k = ok (r, self')) :
    self.entered = k ∧ self'.entered = Usize.wrapping_add k 1#usize := by
  unfold RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
    at hstep
  dsimp only at hstep
  by_cases hkeq : k = self.entered
  · rw [if_pos hkeq] at hstep
    obtain ⟨nonce, _, hstep1⟩ := I1.bind_returns _ _ _ hstep
    simp only [Aeneas.Std.lift, bind_ok] at hstep1
    obtain ⟨⟨rgen, t⟩, _, hstep2⟩ := I1.bind_returns _ _ _ hstep1
    cases rgen with
    | Ok val =>
      have hs' : self' = { self with entered := Usize.wrapping_add self.entered 1#usize, entropy := t } :=
        (Prod.mk.inj (Result.ok_injective hstep2)).2.symm
      exact ⟨hkeq.symm, by rw [hs', ← hkeq]⟩
    | Err err =>
      have hs' : self' = { self with entered := Usize.wrapping_add self.entered 1#usize, entropy := t } :=
        (Prod.mk.inj (Result.ok_injective hstep2)).2.symm
      exact ⟨hkeq.symm, by rw [hs', ← hkeq]⟩
  · rw [ite_eq_right hkeq] at hstep
    obtain ⟨_, _, hstep1⟩ := I1.bind_returns _ _ _ hstep
    exact False.elim (fail_not_ok hstep1)

private theorem retrySpec_pub_bounds_and_entered_fh {E S C : Type}
    (entInst : EntropySource E)
    (att : StateOnlyAttemptSecrets → S → C →
      Result ((core.result.Result AttemptValue verifier.Error) × S × C))
    (fuel : Nat) :
    ∀ (k : Usize) (ns : S) (p : RealR1_client.publication.PublicationSecrets E) (c : C)
      (rp : prover.RetriedProof) (ns' : S)
      (p' : RealR1_client.publication.PublicationSecrets E) (c' : C),
      k.val + fuel ≤ 8 →
      retrySpec
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          entInst).attempt_secrets
        att fuel k ns p c = ok (.Ok rp, ns', p', c') →
      1 ≤ rp.attempts.val ∧ rp.attempts.val ≤ 8 ∧ p'.entered = rp.attempts := by
  induction fuel with
  | zero =>
    intro k ns p c rp ns' p' c' _ h
    simp only [retrySpec] at h
    have hinj := Prod.mk.inj (Result.ok_injective h)
    cases hinj.1
  | succ n ih =>
    intro k ns p c rp ns' p' c' hle h
    simp only [retrySpec] at h
    obtain ⟨⟨r, p1⟩, hstep, h1⟩ := I1.bind_returns _ _ _ h
    have ⟨_, hp1_ent⟩ := pub_secrets_step_entered_fh entInst p k r p1 hstep
    have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      simpa using (usize_add_ok_s24 k 1#usize (by simp; omega)).2
    cases r with
    | Err e =>
      have hinj := Prod.mk.inj (Result.ok_injective h1)
      cases hinj.1
    | Ok secret =>
      obtain ⟨⟨r', ns1, c1⟩, _, h2⟩ := I1.bind_returns _ _ _ h1
      cases r' with
      | Ok pair' =>
        rcases pair' with ⟨proof, audit⟩
        simp! only [] at h2
        have hinj := Prod.mk.inj (Result.ok_injective h2)
        have hrp : rp = ⟨proof, audit, Usize.wrapping_add k 1#usize⟩ :=
          (core.result.Result.Ok.inj hinj.1).symm
        have hp' : p' = p1 := (Prod.mk.inj (Prod.mk.inj hinj.2).2).1.symm
        rw [hrp, hp', hp1_ent]; dsimp only; exact ⟨by omega, by omega, rfl⟩
      | Err e =>
        simp! only [] at h2
        by_cases hrej : e = .Rejected
        · rw [if_pos hrej] at h2
          exact ih (Usize.wrapping_add k 1#usize) ns1 p1 c1 rp ns' p' c' (by omega) h2
        · rw [if_neg hrej] at h2
          have hinj := Prod.mk.inj (Result.ok_injective h2)
          cases hinj.1

theorem retrying_pub_bounds_and_entered {H E S C : Type}
    (dg : aspis_core.digest.Digest32 H) (entInst : EntropySource E)
    (st : StateOnlyMaskNonceStore S) (chk : prover.AttemptCheck C)
    (pub : r0.Public) (compiled : PoolV1PairForestMergedC1CompilationV1)
    (hash : H) (ns : S) (p : RealR1_client.publication.PublicationSecrets E) (c : C)
    (platform : I1.PlatformWord64)
    (rp : prover.RetriedProof) (ns' : S)
    (p' : RealR1_client.publication.PublicationSecrets E) (c' : C)
    (h : prover.prove_masked_retrying_from_timed_with_digest dg
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        entInst) st chk pub compiled transport.Variant.S2 hash ns p c = ok (.Ok rp, ns', p', c')) :
    1 ≤ rp.attempts.val ∧ rp.attempts.val ≤ 8 ∧ p'.entered = rp.attempts := by
  rw [retrying_eq _ _ _ _ _ _ _ _ _ _ _ platform] at h
  simp only [↓reduceIte] at h
  exact retrySpec_pub_bounds_and_entered_fh entInst _ 8 0#usize ns p c rp ns' p' c' (by decide) h

theorem finish_publication_ok_of_pack_verify
    (pub : r0.Public)
    (compiled : PoolV1PairForestMergedC1CompilationV1)
    (retried : prover.RetriedProof) (entered : Usize)
    (body framed : alloc.vec.Vec U8)
    (hlo : 1 ≤ retried.attempts.val) (hhi : retried.attempts.val ≤ 8)
    (hent : retried.attempts = entered)
    (hpack : verifier.candidate.one_tx.pack prover.HostSha256.Insts.Aspis_coreDigestDigest32
      pub (alloc.vec.Vec.deref retried.proof) () = ok (.Ok body))
    (hver : verifier.candidate.one_tx.verify_unobserved prover.HostSha256.Insts.Aspis_coreDigestDigest32
      pub (alloc.vec.Vec.deref body) () = ok (.Ok ()))
    (hblen : body.val.length = 55815)
    (hframe : RealR1_client.publication.frame_for_publication
      compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref body) =
      ok (.Ok framed)) :
    RealR1_client.publication.finish_publication pub compiled retried entered =
      ok (.Ok {
        proof := framed,
        selected_account_index := Usize.wrapping_sub retried.attempts 1#usize,
        attempts := retried.attempts,
        audit := retried.audit
      }) := by
  unfold RealR1_client.publication.finish_publication
  have hne0 : retried.attempts ≠ 0#usize := by
    intro h; have := congrArg UScalar.val h; change retried.attempts.val = 0 at this; omega
  have hnotgt8 : ¬ (retried.attempts > 8#usize) := by
    change ¬ (retried.attempts.val > 8); omega
  have hne_ent : (retried.attempts != entered) = false := by simp [hent]
  simp only [hne0, hnotgt8, hne_ent, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok]
  rw [hpack]; simp only [bind_ok]
  rw [hver]; simp only [bind_ok]
  obtain ⟨pb, hpb, hpbv⟩ := one_tx_proof_bytes_eq_55815
  rw [hpb]; simp only [bind_ok]
  have hlen_eq : alloc.vec.Vec.len body = pb := by
    apply UScalar.eq_of_val_eq
    change body.val.length = pb.val
    omega
  have hlen_ne : (alloc.vec.Vec.len body != pb) = false := by simp [hlen_eq]
  simp only [hlen_ne, Bool.false_eq_true, ↓reduceIte, hframe, bind_ok]

theorem retrying_congr_unit_check {H1 H2 P S : Type}
    (dg1 : aspis_core.digest.Digest32 H1) (dg2 : aspis_core.digest.Digest32 H2)
    (pr : prover.AttemptSecretsProvider P) (st : StateOnlyMaskNonceStore S)
    (chk1 chk2 : prover.AttemptCheck Unit)
    (pub : r0.Public) (compiled : PoolV1PairForestMergedC1CompilationV1)
    (h1 : H1) (h2 : H2) (store : S) (p : P)
    (platform : I1.PlatformWord64)
    (hatt : ∀ (val : StateOnlyAttemptSecrets) (s : S),
      prover.prove_masked_attempt_timed_with_digest dg1 st chk1 pub compiled transport.Variant.S2 h1 val s () =
      prover.prove_masked_attempt_timed_with_digest dg2 st chk2 pub compiled transport.Variant.S2 h2 val s ()) :
    prover.prove_masked_retrying_from_timed_with_digest dg1 pr st chk1 pub compiled transport.Variant.S2 h1 store p () =
    prover.prove_masked_retrying_from_timed_with_digest dg2 pr st chk2 pub compiled transport.Variant.S2 h2 store p () := by
  rw [retrying_eq _ _ _ _ _ _ _ _ _ _ _ platform,
      retrying_eq _ _ _ _ _ _ _ _ _ _ _ platform]
  simp only [↓reduceIte]
  have hf :
      prover.prove_masked_attempt_timed_with_digest dg1 st chk1 pub compiled transport.Variant.S2 h1 =
      prover.prove_masked_attempt_timed_with_digest dg2 st chk2 pub compiled transport.Variant.S2 h2 := by
    funext val s u; cases u; exact hatt val s
  rw [hf]

#print axioms attemptInput_publicInput_eq_pub
#print axioms WR_index_variant_transfer
#print axioms WR_index_variant_withdrawal
#print axioms attemptInput_priorRecords_lt27
#print axioms publicChecks_sourceSemantic_transfer
#print axioms publicChecks_sourceSemantic_withdrawal
#print axioms retrying_pub_bounds_and_entered
#print axioms finish_publication_ok_of_pack_verify
#print axioms retrying_congr_unit_check

end CpAlign
end
