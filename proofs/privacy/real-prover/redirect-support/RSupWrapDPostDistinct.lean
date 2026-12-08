import RSupWrapDPost
import RSupQCoinMain

/-!
# RSupWrapDPostDistinct — Distinct-Read Counts & Per-Call Form of Record for `WrapD` Post-Processing

Family-free bridge module (`import RSupWrapDPost`, `import RSupQCoinMain`; ZERO `WrapAspis`, ZERO `Fix32ObjCore`, ZERO `FixQuick*`,
`FixWrapTheorem`, `MsFinal*`, `R2LPAll*`, `PvFinal*`, `MultiStart*`, `WireMulti*`).
Namespace: `PTOP.R2L.WrapDPostEq`.

## Program of Record — Why NOT `WrapDCore.wrapDPostProg`, and `wrapDPostProgClass` vs `wrapDPostProgExplicit`

1. **Do NOT build on `WrapDCore.wrapDPostProg`**:
   `WrapDCore.wrapDPostProg` (`WrapDCore.lean:1011`) constructs its `.Ok rp` branch via
   `Classical.choose (clientQuickPostFinish_oracleBounded ...)`, where `OracleBounded f 1526` is
   a `Prop` existential that does NOT determine `progReadPairs` or `PostQueryClass`
   (`WrapDPostEq.oracleBounded_not_unique_reads`). `WrapDPostEq.wrapDPostProgClass` replaced
   `WrapDCore.wrapDPostProg` for the `PostQueryClass` / Class-O = 0 boundary (`wrapDPostProgClass_spec`),
   with identical `evalProgram` on every oracle `H`.
2. **Formal Obstruction on `Classical.choose (OracleBoundedIn ...)` (`oracleBoundedIn_not_unique_distinct_reads`)**:
   `WrapDPostEq.wrapDPostProgClass` (`WrapDPostEq.lean:696`) still uses
   `Classical.choose (clientQuickPostFinish_oracleBoundedIn ...)` on the `.Ok rp` branch, where
   `OracleBoundedIn f 1526 (PostQueryClass ...)` guarantees `queries ≤ 1,526` and `PostQueryClass`
   (hence Class-O = 0), **but does NOT determine distinct-read counts**: prepending `137` distinct
   Class-D `oneTxDuplexAbsorb` queries (all inside `PostQueryClass`) to any program with
   `queries ≤ 1,526 - 137` preserves `evalProgram`, `queries ≤ 1,526`, and `PostQueryClass`,
   while breaking BOTH `progDistinctQueries H isClassD ≤ 7` and
   `progDistinctQueries H (fun q => ¬ isMerkleQuery q) ≤ 136`.
3. **Explicit `Classical.choose`-Free Program of Record (`wrapDPostProgExplicit`)**:
   `wrapDPostProgExplicit` builds the `WrapD` post-processing `HonestCall.Program` directly from
   `Fix32Core.packProg` and `Fix32Core.verifyProg` (via `clientQuickPostFinishProg`), with **ZERO**
   `Classical.choose`, **ZERO** `Atomic`, **ZERO** `ProgressSink`, and **ZERO** `InvalidSuccessfulCount`
   branches. It has literally identical `evalProgram H` to both `WrapDPostEq.wrapDPostProgClass`
   and `WrapDCore.wrapDPostProg` on every oracle `H` and every `quad`, and is the concrete `WrapD`
   counterpart of `Fix32Core.postRetryProg`. It witnesses:
   - `wrapDPostProgClass_distinct_duplex_le_7` (`≤ 7` distinct Class-D inputs, unconditional),
   - `wrapDPostProgClass_distinct_nonMerkle_le_136` (`≤ 136` distinct non-Merkle inputs, unconditional),
   - `wrapDPostProgClass_oracleBoundedIn_distinct_bounds` (single `Program` witnessing exact
     `evalProgram` equality with `wrapDPostProgClass`, `≤ 1,526` reads, `PostQueryClass`,
     Class-O `= 0`, distinct Class-D `≤ 7`, distinct non-Merkle `≤ 136`, unconditional),
   - `wrapD_oracle_program_decomposition_postClass_distinct` (arbitrary `retryProg` decomposition
     for `emittedWrapDCall`),
   - `wrapD_reads_postClass_distinct_of_honestCallGuarded21` (per-call wallet form directly from
     `honestCallGuarded21`, total reads `≤ 28,424,742`).

Zero `sorry`, zero `native_decide`, zero new axioms, zero atomic or progress-sink hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

noncomputable section
namespace PTOP.R2L.WrapDPostEq

open Aeneas Aeneas.Std Result ControlFlow ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold ManySpend.Capacity
open PTOP.R2L PTOP.R2L.Asm PTOP.R2L.FixWrap
open PTOP.R2L.Fix32Core (progBind evalProgram_progBind queries_progBind progReadPairs
  progReadPairs_progBind progReadPairs_length_eq_queries std_bind_assoc
  memoProgToHCProg evalProgram_memoProgToHCProg progReadPairs_memoProgToHCProg
  queries_memoProgToHCProg)

/-! ## 1. Local Helpers & Formal Obstruction for `Classical.choose (OracleBoundedIn ...)` -/

private theorem progReadPairs_progBindRes_zero {α β : Type} (H : Hash)
    (p : HonestCall.Program Bytes State (Result α))
    (k : α → HonestCall.Program Bytes State (Result β))
    (hzero : ∀ a, evalProgram H p = ok a → progReadPairs H (k a) = []) :
    progReadPairs H (Fix32Core.progBindRes p k) = progReadPairs H p := by
  unfold Fix32Core.progBindRes
  rw [progReadPairs_progBind]
  cases h : evalProgram H p with
  | ret a => simp [Result.match.ok, hzero a h]
  | vis e k' =>
    obtain ⟨err, herr⟩ := Fix32Core.result_vis_eq_fail e k'; rw [herr]
    simp [Result.match.fail, progReadPairs]
  | div => simp [Result.match.div, progReadPairs]

/-- Dummy Class-D duplex absorb query parameterized by `k : Fin 256` (row 33, 64-byte payload
starting with `k`). Every such query lies in `PostQueryClass`, `isClassD`, and `¬ isMerkleQuery`. -/
def dummyClassDQuery (k : Fin 256) : Bytes :=
  Fix32Core.qOpeningAbsorbAddress (Fix32Core.toState (Array.repeat 32#usize 0#u8)) 33
    (k :: List.replicate 63 ⟨0, by decide⟩)

theorem dummyClassDQuery_mem_postQueryClass
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8) (k : Fin 256) :
    Fix32Core.PostQueryClass pub w (dummyClassDQuery k) :=
  Fix32Core.PostQueryClass.oneTxDuplexAbsorb
    (Fix32Core.toState (Array.repeat 32#usize 0#u8)) 33 (by omega)
    (k :: List.replicate 63 ⟨0, by decide⟩) (by simp)
    .prevCoreStateAndChallenges (Or.inl ⟨rfl, rfl⟩)

theorem dummyClassDQuery_isClassD (k : Fin 256) :
    Fix32Core.isClassD (dummyClassDQuery k) :=
  ⟨Fix32Core.toState (Array.repeat 32#usize 0#u8), 33,
    k :: List.replicate 63 ⟨0, by decide⟩, by omega, by simp, rfl⟩

theorem dummyClassDQuery_not_merkle (k : Fin 256) :
    ¬ Fix32Core.isMerkleQuery (dummyClassDQuery k) :=
  Fix32Core.isClassD_disjoint_isMerkleQuery (dummyClassDQuery_isClassD k)

theorem dummyClassDQuery_injective : Function.Injective dummyClassDQuery := by
  intro k1 k2 h
  unfold dummyClassDQuery Fix32Core.qOpeningAbsorbAddress at h
  have hlen : (k1 :: List.replicate 63 (⟨0, by decide⟩ : Fin 256)).length = 64 := by simp
  have hlen2 : (k2 :: List.replicate 63 (⟨0, by decide⟩ : Fin 256)).length = 64 := by simp
  rw [hlen, hlen2] at h
  have htail := List.append_cancel_left h
  have htail2 := List.append_cancel_left htail
  exact List.cons.inj htail2 |>.1

/-- Prepend a fixed list of oracle queries whose answers are ignored. -/
def prependQueries {α : Type} :
    List Bytes → HonestCall.Program Bytes State α → HonestCall.Program Bytes State α
  | [], p => p
  | q :: qs, p => HonestCall.Program.ask q (fun _ => prependQueries qs p)

private theorem evalProgram_prependQueries {α : Type} (H : Hash)
    (qs : List Bytes) (p : HonestCall.Program Bytes State α) :
    evalProgram H (prependQueries qs p) = evalProgram H p := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [prependQueries, evalProgram, ih]

private theorem queries_prependQueries {α : Type} (H : Hash)
    (qs : List Bytes) (p : HonestCall.Program Bytes State α) :
    queries H (prependQueries qs p) = qs.length + queries H p := by
  induction qs with
  | nil => simp [prependQueries]
  | cons q qs ih => simp [prependQueries, queries, ih]; omega

private theorem progAllQueries_prependQueries {α : Type} (H : Hash) (P : Bytes → Prop)
    (qs : List Bytes) (p : HonestCall.Program Bytes State α)
    (hqs : ∀ q ∈ qs, P q) (hp : Fix32Core.progAllQueries H P p) :
    Fix32Core.progAllQueries H P (prependQueries qs p) := by
  induction qs with
  | nil => exact hp
  | cons q qs ih =>
    exact ⟨hqs q (List.mem_cons_self ..),
      ih (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq'))⟩

private theorem mem_progReadPairs_prependQueries {α : Type} (H : Hash)
    (qs : List Bytes) (p : HonestCall.Program Bytes State α) {q : Bytes} (hq : q ∈ qs) :
    q ∈ (progReadPairs H (prependQueries qs p)).map Prod.fst := by
  induction qs with
  | nil => cases hq
  | cons q0 qs ih =>
    simp only [prependQueries, progReadPairs, List.map_cons, List.mem_cons]
    rcases List.mem_cons.mp hq with rfl | htail
    · exact Or.inl rfl
    · exact Or.inr (ih htail)

/-- **Formal Obstruction Finding (Level 2)**: `OracleBoundedIn f 1526 (PostQueryClass pub w)` does
NOT determine `progDistinctQueries H isClassD ≤ 7` or
`progDistinctQueries H (fun q => ¬ isMerkleQuery q) ≤ 136`.
For any `Program` `p` computing `f` with `queries H p ≤ 1526 - 137` and `PostQueryClass` reads,
prepending `137` distinct Class-D `oneTxDuplexAbsorb` queries produces `p'` satisfying the EXACT
same `OracleBoundedIn f 1526 (PostQueryClass pub w)` specification while violating both distinct
bounds on every oracle `H`.
Consequently, `Classical.choose (clientQuickPostFinish_oracleBoundedIn ...)` inside the frozen
`WrapDPostEq.wrapDPostProgClass` cannot have distinct-read bounds proved on its opaque chosen term;
`wrapDPostProgExplicit` below supplies the concrete `Classical.choose`-free `Program` built
directly from `packProg` and `verifyProg`. -/
theorem oracleBoundedIn_not_unique_distinct_reads {α : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8)
    (f : Hash → α) (p : HonestCall.Program Bytes State α)
    (heval : ∀ H, evalProgram H p = f H)
    (hq : ∀ H, queries H p ≤ Fix32Core.pubFinishQueriesCore - 137)
    (hall : ∀ H, Fix32Core.progAllQueries H (Fix32Core.PostQueryClass pub w) p) :
    let qs : List Bytes :=
      (List.finRange 137).map (fun i => dummyClassDQuery ⟨i.val, by omega⟩)
    let p' : HonestCall.Program Bytes State α := prependQueries qs p
    (∀ H, evalProgram H p' = f H) ∧
    (∀ H, queries H p' ≤ Fix32Core.pubFinishQueriesCore) ∧
    (∀ H, Fix32Core.progAllQueries H (Fix32Core.PostQueryClass pub w) p') ∧
    (∀ H, ¬ (Fix32Core.progDistinctQueries H Fix32Core.isClassD p' ≤ 7)) ∧
    (∀ H, ¬ (Fix32Core.progDistinctQueries H (fun q => ¬ Fix32Core.isMerkleQuery q) p' ≤ 136)) := by
  intro qs p'
  have hqs_len : qs.length = 137 := by simp [qs]
  have hcard : ∀ (H : Hash) (C : Bytes → Prop),
      (∀ k : Fin 256, C (dummyClassDQuery k)) →
      137 ≤ Fix32Core.progDistinctQueries H C p' := by
    intro H C hC
    let g : Fin 137 → Bytes := fun i => dummyClassDQuery ⟨i.val, by omega⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have hfin := dummyClassDQuery_injective hij
      exact Fin.ext (Fin.mk.inj hfin)
    have hsub : Finset.image g Finset.univ ⊆
        ((progReadPairs H p').map Prod.fst).toFinset.filter (fun q => decide (C q)) := by
      intro q hqmem
      rcases Finset.mem_image.mp hqmem with ⟨i, _, rfl⟩
      simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
      refine ⟨mem_progReadPairs_prependQueries H qs p ?_, hC _⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    calc
      137 = (Finset.univ : Finset (Fin 137)).card := by simp
      _ = (Finset.image g Finset.univ).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ (((progReadPairs H p').map Prod.fst).toFinset.filter (fun q => decide (C q))).card :=
        Finset.card_le_card hsub
      _ = Fix32Core.progDistinctQueries H C p' := rfl
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · rw [evalProgram_prependQueries]; exact heval H
  · rw [queries_prependQueries, hqs_len]
    have hqH := hq H
    have h1526 : Fix32Core.pubFinishQueriesCore = 1526 := rfl
    omega
  · refine progAllQueries_prependQueries H _ qs p ?_ (hall H)
    intro q hqmem
    rcases List.mem_map.mp hqmem with ⟨i, _, rfl⟩
    exact dummyClassDQuery_mem_postQueryClass pub w _
  · have hge := hcard H Fix32Core.isClassD dummyClassDQuery_isClassD
    omega
  · have hge := hcard H (fun q => ¬ Fix32Core.isMerkleQuery q) dummyClassDQuery_not_merkle
    omega

/-! ## 2. Explicit `Classical.choose`-Free `WrapD` Post-Processing Program (`wrapDPostProgExplicit`) -/

/-- Explicit `HonestCall.Program` for `WrapDCore.clientQuickPostFinish`: binds `Fix32Core.packProg`
to `Fix32Core.verifyProg` on the same oracle `H`, with ZERO `Classical.choose`, ZERO `Atomic`,
and ZERO `ProgressSink`. -/
def clientQuickPostFinishProg {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) :
    HonestCall.Program Bytes State
      (Result ((core.result.Result
        ProverAspis.RealR1_client.publication.Publication
        ProverAspis.RealR1_client.publication.PublicationError) × S)) :=
  Fix32Core.progBindConstRes (Aeneas.Std.lift (Std.Usize.wrapping_sub rp.attempts 1#usize))
    fun selected_account_index =>
  let s := alloc.vec.Vec.deref rp.proof
  Fix32Core.progBindRes (Fix32Core.packProg pub s) fun r =>
  match r with
  | core.result.Result.Err error =>
    .done (ok (core.result.Result.Err
      (ProverAspis.RealR1_client.publication.PublicationError.Prover error), store1))
  | core.result.Result.Ok body =>
    let s1 := alloc.vec.Vec.deref body
    Fix32Core.progBindRes (Fix32Core.verifyProg pub s1) fun r1 =>
    match r1 with
    | core.result.Result.Err error =>
      .done (ok (core.result.Result.Err
        (ProverAspis.RealR1_client.publication.PublicationError.Prover error), store1))
    | core.result.Result.Ok _ =>
      .done (do
        let i := alloc.vec.Vec.len body
        let i1 ← ProverAspis.verifier.candidate.one_tx.format.PROOF_BYTES
        if i != i1 then
          ok (core.result.Result.Err
            ProverAspis.RealR1_client.publication.PublicationError.PackedLength, store1)
        else
          let r2 ←
            ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
              compiled.public_statement.candidate_afterstate
          match r2 with
          | core.result.Result.Ok «prefix» =>
            let s2 ← lift (Array.to_slice «prefix»)
            let proof ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
            let s3 := alloc.vec.Vec.deref body
            let proof1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof s3
            ok (core.result.Result.Ok
              { proof := proof1
                selected_account_index := selected_account_index
                attempts := rp.attempts
                audit := rp.audit }, store1)
          | core.result.Result.Err error =>
            ok (core.result.Result.Err
              (ProverAspis.RealR1_client.publication.PublicationError.Afterstate error), store1))

private theorem bind_tc_eq {α β : Type} (m : Result α) (f : α → Result β) :
    (m >>= f) = Aeneas.Std.bind m f := rfl

theorem evalProgram_clientQuickPostFinishProg {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) (H : Hash) :
    evalProgram H (clientQuickPostFinishProg pub compiled rp store1) =
      WrapDCore.clientQuickPostFinish pub compiled H rp store1 := by
  unfold clientQuickPostFinishProg WrapDCore.clientQuickPostFinish
  simp only [Fix32Core.evalProgram_progBindConstRes, Fix32Core.evalProgram_progBindRes,
    bind_tc_eq]
  congr 1; funext selected_account_index
  rw [Fix32Core.evalProgram_packProg]
  congr 1; funext r
  cases r with
  | Err error => rfl
  | Ok body =>
    dsimp only
    simp only [Fix32Core.evalProgram_progBindRes, bind_tc_eq]
    rw [Fix32Core.evalProgram_verifyProg]
    congr 1; funext r1
    cases r1 <;> rfl

theorem queries_clientQuickPostFinishProg_le {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) (H : Hash) :
    queries H (clientQuickPostFinishProg pub compiled rp store1) ≤ Fix32Core.pubFinishQueriesCore := by
  unfold clientQuickPostFinishProg
  refine Fix32Core.queries_progBindConstRes_le H _ _ fun _ _ => ?_
  refine Fix32Core.queries_progBindRes_le_of H _ _ (B1 := 136) (B2 := 1390)
    (by decide : 136 + 1390 ≤ Fix32Core.pubFinishQueriesCore)
    (Fix32Core.queries_packProg_le pub _ H) fun r _ => ?_
  cases r with
  | Err _ => simp [queries]
  | Ok body =>
    refine Fix32Core.queries_progBindRes_le_of H _ _ (B1 := 1390) (B2 := 0) (by omega)
      (Fix32Core.queries_verifyProg_le pub _ H) fun r1 _ => ?_
    cases r1 <;> simp [queries]

theorem progAllQueries_clientQuickPostFinishProg {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) (H : Hash) :
    Fix32Core.progAllQueries H (Fix32Core.PostQueryClass pub (alloc.vec.Vec.deref rp.proof))
      (clientQuickPostFinishProg pub compiled rp store1) := by
  unfold clientQuickPostFinishProg
  refine Fix32Core.progAllQueries_progBindConstRes H _ _ _ fun _ _ => ?_
  refine Fix32Core.progAllQueries_progBindRes H _ _ _
    (Fix32Core.progAllQueries_mono H (fun _ h => Fix32Core.packQueryClass_to_postQueryClass h) _
      (Fix32Core.progAllQueries_packProg pub _ H)) fun r _ => ?_
  cases r with
  | Err _ => trivial
  | Ok body =>
    refine Fix32Core.progAllQueries_progBindRes H _ _ _
      (Fix32Core.progAllQueries_mono H (fun _ h => Fix32Core.postQueryClass_change_w h) _
        (Fix32Core.progAllQueries_verifyProg pub _ H)) fun r1 _ => ?_
    cases r1 <;> trivial

theorem progCountQueries_clientQuickPostFinishProg_O_zero {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) (H : Hash) :
    Fix32Core.progCountQueries H (Fix32Core.isClassO pub (alloc.vec.Vec.deref rp.proof))
      (clientQuickPostFinishProg pub compiled rp store1) = 0 :=
  Fix32Core.progCountQueries_eq_zero_of_disjoint H
    (Fix32Core.isClassO_disjoint_postQueryClass _ _) _
    (progAllQueries_clientQuickPostFinishProg pub compiled rp store1 H)

/-- Master distinct-query reduction for `clientQuickPostFinishProg`: for any predicate `C`
disjoint from `isMerkleQuery`, every `C`-query asked by `verifyProg` already appeared in
`packProg` on the same oracle `H` (`Fix32Core.verify_reads_prefix_append_merkle`), so the
distinct count of `C`-queries in `clientQuickPostFinishProg` is bounded by `packProg`'s count. -/
theorem clientQuickPostFinishProg_distinct_of_disjoint_merkle {S : Type}
    (H : Hash) (C : Bytes → Prop)
    (hdisj : ∀ q, Fix32Core.isMerkleQuery q → ¬ C q)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S)
    {B : Nat}
    (hpack_bound : Fix32Core.progCountQueries H C (Fix32Core.packProg pub (alloc.vec.Vec.deref rp.proof)) ≤ B) :
    Fix32Core.progDistinctQueries H C (clientQuickPostFinishProg pub compiled rp store1) ≤ B := by
  unfold clientQuickPostFinishProg Fix32Core.progBindConstRes Fix32Core.progBindRes
  rw [Fix32Core.progDistinctQueries_eq_dedup_length, progReadPairs_progBind]
  cases hm : Aeneas.Std.lift (Std.Usize.wrapping_sub rp.attempts 1#usize) with
  | vis e k' =>
    obtain ⟨err, herr⟩ := Fix32Core.result_vis_eq_fail e k'; rw [herr]
    simp [evalProgram, Result.match.fail, progReadPairs]
  | div => simp [evalProgram, Result.match.div, progReadPairs]
  | ret selected_account_index =>
    simp only [evalProgram, Result.match.ok, progReadPairs, List.nil_append]
    rw [← Fix32Core.progDistinctQueries_eq_dedup_length]
    set proof := alloc.vec.Vec.deref rp.proof
    cases hpk : evalProgram H (Fix32Core.packProg pub proof) with
    | vis e k' =>
      obtain ⟨err, herr⟩ := Fix32Core.result_vis_eq_fail e k'
      rw [Fix32Core.progDistinctQueries_eq_dedup_length, progReadPairs_progBind, hpk, herr]
      simp only [Result.match.fail, progReadPairs, List.append_nil]
      rw [← Fix32Core.progDistinctQueries_eq_dedup_length]
      exact (Fix32Core.progDistinctQueries_le_count H C _).trans hpack_bound
    | div =>
      rw [Fix32Core.progDistinctQueries_eq_dedup_length, progReadPairs_progBind, hpk]
      simp only [Result.match.div, progReadPairs, List.append_nil]
      rw [← Fix32Core.progDistinctQueries_eq_dedup_length]
      exact (Fix32Core.progDistinctQueries_le_count H C _).trans hpack_bound
    | ret r_prover =>
      cases r_prover with
      | Err error =>
        rw [Fix32Core.progDistinctQueries_eq_dedup_length, progReadPairs_progBind, hpk]
        simp only [Result.match.ok, progReadPairs, List.append_nil]
        rw [← Fix32Core.progDistinctQueries_eq_dedup_length]
        exact (Fix32Core.progDistinctQueries_le_count H C _).trans hpack_bound
      | Ok body =>
        have hpack_ok : ProverAspis.verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H =
            ok (core.result.Result.Ok body) := by
          rw [← Fix32Core.evalProgram_packProg pub proof H]; exact hpk
        obtain ⟨V_nm, M, hV_eq, hV_pref, hM_merkle, _, _⟩ :=
          Fix32Core.verify_reads_prefix_append_merkle H pub proof body hpack_ok
        have hdisj_M : ∀ pr ∈ M, ¬ C pr.1 := fun pr hpr => hdisj pr.1 (hM_merkle pr hpr)
        rw [Fix32Core.progDistinctQueries_progBind_of_prefix_append_disjoint H C
          (Fix32Core.packProg pub proof) _ V_nm M
          (by
            rw [hpk]
            simp only [Result.match.ok]
            rw [← hV_eq]
            exact progReadPairs_progBindRes_zero H _ _ (fun r1 _ => by cases r1 <;> rfl))
          hV_pref hdisj_M]
        exact (Fix32Core.progDistinctQueries_le_count H C _).trans hpack_bound

/-- **Explicit `Classical.choose`-Free `WrapD` Post-Processing Program of Record**
(`wrapDPostProgExplicit`): exact `WrapD` analogue of `Fix32Core.postRetryProg` with ZERO
`Classical.choose`, ZERO `Atomic`, ZERO `ProgressSink`, and ZERO `InvalidSuccessfulCount`
branches. Matches `evalProgram H` of both `WrapDPostEq.wrapDPostProgClass` and
`WrapDCore.wrapDPostProg` identically on every oracle `H` and every `quad`. -/
def wrapDPostProgExplicit {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck)) :
    HonestCall.Program Bytes State
      (Result ((core.result.Result
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S)) :=
  match quad.match with
  | .ok (core.result.Result.Err e, store1, _, _) =>
    .done (ok (core.result.Result.Err
      (WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.Prover
        (WrapD.Bridge.fromProverError e)), store1))
  | .ok (core.result.Result.Ok rp, store1, _, _) =>
    progBind (clientQuickPostFinishProg pub compiled rp store1) fun r =>
      .done (mapRes
        (fun (pubRes, store2) =>
          (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
            WrapD.Bridge.fromProverPubError pubRes, store2))
        r)
  | .vis i _ =>
    match i with | .fail e => .done (Result.fail e)
  | .div =>
    .done Result.div

/-- Exact read-list preservation helper for `progBind p (fun r => .done (f r))`:
post-mapping the result adds zero oracle queries. -/
private theorem progDistinctQueries_progBind_done {α β : Type}
    (H : Hash) (C : Bytes → Prop)
    (p : HonestCall.Program Bytes State α) (f : α → β) :
    Fix32Core.progDistinctQueries H C (progBind p (fun r => .done (f r))) =
      Fix32Core.progDistinctQueries H C p := by
  unfold Fix32Core.progDistinctQueries
  simp [progReadPairs_progBind, progReadPairs]

/-! ## 3. Complete Specification & WANTED Distinct-Read Theorems -/

/-- Complete characterization of `wrapDPostProgExplicit` on every oracle `H` and every `quad`
(100% unconditional — ZERO atomic, sink, or wrapper hypotheses):
1. Identical `evalProgram` to `WrapDPostEq.wrapDPostProgClass`;
2. Identical `evalProgram` to `WrapDCore.wrapDPostProg`;
3. `queries ≤ 1,526` (`Fix32Core.pubFinishQueriesCore`);
4. `progAllQueries H (PostQueryClass pub (quadReplySlice quad))`;
5. `progCountQueries H (isClassO pub (quadReplySlice quad)) = 0`;
6. `progDistinctQueries H isClassD ≤ 7`;
7. `progDistinctQueries H (fun q => ¬ isMerkleQuery q) ≤ 136`. -/
theorem wrapDPostProgExplicit_spec {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck))
    (H : Hash) :
    evalProgram H (wrapDPostProgExplicit pub compiled quad) =
      evalProgram H (wrapDPostProgClass pub compiled quad) ∧
    evalProgram H (wrapDPostProgExplicit pub compiled quad) =
      evalProgram H (WrapDCore.wrapDPostProg pub compiled quad) ∧
    queries H (wrapDPostProgExplicit pub compiled quad) ≤ Fix32Core.pubFinishQueriesCore ∧
    Fix32Core.progAllQueries H (Fix32Core.PostQueryClass pub (quadReplySlice quad))
      (wrapDPostProgExplicit pub compiled quad) ∧
    Fix32Core.progCountQueries H (Fix32Core.isClassO pub (quadReplySlice quad))
      (wrapDPostProgExplicit pub compiled quad) = 0 ∧
    Fix32Core.progDistinctQueries H Fix32Core.isClassD
      (wrapDPostProgExplicit pub compiled quad) ≤ 7 ∧
    Fix32Core.progDistinctQueries H (fun q => ¬ Fix32Core.isMerkleQuery q)
      (wrapDPostProgExplicit pub compiled quad) ≤ 136 := by
  have heq_class : evalProgram H (wrapDPostProgClass pub compiled quad) =
      evalProgram H (WrapDCore.wrapDPostProg pub compiled quad) :=
    (wrapDPostProgClass_spec pub compiled quad H).1
  cases quad with
  | vis i k =>
    obtain ⟨e, he⟩ := Fix32Core.result_vis_eq_fail i k
    rw [he] at heq_class ⊢
    have hprog : wrapDPostProgExplicit (E := E) (S := S) pub compiled (Result.fail e) =
        .done (Result.fail e) := by
      simp [wrapDPostProgExplicit, Result.match.fail]
    have hev : evalProgram H (wrapDPostProgExplicit (E := E) (S := S) pub compiled (Result.fail e)) =
        evalProgram H (WrapDCore.wrapDPostProg (E := E) (S := S) pub compiled (Result.fail e)) := by
      rw [hprog, wrapDPostProg_eval_eq]
      simp [evalProgram, bind_fail]
    rw [hprog] at hev ⊢
    exact ⟨hev.trans heq_class.symm, hev, Nat.zero_le _, trivial, rfl,
      by simp [Fix32Core.progDistinctQueries_done],
      by simp [Fix32Core.progDistinctQueries_done]⟩
  | div =>
    have hprog : wrapDPostProgExplicit (E := E) (S := S) pub compiled Result.div =
        .done Result.div := by
      simp [wrapDPostProgExplicit, Result.match.div]
    have hev : evalProgram H (wrapDPostProgExplicit (E := E) (S := S) pub compiled .div) =
        evalProgram H (WrapDCore.wrapDPostProg (E := E) (S := S) pub compiled .div) := by
      rw [hprog, wrapDPostProg_eval_eq]
      simp [evalProgram, bind_div]
    rw [hprog] at hev ⊢
    exact ⟨hev.trans heq_class.symm, hev, Nat.zero_le _, trivial, rfl,
      by simp [Fix32Core.progDistinctQueries_done],
      by simp [Fix32Core.progDistinctQueries_done]⟩
  | ret q =>
    rcases q with ⟨res, store1, prov1, chk1⟩
    rw [quadReplySlice_ok]
    cases res with
    | Err e =>
      have hprog : wrapDPostProgExplicit pub compiled (ok (.Err e, store1, prov1, chk1)) =
          .done (ok (core.result.Result.Err
            (WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.Prover
              (WrapD.Bridge.fromProverError e)), store1)) := by
        simp [wrapDPostProgExplicit, Result.match.ok]
      have hev : evalProgram H (wrapDPostProgExplicit pub compiled (ok (.Err e, store1, prov1, chk1))) =
          evalProgram H (WrapDCore.wrapDPostProg pub compiled (ok (.Err e, store1, prov1, chk1))) := by
        rw [hprog, wrapDPostProg_eval_eq, bind_ok]
        simp only [evalProgram, mapRes_ok]
        rfl
      rw [hprog] at hev ⊢
      exact ⟨hev.trans heq_class.symm, hev, Nat.zero_le _, trivial, rfl,
        by simp [Fix32Core.progDistinctQueries_done],
        by simp [Fix32Core.progDistinctQueries_done]⟩
    | Ok rp =>
      have hprog : wrapDPostProgExplicit pub compiled (ok (.Ok rp, store1, prov1, chk1)) =
          progBind (clientQuickPostFinishProg pub compiled rp store1) fun r =>
            .done (mapRes
              (fun (pubRes, store2) =>
                (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
                  WrapD.Bridge.fromProverPubError pubRes, store2))
              r) := by
        simp [wrapDPostProgExplicit, Result.match.ok]
      have hev : evalProgram H (wrapDPostProgExplicit pub compiled (ok (.Ok rp, store1, prov1, chk1))) =
          evalProgram H (WrapDCore.wrapDPostProg pub compiled (ok (.Ok rp, store1, prov1, chk1))) := by
        rw [hprog, wrapDPostProg_eval_eq, bind_ok]
        simp only [evalProgram_progBind, evalProgram]
        rw [evalProgram_clientQuickPostFinishProg]
      have hall : Fix32Core.progAllQueries H (Fix32Core.PostQueryClass pub (resReplySlice (.Ok rp)))
          (wrapDPostProgExplicit pub compiled (ok (.Ok rp, store1, prov1, chk1))) := by
        rw [hprog, Fix32Core.progAllQueries_progBind]
        exact ⟨progAllQueries_clientQuickPostFinishProg pub compiled rp store1 H, trivial⟩
      refine ⟨hev.trans heq_class.symm, hev, ?_, hall, ?_, ?_, ?_⟩
      · rw [hprog]
        simp only [queries_progBind, queries, Nat.add_zero]
        exact queries_clientQuickPostFinishProg_le pub compiled rp store1 H
      · exact Fix32Core.progCountQueries_eq_zero_of_disjoint H
          (Fix32Core.isClassO_disjoint_postQueryClass _ _) _ hall
      · rw [hprog, progDistinctQueries_progBind_done]
        exact clientQuickPostFinishProg_distinct_of_disjoint_merkle H Fix32Core.isClassD
          (fun _ hM hD => Fix32Core.isClassD_disjoint_isMerkleQuery hD hM)
          pub compiled rp store1
          (Fix32Core.progCountQueries_packProg_D_le pub _ H)
      · rw [hprog, progDistinctQueries_progBind_done]
        exact clientQuickPostFinishProg_distinct_of_disjoint_merkle H
          (fun q => ¬ Fix32Core.isMerkleQuery q)
          (fun _ hM hNot => hNot hM)
          pub compiled rp store1
          ((Fix32Core.progCountQueries_le_queries H _ _).trans
            (Fix32Core.queries_packProg_le pub _ H))

/-- **WANTED — Distinct Duplex Frames (`≤ 7`) for `WrapD` Post-Processing**:
in any run of `wrapDPostProgExplicit` (the explicit `Classical.choose`-free realization of
`wrapDPostProgClass` built from `packProg`/`verifyProg`) on any oracle `H`, the number of
DISTINCT query inputs of class `D` (rows `33..39`, labels `193..199`) is at most `7` (NOT `14`).
Exact `WrapD` analogue of `Fix32Core.pageOutPostProg_distinct_duplex_le_7`.
100% unconditional, ZERO atomic/sink/wrapper hypotheses. -/
theorem wrapDPostProgClass_distinct_duplex_le_7 {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck))
    (H : Hash) :
    Fix32Core.progDistinctQueries H Fix32Core.isClassD
      (wrapDPostProgExplicit pub compiled quad) ≤ 7 :=
  (wrapDPostProgExplicit_spec pub compiled quad H).2.2.2.2.2.1

/-- **WANTED — Distinct Non-Merkle Queries (`≤ 136`) for `WrapD` Post-Processing**:
in any run of `wrapDPostProgExplicit` on any oracle `H`, the number of DISTINCT non-Merkle
query inputs (`¬ isMerkleQuery`) is at most `136` (NOT `272`).
Exact `WrapD` analogue of `Fix32Core.pageOutPostProg_distinct_nonMerkle_le_136`.
100% unconditional, ZERO atomic/sink/wrapper hypotheses. -/
theorem wrapDPostProgClass_distinct_nonMerkle_le_136 {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck))
    (H : Hash) :
    Fix32Core.progDistinctQueries H (fun q => ¬ Fix32Core.isMerkleQuery q)
      (wrapDPostProgExplicit pub compiled quad) ≤ 136 :=
  (wrapDPostProgExplicit_spec pub compiled quad H).2.2.2.2.2.2

/-- **WANTED — Combined Composable Statement for Redirect Join (`WrapD`)**:
packages `wrapDPostProgClass` with a SINGLE `HonestCall.Program` (`wrapDPostProgExplicit`)
simultaneously witnessing:
- exact evaluation (`evalProgram H prog = evalProgram H (wrapDPostProgClass pub compiled quad)`),
- total query bound `≤ pubFinishQueriesCore = 1,526`,
- `PostQueryClass` membership for all queries,
- `0` Class-O queries,
- `≤ 7` DISTINCT Class-D (rows `33..39`) duplex query inputs,
- `≤ 136` DISTINCT non-Merkle query inputs.
Exact `WrapD` analogue of `Fix32Core.pageOutPostProg_oracleBoundedIn_distinct_bounds`.
100% unconditional, ZERO atomic/sink/wrapper hypotheses. -/
theorem wrapDPostProgClass_oracleBoundedIn_distinct_bounds {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck)) :
    ∃ prog : HonestCall.Program Bytes State
      (Result ((core.result.Result
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S)),
      (∀ H, evalProgram H prog = evalProgram H (wrapDPostProgClass pub compiled quad)) ∧
      (∀ H, queries H prog ≤ Fix32Core.pubFinishQueriesCore) ∧
      (∀ H, Fix32Core.progAllQueries H (Fix32Core.PostQueryClass pub (quadReplySlice quad)) prog) ∧
      (∀ H, Fix32Core.progCountQueries H (Fix32Core.isClassO pub (quadReplySlice quad)) prog = 0) ∧
      (∀ H, Fix32Core.progDistinctQueries H Fix32Core.isClassD prog ≤ 7) ∧
      (∀ H, Fix32Core.progDistinctQueries H (fun q => ¬ Fix32Core.isMerkleQuery q) prog ≤ 136) :=
  ⟨wrapDPostProgExplicit pub compiled quad,
    fun H => (wrapDPostProgExplicit_spec pub compiled quad H).1,
    fun H => (wrapDPostProgExplicit_spec pub compiled quad H).2.2.1,
    fun H => (wrapDPostProgExplicit_spec pub compiled quad H).2.2.2.1,
    fun H => (wrapDPostProgExplicit_spec pub compiled quad H).2.2.2.2.1,
    fun H => (wrapDPostProgExplicit_spec pub compiled quad H).2.2.2.2.2.1,
    fun H => (wrapDPostProgExplicit_spec pub compiled quad H).2.2.2.2.2.2⟩

/-! ## 4. WANTED Per-Call Forms for `WrapDCore.emittedWrapDCall` (ZERO Wrapper / Atomic / Sink Hypotheses) -/

/-- **WANTED (Bare Decomposition Form) — Full Per-Call Read-List Decomposition with
`PostQueryClass` and Distinct-Read Bounds for `emittedWrapDCall`**:
For ANY `HonestCall.Program` `retryProg` computing the emitted `client-quick` retry at
`Asm.oracleDigest`, the composed program
`fullProg := progBind retryProg (wrapDPostProgExplicit (publicOfPayment payment compiled) compiled)`
satisfies, on EVERY oracle `H : Hash`:
1. `evalProgram H fullProg = emittedWrapDCall ent st payment compiled store entropy H keys`;
2. `progReadPairs H fullProg = progReadPairs H retryProg ++ progReadPairs H (postProg (evalProgram H retryProg))`;
3. EVERY query `q` in the post-processing read list satisfies `PostQueryClass`;
4. `(progReadPairs H (postProg (evalProgram H retryProg))).length ≤ 1,526`;
5. `progCountQueries H (isClassO ...) (postProg (evalProgram H retryProg)) = 0`;
6. `progDistinctQueries H isClassD (postProg (evalProgram H retryProg)) ≤ 7`;
7. `progDistinctQueries H (fun q => ¬ isMerkleQuery q) (postProg (evalProgram H retryProg)) ≤ 136`;
8. `queries H fullProg ≤ queries H retryProg + 1,526`;
9. `(progReadPairs H fullProg).length ≤ (progReadPairs H retryProg).length + 1,526`.
ZERO atomic, sink, or wrapper hypotheses. -/
theorem wrapD_oracle_program_decomposition_postClass_distinct {E S : Type}
    (ent : EntropySource E) (st : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (retryProg : HonestCall.Program Bytes State
      (Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck)))
    (hretry : ∀ H : Hash,
      evalProgram H retryProg =
      ProverAspis.prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          ent)
        st
        ProverAspis.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (WrapDCore.publicOfPayment payment compiled) compiled ProverAspis.transport.Variant.S2
        H store { keys := keys, entered := 0#usize, entropy := entropy } ()) :
    let postProg := wrapDPostProgExplicit (E := E) (S := S) (WrapDCore.publicOfPayment payment compiled) compiled
    let fullProg := progBind retryProg postProg
    (∀ H, evalProgram H fullProg =
      WrapDCore.emittedWrapDCall ent st payment compiled store entropy H keys) ∧
    (∀ H, progReadPairs H fullProg =
      progReadPairs H retryProg ++ progReadPairs H (postProg (evalProgram H retryProg))) ∧
    (∀ H, ∀ q ∈ (progReadPairs H (postProg (evalProgram H retryProg))).map Prod.fst,
      Fix32Core.PostQueryClass (WrapDCore.publicOfPayment payment compiled)
        (quadReplySlice (evalProgram H retryProg)) q) ∧
    (∀ H, (progReadPairs H (postProg (evalProgram H retryProg))).length ≤ 1526) ∧
    (∀ H, Fix32Core.progCountQueries H
      (Fix32Core.isClassO (WrapDCore.publicOfPayment payment compiled)
        (quadReplySlice (evalProgram H retryProg)))
      (postProg (evalProgram H retryProg)) = 0) ∧
    (∀ H, Fix32Core.progDistinctQueries H Fix32Core.isClassD
      (postProg (evalProgram H retryProg)) ≤ 7) ∧
    (∀ H, Fix32Core.progDistinctQueries H (fun q => ¬ Fix32Core.isMerkleQuery q)
      (postProg (evalProgram H retryProg)) ≤ 136) ∧
    (∀ H, queries H fullProg ≤ queries H retryProg + 1526) ∧
    (∀ H, (progReadPairs H fullProg).length ≤ (progReadPairs H retryProg).length + 1526) := by
  intro postProg fullProg
  have hdec := WrapDCore.wrapD_oracle_program_decomposition ent st payment compiled store entropy keys
    retryProg hretry
  refine ⟨fun H => ?_, fun H => progReadPairs_progBind H retryProg postProg,
    fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · rw [evalProgram_progBind]
    rw [(wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (evalProgram H retryProg) H).2.1]
    have h1 := hdec.1 H
    rw [evalProgram_progBind] at h1
    exact h1
  · exact (Fix32Core.progAllQueries_iff_mem_reads H _ _).1
      (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
        (evalProgram H retryProg) H).2.2.2.1
  · rw [progReadPairs_length_eq_queries]
    exact (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (evalProgram H retryProg) H).2.2.1
  · exact (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (evalProgram H retryProg) H).2.2.2.2.1
  · exact (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (evalProgram H retryProg) H).2.2.2.2.2.1
  · exact (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (evalProgram H retryProg) H).2.2.2.2.2.2
  · rw [queries_progBind]
    exact Nat.add_le_add_left
      (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
        (evalProgram H retryProg) H).2.2.1 _
  · rw [progReadPairs_length_eq_queries, progReadPairs_length_eq_queries, queries_progBind]
    exact Nat.add_le_add_left
      (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
        (evalProgram H retryProg) H).2.2.1 _

/-- **WANTED (Per-Call Form of Record) — Full Per-Call Read-List, `PostQueryClass`, and
Distinct-Read Bounds Directly from `honestCallGuarded21`**
(`ManySpend.Capacity.native_read_envelope`, ZERO wrapper, atomic, sink, or read-count hypotheses):
Reads of `emittedWrapDCall` equal the retry reads `(MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).1`
(at most `providerReadCap = 28,423,216`) followed by post-processing reads that ALL satisfy
`PostQueryClass`, at most `1,526` of them (`0` Class-O), at most `7` distinct Class-D duplex
query inputs, at most `136` distinct non-Merkle query inputs, total `≤ 28,424,742`. -/
theorem wrapD_reads_postClass_distinct_of_honestCallGuarded21 {C D E : Type}
    (s : CallInputs21 C D)
    (ent : EntropySource E)
    (stStore : StateOnlyMaskNonceStore Store)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : Store) (entropy : E) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (payload : Nat → PVSim.Causal.Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (hModel : ∀ H : Hash,
      ∃ p' : RealR1_client.publication.PublicationSecrets E,
        prover.prove_masked_retrying_from_timed_with_digest
          Asm.oracleDigest
          (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            ent)
          stStore
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          (WrapDCore.publicOfPayment payment compiled) compiled ProverAspis.transport.Variant.S2
          H store { keys := keys, entered := 0#usize, entropy := entropy } () =
        callEncoding payload fatal p'
          (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2) :
    let postProgOf : CallResult21 →
        HonestCall.Program Bytes State
          (Result ((core.result.Result
            WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
            WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × Store)) :=
      fun cr =>
        wrapDPostProgExplicit (E := E) (S := Store) (WrapDCore.publicOfPayment payment compiled) compiled
          (ok (callOutcomeCode payload fatal cr.outcome, cr.store,
            { keys := keys, entered := 0#usize, entropy := entropy }, ()))
    let prog := progBind (memoProgToHCProg (honestCallGuarded21 s store)) postProgOf
    (∀ H, evalProgram H prog =
      WrapDCore.emittedWrapDCall ent stStore payment compiled store entropy H keys) ∧
    (∀ H, progReadPairs H prog =
      (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).1 ++
      progReadPairs H (postProgOf (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2)) ∧
    (∀ H, ∀ q ∈ (progReadPairs H (postProgOf
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2)).map Prod.fst,
      Fix32Core.PostQueryClass (WrapDCore.publicOfPayment payment compiled)
        (resReplySlice (callOutcomeCode payload fatal
          (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.outcome)) q) ∧
    (∀ H, (progReadPairs H (postProgOf
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2)).length ≤ 1526) ∧
    (∀ H, Fix32Core.progCountQueries H
      (Fix32Core.isClassO (WrapDCore.publicOfPayment payment compiled)
        (resReplySlice (callOutcomeCode payload fatal
          (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.outcome)))
      (postProgOf (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2) = 0) ∧
    (∀ H, Fix32Core.progDistinctQueries H Fix32Core.isClassD
      (postProgOf (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2) ≤ 7) ∧
    (∀ H, Fix32Core.progDistinctQueries H (fun q => ¬ Fix32Core.isMerkleQuery q)
      (postProgOf (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2) ≤ 136) ∧
    (∀ H, queries H prog ≤ ManySpend.Capacity.providerReadCap + 1526) ∧
    (∀ H, (progReadPairs H prog).length ≤ ManySpend.Capacity.providerReadCap + 1526) := by
  intro postProgOf prog
  have hbase := WrapDCore.wrapD_reads_le_of_honestCallGuarded21 s ent stStore payment compiled
    store entropy keys payload fatal hModel
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_,
    fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · rw [evalProgram_progBind, evalProgram_memoProgToHCProg]
    dsimp only [postProgOf]
    rw [(wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).2.1]
    have h1 := hbase.1 H
    rw [evalProgram_progBind, evalProgram_memoProgToHCProg] at h1
    exact h1
  · rw [progReadPairs_progBind, progReadPairs_memoProgToHCProg, evalProgram_memoProgToHCProg]
  · have h := (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (ok (callOutcomeCode payload fatal
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.outcome,
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.store,
        { keys := keys, entered := 0#usize, entropy := entropy }, ())) H).2.2.2.1
    rw [quadReplySlice_ok] at h
    exact (Fix32Core.progAllQueries_iff_mem_reads H _ _).1 h
  · rw [progReadPairs_length_eq_queries]
    exact (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).2.2.1
  · have h := (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (ok (callOutcomeCode payload fatal
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.outcome,
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.store,
        { keys := keys, entered := 0#usize, entropy := entropy }, ())) H).2.2.2.2.1
    rwa [quadReplySlice_ok] at h
  · exact (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).2.2.2.2.2.1
  · exact (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).2.2.2.2.2.2
  · rw [queries_progBind, queries_memoProgToHCProg, evalProgram_memoProgToHCProg]
    exact Nat.add_le_add (ManySpend.Capacity.native_read_envelope H s store)
      (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).2.2.1
  · rw [progReadPairs_length_eq_queries, queries_progBind, queries_memoProgToHCProg,
      evalProgram_memoProgToHCProg]
    exact Nat.add_le_add (ManySpend.Capacity.native_read_envelope H s store)
      (wrapDPostProgExplicit_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).2.2.1

end PTOP.R2L.WrapDPostEq
end
