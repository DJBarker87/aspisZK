import WrapDCore
import RSupQClassVerify

/-!
# RSupWrapDPost — Classified Post-Processing & Per-Call Read-List Bounds for Emitted `WrapD`

Family-free and `WrapAspis`-free (`import WrapDCore`, `import RSupQClassVerify`; ZERO `WrapAspis`,
ZERO `Fix32ObjCore`, ZERO `FixQuick*`, `FixWrapTheorem`, `MsFinal*`, `R2LPAll*`, `PvFinal*`,
`MultiStart*`, `WireMulti*`). Namespace: `PTOP.R2L.WrapDPostEq`.

Provides the `WrapD`-only declarations of the redirect-support layer (all `WrapAspis` /
`pageOutPostProg` comparison and transfer lemmas dropped):
- `resReplySlice`, `quadReplySlice`, `quadReplySlice_ok`, `wrapDPostProg_eval_eq`;
- `nil_not_postQueryClass`, `oracleBounded_not_unique_reads`;
- `clientQuickPostFinish_oracleBoundedIn`, `clientQuickPostFinish_oracleBoundedInCount_O_zero`;
- `wrapDPostProgClass`, `wrapDPostProgClass_spec`;
- `wrapDPostProg_oracleBoundedIn`, `wrapDPostProg_oracleBoundedInCount_O_zero`;
- `wrapDPostRetry_oracleBoundedIn`, `wrapDPostRetry_oracleBoundedInCount_O_zero`;
- `transfer_clientQuickPostFinish_reads_to_wrapD`;
- `wrapD_oracle_program_decomposition_postClass`, `wrapD_reads_postClass_of_honestCallGuarded21`.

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


/-! ## 2. Local Helpers & Unfolding of `WrapDCore.wrapDPostProg` -/

private theorem bind_congr_right_pe {α β : Type} (r : Result α) {k1 k2 : α → Result β}
    (hk : ∀ a, k1 a = k2 a) :
    Aeneas.Std.bind r k1 = Aeneas.Std.bind r k2 := by
  have : k1 = k2 := funext hk
  rw [this]

private theorem fail_not_ok_pe {α : Type} {e : Aeneas.Std.Error} {a : α}
    (h : Aeneas.Std.Result.fail e = ok a) : False := by
  have hm := congrArg Result.match h
  simp only [Result.match.fail, Result.match.ok] at hm
  cases hm

private theorem vis_not_ok_pe {α : Type} {i : RustEffect.Input}
    {k : RustEffect.Output i → Result α} {a : α}
    (h : Result.vis i k = ok a) : False := by
  obtain ⟨e, he⟩ := Fix32Core.result_vis_eq_fail i k
  rw [he] at h
  exact fail_not_ok_pe h

private theorem div_not_ok_pe {α : Type} {a : α}
    (h : (Result.div : Result α) = ok a) : False := by
  have hm := congrArg Result.match h
  simp only [Result.match.div, Result.match.ok] at hm
  cases hm

/-- Reply proof slice extracted from a `ProverAspis` retry result (`rp.proof` on `.Ok`, empty on `.Err`). -/
def resReplySlice
    (res : core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) :
    Slice U8 :=
  match res with
  | .Ok rp => alloc.vec.Vec.deref rp.proof
  | .Err _ => Slice.from [] (by simp)

/-- Reply proof slice extracted from a `WrapD` retry outcome `quad`. -/
def quadReplySlice {E S : Type}
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck)) : Slice U8 :=
  if h : ∃ x, quad = ok x then
    resReplySlice (Classical.choose h).1
  else
    Slice.from [] (by simp)

@[simp] theorem quadReplySlice_ok {E S : Type}
    (res : core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error)
    (store1 : S)
    (prov1 : ProverAspis.RealR1_client.publication.PublicationSecrets E)
    (chk1 : ProverAspis.prover.NonDegenerateCheck) :
    quadReplySlice (ok (res, store1, prov1, chk1)) = resReplySlice res := by
  unfold quadReplySlice
  have hex : ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck,
      ok (res, store1, prov1, chk1) = ok x := ⟨_, rfl⟩
  rw [dif_pos hex]
  have hch := Fix32Core.res_ok_inj (Classical.choose_spec hex).symm
  rw [hch]

/-- Exact evaluation formula for `WrapDCore.wrapDPostProg` on every oracle `H` and every `quad`. -/
theorem wrapDPostProg_eval_eq {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (H : Hash)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck)) :
    evalProgram H (WrapDCore.wrapDPostProg pub compiled quad) =
    Aeneas.Std.bind quad fun (res, store1, _, _) =>
      mapRes
        (fun (pubRes, store2) =>
          (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
            WrapD.Bridge.fromProverPubError pubRes, store2))
        (match res with
         | core.result.Result.Ok rp => WrapDCore.clientQuickPostFinish pub compiled H rp store1
         | core.result.Result.Err e =>
           ok (core.result.Result.Err
             (ProverAspis.RealR1_client.publication.PublicationError.Prover e), store1)) := by
  cases quad with
  | vis i k =>
    obtain ⟨e, he⟩ := Fix32Core.result_vis_eq_fail i k
    have hno : ¬ ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck,
        Result.vis i k = ok x := fun ⟨_, hx⟩ => vis_not_ok_pe hx
    unfold WrapDCore.wrapDPostProg
    rw [dif_neg hno]
    simp only [evalProgram, he, Aeneas.Std.bind_fail]
  | div =>
    have hno : ¬ ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck,
        Result.div = ok x := fun ⟨_, hx⟩ => div_not_ok_pe hx
    unfold WrapDCore.wrapDPostProg
    rw [dif_neg hno]
    simp only [evalProgram, Aeneas.Std.bind_div]
  | ret q =>
    have hex : ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck,
        ok q = ok x := ⟨q, rfl⟩
    have hch : Classical.choose hex = q := Fix32Core.res_ok_inj (Classical.choose_spec hex).symm
    unfold WrapDCore.wrapDPostProg
    rw [dif_pos hex, hch]
    rcases q with ⟨res, store1, prov1, chk1⟩
    cases res with
    | Err e =>
      simp only [evalProgram, bind_ok, mapRes_ok]; rfl
    | Ok rp =>
      have hspec := Classical.choose_spec (WrapDCore.clientQuickPostFinish_oracleBounded pub compiled rp store1)
      simp only [evalProgram_progBind, evalProgram, bind_ok]
      rw [hspec.1 H]


/-! ## 4. Formal Obstruction Finding on `Classical.choose (OracleBounded _ 1526)` -/

/-- Every query in `PostQueryClass` is non-empty, so `[]` is strictly Class O. -/
theorem nil_not_postQueryClass
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8) :
    ¬ Fix32Core.PostQueryClass pub w [] := by
  intro h
  cases h <;>
    simp [Fix32Core.qNodeAddress, Fix32Core.qSaltedLeafAddress,
      Fix32Core.qOpeningAbsorbAddress, Fix32Core.qSemanticInitAddress,
      Fix32Core.qSemanticAbsorbAddress, Fix32Core.qOpeningReseedAddress,
      Fix32Core.qChallengeInput, Fix32Core.qAdvanceInput,
      Fix32Core.qSemanticDomainV2, Fix32Core.qOpeningDomainP3]

/-- **Formal Obstruction Finding**: `OracleBounded f B` (a `Prop` existential) does NOT determine
`progReadPairs` or `progAllQueries`: for any `Program` `p` computing `f` with `queries ≤ B`
(`B < 1526`), `p' := Program.ask [] (fun _ => p)` satisfies the exact same `OracleBounded f 1526`
specification (`evalProgram H p' = f H`, `queries H p' ≤ 1526`), yet `progReadPairs H p' ≠ progReadPairs H p`
and `¬ progAllQueries H (PostQueryClass pub w) p'` on every oracle `H`.
Consequently, `Classical.choose (clientQuickPostFinish_oracleBounded ...)` inside the frozen
`WrapDCore.wrapDPostProg` cannot have `progReadPairs` or `progAllQueries` proved for its opaque
chosen term; `wrapDPostProgClass` below supplies the classified `Program` with identical
`evalProgram` and proved `PostQueryClass` on every read. -/
theorem oracleBounded_not_unique_reads {α : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8)
    (f : Hash → α) (p : HonestCall.Program Bytes State α)
    (heval : ∀ H, evalProgram H p = f H)
    (hq : ∀ H, queries H p ≤ Fix32Core.pubFinishQueriesCore - 1) :
    let p' : HonestCall.Program Bytes State α := HonestCall.Program.ask [] (fun _ => p)
    (∀ H, evalProgram H p' = f H) ∧
    (∀ H, queries H p' ≤ Fix32Core.pubFinishQueriesCore) ∧
    (∀ H, progReadPairs H p' ≠ progReadPairs H p) ∧
    (∀ H, ¬ Fix32Core.progAllQueries H (Fix32Core.PostQueryClass pub w) p') := by
  intro p'
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · simpa [p', evalProgram] using heval H
  · have hqH := hq H
    have h1526 : Fix32Core.pubFinishQueriesCore = 1526 := rfl
    simp only [p', queries]
    omega
  · intro heq
    have hlen := congrArg List.length heq
    simp [p', progReadPairs] at hlen
  · intro hall
    exact nil_not_postQueryClass pub w hall.1

/-! ## 5. WANTED (2): Transferred `OracleBoundedIn` / Class-O = 0 Statements & Canonical Classified `Program` -/

/-- **Unconditional (ZERO atomic/sink hypotheses)** `OracleBoundedIn` at `1,526` with
`PostQueryClass` directly for `WrapDCore.clientQuickPostFinish`. -/
theorem clientQuickPostFinish_oracleBoundedIn {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) :
    Fix32Core.OracleBoundedIn
      (fun H => WrapDCore.clientQuickPostFinish pub compiled H rp store1)
      Fix32Core.pubFinishQueriesCore
      (Fix32Core.PostQueryClass pub (alloc.vec.Vec.deref rp.proof)) := by
  rw [← Fix32Core.obiRes_iff_obi]
  unfold WrapDCore.clientQuickPostFinish
  apply Fix32Core.obiRes_bind_const; intro sel
  refine Fix32Core.obiRes_bind_id_sub
    ((Fix32Core.obiRes_iff_obi _ 136 _).2
      (Fix32Core.one_tx_pack_oracleBoundedIn_uncond pub (alloc.vec.Vec.deref rp.proof)))
    (by decide : 136 ≤ Fix32Core.pubFinishQueriesCore) fun r => ?_
  cases r with
  | Err error =>
    exact Fix32Core.obiRes_mono_B (Fix32Core.obiRes_const _ _) (Nat.zero_le _)
  | Ok body =>
    dsimp only
    refine Fix32Core.obiRes_bind_id_sub
      ((Fix32Core.obiRes_iff_obi _ 1390 _).2
        (Fix32Core.obi_mono_P
          (Fix32Core.one_tx_verify_unobserved_oracleBoundedIn_uncond pub (alloc.vec.Vec.deref body))
          (fun _ h => Fix32Core.postQueryClass_change_w h)))
      (by decide : 1390 ≤ Fix32Core.pubFinishQueriesCore - 136) fun r1 => ?_
    cases r1 with
    | Err error =>
      exact Fix32Core.obiRes_mono_B (Fix32Core.obiRes_const _ _) (Nat.zero_le _)
    | Ok _ =>
      exact Fix32Core.obiRes_mono_B (Fix32Core.obiRes_const _ _) (Nat.zero_le _)

/-- Unconditional Class-O count = `0` for `WrapDCore.clientQuickPostFinish`. -/
theorem clientQuickPostFinish_oracleBoundedInCount_O_zero {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) :
    Fix32Core.OracleBoundedInCount
      (fun H => WrapDCore.clientQuickPostFinish pub compiled H rp store1)
      Fix32Core.pubFinishQueriesCore
      (Fix32Core.PostQueryClass pub (alloc.vec.Vec.deref rp.proof))
      (Fix32Core.isClassO pub (alloc.vec.Vec.deref rp.proof)) 0 :=
  Fix32Core.obi_to_obic_zero
    (clientQuickPostFinish_oracleBoundedIn pub compiled rp store1)
    (Fix32Core.isClassO_disjoint_postQueryClass _ _)

/-- **Canonical Classified Post-Processing `HonestCall.Program` for `WrapD`** (`wrapDPostProgClass`):
Same structure and exact same `evalProgram H` as `WrapDCore.wrapDPostProg` on EVERY oracle `H`
and EVERY `quad`, with **ZERO** atomic/sink hypotheses, AND constructed from
`clientQuickPostFinish_oracleBoundedIn` so EVERY read along its run satisfies `PostQueryClass`
(`≤ 1,526` reads, `0` Class-O reads). -/
def wrapDPostProgClass {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck)) :
    HonestCall.Program Bytes State
      (Result ((core.result.Result
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S)) :=
  if h : ∃ x, quad = ok x then
    match Classical.choose h with
    | (core.result.Result.Err e, store1, _, _) =>
      .done (ok (core.result.Result.Err
        (WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.Prover
          (WrapD.Bridge.fromProverError e)), store1))
    | (core.result.Result.Ok rp, store1, _, _) =>
      let p := Classical.choose (clientQuickPostFinish_oracleBoundedIn pub compiled rp store1)
      progBind p fun r =>
        .done (mapRes
          (fun (pubRes, store2) =>
            (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
              WrapD.Bridge.fromProverPubError pubRes, store2))
          r)
  else
    .done (Aeneas.Std.bind quad fun _ => Result.div)

/-- Complete characterization of `wrapDPostProgClass` on every oracle `H` and every `quad`
(ZERO atomic/sink hypotheses):
1. Identical `evalProgram` to `WrapDCore.wrapDPostProg`;
2. `queries ≤ 1,526`;
3. `progAllQueries H (PostQueryClass pub (quadReplySlice quad))`;
4. `progCountQueries H (isClassO pub (quadReplySlice quad)) = 0`. -/
theorem wrapDPostProgClass_spec {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck))
    (H : Hash) :
    evalProgram H (wrapDPostProgClass pub compiled quad) =
      evalProgram H (WrapDCore.wrapDPostProg pub compiled quad) ∧
    queries H (wrapDPostProgClass pub compiled quad) ≤ Fix32Core.pubFinishQueriesCore ∧
    Fix32Core.progAllQueries H (Fix32Core.PostQueryClass pub (quadReplySlice quad))
      (wrapDPostProgClass pub compiled quad) ∧
    Fix32Core.progCountQueries H (Fix32Core.isClassO pub (quadReplySlice quad))
      (wrapDPostProgClass pub compiled quad) = 0 := by
  cases quad with
  | vis i k =>
    obtain ⟨e, he⟩ := Fix32Core.result_vis_eq_fail i k
    have hno : ¬ ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck,
        Result.vis i k = ok x := fun ⟨_, hx⟩ => vis_not_ok_pe hx
    unfold wrapDPostProgClass WrapDCore.wrapDPostProg
    simp only [hno, ↓reduceDIte]
    exact ⟨trivial, Nat.zero_le _, trivial, rfl⟩
  | div =>
    have hno : ¬ ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck,
        Result.div = ok x := fun ⟨_, hx⟩ => div_not_ok_pe hx
    unfold wrapDPostProgClass WrapDCore.wrapDPostProg
    simp only [hno, ↓reduceDIte]
    exact ⟨trivial, Nat.zero_le _, trivial, rfl⟩
  | ret q =>
    have hex : ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck,
        ok q = ok x := ⟨q, rfl⟩
    have hch : Classical.choose hex = q := Fix32Core.res_ok_inj (Classical.choose_spec hex).symm
    rcases q with ⟨res, store1, prov1, chk1⟩
    rw [quadReplySlice_ok]
    unfold wrapDPostProgClass
    rw [dif_pos hex, hch]
    rw [wrapDPostProg_eval_eq, bind_ok]
    cases res with
    | Err e =>
      exact ⟨by simp only [evalProgram, mapRes_ok]; rfl, Nat.zero_le _, trivial, rfl⟩
    | Ok rp =>
      have hspec := Classical.choose_spec (clientQuickPostFinish_oracleBoundedIn pub compiled rp store1)
      have hall : Fix32Core.progAllQueries H (Fix32Core.PostQueryClass pub (resReplySlice (.Ok rp)))
          (progBind (Classical.choose (clientQuickPostFinish_oracleBoundedIn pub compiled rp store1))
            (fun r => .done (mapRes
              (fun (pubRes, store2) =>
                (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
                  WrapD.Bridge.fromProverPubError pubRes, store2)) r))) := by
        rw [Fix32Core.progAllQueries_progBind]
        exact ⟨hspec.2.2 H, trivial⟩
      refine ⟨?_, ?_, hall, ?_⟩
      · simp only [evalProgram_progBind, evalProgram]
        rw [hspec.1 H]
      · simp only [queries_progBind, queries, Nat.add_zero]
        exact hspec.2.1 H
      · exact Fix32Core.progCountQueries_eq_zero_of_disjoint H
          (Fix32Core.isClassO_disjoint_postQueryClass _ _) _ hall

/-- **WANTED (2) — Unconditional (ZERO atomic/sink hypotheses) `OracleBoundedIn` at `1,526` with
`PostQueryClass` for `WrapDCore.wrapDPostProg`**. -/
theorem wrapDPostProg_oracleBoundedIn {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck)) :
    Fix32Core.OracleBoundedIn
      (fun H => evalProgram H (WrapDCore.wrapDPostProg pub compiled quad))
      Fix32Core.pubFinishQueriesCore
      (Fix32Core.PostQueryClass pub (quadReplySlice quad)) :=
  ⟨wrapDPostProgClass pub compiled quad,
    fun H => (wrapDPostProgClass_spec pub compiled quad H).1,
    fun H => (wrapDPostProgClass_spec pub compiled quad H).2.1,
    fun H => (wrapDPostProgClass_spec pub compiled quad H).2.2.1⟩

/-- **WANTED (2) — Unconditional Class-O count = `0` for `WrapDCore.wrapDPostProg`**. -/
theorem wrapDPostProg_oracleBoundedInCount_O_zero {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck)) :
    Fix32Core.OracleBoundedInCount
      (fun H => evalProgram H (WrapDCore.wrapDPostProg pub compiled quad))
      Fix32Core.pubFinishQueriesCore
      (Fix32Core.PostQueryClass pub (quadReplySlice quad))
      (Fix32Core.isClassO pub (quadReplySlice quad)) 0 :=
  Fix32Core.obi_to_obic_zero
    (wrapDPostProg_oracleBoundedIn pub compiled quad)
    (Fix32Core.isClassO_disjoint_postQueryClass _ _)


/-- Unconditional `OracleBoundedIn` at `1,526` for `WrapDCore.wrapDPostRetry` (all branches). -/
theorem wrapDPostRetry_oracleBoundedIn {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (dwpub : WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hto : WrapD.Bridge.toProverPublic dwpub = pub)
    (res : core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error)
    (store1 : S) (entered : Std.Usize) :
    Fix32Core.OracleBoundedIn
      (fun H => WrapDCore.wrapDPostRetry (WrapDCore.fromProverCompiled compiled) dwpub H
        (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverRetriedProof
          WrapD.Bridge.fromProverError res) store1 entered)
      Fix32Core.pubFinishQueriesCore
      (Fix32Core.PostQueryClass pub (resReplySlice res)) := by
  have heq :
      (fun H => WrapDCore.wrapDPostRetry (WrapDCore.fromProverCompiled compiled) dwpub H
        (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverRetriedProof
          WrapD.Bridge.fromProverError res) store1 entered) =
      (fun H => mapRes
        (fun (pubRes, s2) =>
          (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
            WrapD.Bridge.fromProverPubError pubRes, s2))
        (WrapDCore.clientQuickPostProcess pub compiled H res store1 entered)) :=
    funext fun H => WrapDCore.wrapDPostRetry_eq_map_clientQuickPostProcess pub compiled dwpub hto H
      res store1 entered
  rw [heq]
  apply Fix32Core.obi_map
  cases res with
  | Err e =>
    unfold WrapDCore.clientQuickPostProcess
    dsimp only
    exact Fix32Core.obi_mono (Fix32Core.obi_const _ _) (Nat.zero_le _) (fun _ h => h)
  | Ok rp =>
    unfold WrapDCore.clientQuickPostProcess
    dsimp only [resReplySlice]
    by_cases h0 : rp.attempts = 0#usize
    · simp only [h0, ↓reduceIte]
      exact Fix32Core.obi_mono (Fix32Core.obi_const _ _) (Nat.zero_le _) (fun _ h => h)
    · simp only [h0, ↓reduceIte]
      by_cases hgt : rp.attempts > 8#usize
      · simp only [hgt, ↓reduceIte]
        exact Fix32Core.obi_mono (Fix32Core.obi_const _ _) (Nat.zero_le _) (fun _ h => h)
      · simp only [hgt, ↓reduceIte]
        by_cases hne : (rp.attempts != entered) = true
        · simp only [hne, ↓reduceIte]
          exact Fix32Core.obi_mono (Fix32Core.obi_const _ _) (Nat.zero_le _) (fun _ h => h)
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact clientQuickPostFinish_oracleBoundedIn pub compiled rp store1

/-- Unconditional Class-O count = `0` for `WrapDCore.wrapDPostRetry`. -/
theorem wrapDPostRetry_oracleBoundedInCount_O_zero {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (dwpub : WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hto : WrapD.Bridge.toProverPublic dwpub = pub)
    (res : core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error)
    (store1 : S) (entered : Std.Usize) :
    Fix32Core.OracleBoundedInCount
      (fun H => WrapDCore.wrapDPostRetry (WrapDCore.fromProverCompiled compiled) dwpub H
        (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverRetriedProof
          WrapD.Bridge.fromProverError res) store1 entered)
      Fix32Core.pubFinishQueriesCore
      (Fix32Core.PostQueryClass pub (resReplySlice res))
      (Fix32Core.isClassO pub (resReplySlice res)) 0 :=
  Fix32Core.obi_to_obic_zero
    (wrapDPostRetry_oracleBoundedIn pub compiled dwpub hto res store1 entered)
    (Fix32Core.isClassO_disjoint_postQueryClass _ _)


/-- Atomic-free, sink-free coincidence transfer directly from `WrapDCore.clientQuickPostFinish`
(ZERO `AtomicCounterRelaxedRow`, ZERO `ProgressSinkRow`, ZERO `attempts` hypotheses):
any `Program` computing `clientQuickPostFinish pub compiled H rp store1` with read-list property
`Φ` transfers verbatim to `WrapD` with identical `progReadPairs` and `queries` on every `H`. -/
theorem transfer_clientQuickPostFinish_reads_to_wrapD {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S)
    (prov1 : ProverAspis.RealR1_client.publication.PublicationSecrets E)
    (chk1 : ProverAspis.prover.NonDegenerateCheck)
    (Φ : Hash → List (Bytes × State) → Prop)
    (progFinish : HonestCall.Program Bytes State
      (Result ((core.result.Result
        ProverAspis.RealR1_client.publication.Publication
        ProverAspis.RealR1_client.publication.PublicationError) × S)))
    (heval : ∀ H, evalProgram H progFinish = WrapDCore.clientQuickPostFinish pub compiled H rp store1)
    (hΦ : ∀ H, Φ H (progReadPairs H progFinish)) :
    let progD := progBind progFinish fun r =>
      .done (mapRes
        (fun (pubRes, store2) =>
          (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
            WrapD.Bridge.fromProverPubError pubRes, store2)) r)
    (∀ H, evalProgram H progD =
      evalProgram H (WrapDCore.wrapDPostProg pub compiled (ok (.Ok rp, store1, prov1, chk1)))) ∧
    (∀ H, progReadPairs H progD = progReadPairs H progFinish) ∧
    (∀ H, queries H progD = queries H progFinish) ∧
    (∀ H, Φ H (progReadPairs H progD)) := by
  intro progD
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · simp only [progD, evalProgram_progBind, evalProgram]
    rw [heval H, wrapDPostProg_eval_eq, bind_ok]
  · simp only [progD, progReadPairs_progBind, progReadPairs, List.append_nil]
  · simp only [progD, queries_progBind, queries, Nat.add_zero]
  · simp only [progD, progReadPairs_progBind, progReadPairs, List.append_nil]
    exact hΦ H

/-! ## 7. WANTED (3): Full Per-Call Read-List Statement for `emittedWrapDCall` (ZERO Wrapper Hypotheses) -/

/-- **WANTED (3) — Full Per-Call Read-List Decomposition with `PostQueryClass` for the Unmodified
Emitted Wallet Function `emittedWrapDCall`** (ZERO atomic, sink, or wrapper hypotheses):
For ANY `HonestCall.Program` `retryProg` computing the emitted `client-quick` retry at
`Asm.oracleDigest`, the composed program
`fullProg := progBind retryProg (wrapDPostProgClass (publicOfPayment payment compiled) compiled)`
satisfies, on EVERY oracle `H : Hash`:
1. `evalProgram H fullProg = emittedWrapDCall ent st payment compiled store entropy H keys`;
2. `progReadPairs H fullProg = progReadPairs H retryProg ++ progReadPairs H (postProg (evalProgram H retryProg))`;
3. EVERY query `q` in the post-processing read list satisfies
   `PostQueryClass (publicOfPayment payment compiled) (quadReplySlice (evalProgram H retryProg)) q`;
4. `(progReadPairs H (postProg (evalProgram H retryProg))).length ≤ 1,526`;
5. `progCountQueries H (isClassO ...) (postProg (evalProgram H retryProg)) = 0`;
6. `queries H fullProg ≤ queries H retryProg + 1,526` and
   `(progReadPairs H fullProg).length ≤ (progReadPairs H retryProg).length + 1,526`. -/
theorem wrapD_oracle_program_decomposition_postClass {E S : Type}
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
    let postProg := wrapDPostProgClass (E := E) (S := S) (WrapDCore.publicOfPayment payment compiled) compiled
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
    (∀ H, queries H fullProg ≤ queries H retryProg + 1526) ∧
    (∀ H, (progReadPairs H fullProg).length ≤ (progReadPairs H retryProg).length + 1526) := by
  intro postProg fullProg
  have hdec := WrapDCore.wrapD_oracle_program_decomposition ent st payment compiled store entropy keys
    retryProg hretry
  refine ⟨fun H => ?_, fun H => progReadPairs_progBind H retryProg postProg,
    fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · rw [evalProgram_progBind]
    rw [(wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (evalProgram H retryProg) H).1]
    have h1 := hdec.1 H
    rw [evalProgram_progBind] at h1
    exact h1
  · exact (Fix32Core.progAllQueries_iff_mem_reads H _ _).1
      (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled
        (evalProgram H retryProg) H).2.2.1
  · rw [progReadPairs_length_eq_queries]
    exact (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (evalProgram H retryProg) H).2.1
  · exact (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (evalProgram H retryProg) H).2.2.2
  · rw [queries_progBind]
    exact Nat.add_le_add_left
      (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled
        (evalProgram H retryProg) H).2.1 _
  · rw [progReadPairs_length_eq_queries, progReadPairs_length_eq_queries, queries_progBind]
    exact Nat.add_le_add_left
      (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled
        (evalProgram H retryProg) H).2.1 _

/-- **WANTED (3) — Full Per-Call Read-List & `PostQueryClass` Statement Directly from
`honestCallGuarded21`** (`ManySpend.Capacity.native_read_envelope`, ZERO wrapper, atomic, sink,
or read-count hypotheses):
Reads of `emittedWrapDCall` equal the retry reads `(MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).1`
(at most `providerReadCap = 28,423,216`) followed by post-processing reads that ALL satisfy
`PostQueryClass`, at most `1,526` of them (`0` Class-O), total `≤ 28,424,742`. -/
theorem wrapD_reads_postClass_of_honestCallGuarded21 {C D E : Type}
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
        wrapDPostProgClass (E := E) (S := Store) (WrapDCore.publicOfPayment payment compiled) compiled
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
    (∀ H, queries H prog ≤ ManySpend.Capacity.providerReadCap + 1526) ∧
    (∀ H, (progReadPairs H prog).length ≤ ManySpend.Capacity.providerReadCap + 1526) := by
  intro postProgOf prog
  have hbase := WrapDCore.wrapD_reads_le_of_honestCallGuarded21 s ent stStore payment compiled
    store entropy keys payload fatal hModel
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · rw [evalProgram_progBind, evalProgram_memoProgToHCProg]
    dsimp only [postProgOf]
    rw [(wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).1]
    have h1 := hbase.1 H
    rw [evalProgram_progBind, evalProgram_memoProgToHCProg] at h1
    exact h1
  · rw [progReadPairs_progBind, progReadPairs_memoProgToHCProg, evalProgram_memoProgToHCProg]
  · have h := (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (ok (callOutcomeCode payload fatal
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.outcome,
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.store,
        { keys := keys, entered := 0#usize, entropy := entropy }, ())) H).2.2.1
    rw [quadReplySlice_ok] at h
    exact (Fix32Core.progAllQueries_iff_mem_reads H _ _).1 h
  · rw [progReadPairs_length_eq_queries]
    exact (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).2.1
  · have h := (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled
      (ok (callOutcomeCode payload fatal
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.outcome,
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.store,
        { keys := keys, entered := 0#usize, entropy := entropy }, ())) H).2.2.2
    rwa [quadReplySlice_ok] at h
  · rw [queries_progBind, queries_memoProgToHCProg, evalProgram_memoProgToHCProg]
    exact Nat.add_le_add (ManySpend.Capacity.native_read_envelope H s store)
      (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).2.1
  · rw [progReadPairs_length_eq_queries, queries_progBind, queries_memoProgToHCProg,
      evalProgram_memoProgToHCProg]
    exact Nat.add_le_add (ManySpend.Capacity.native_read_envelope H s store)
      (wrapDPostProgClass_spec (WrapDCore.publicOfPayment payment compiled) compiled _ H).2.1

end PTOP.R2L.WrapDPostEq
end
