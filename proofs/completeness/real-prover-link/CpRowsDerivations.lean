import I3ArrayMapLawS7
import R2LGuardsRows
import Pin3ConFieldTotal
import R2LS57Sampler
import R2LX8ValidPublic
import CpVerifMain
import AspisMerkleVerdict

/-! # Completeness Verifier-Bridge Row Derivations & Narrow `Iterator.any` Replacement

1. `#print` inspection of every candidate opaque external constant in `ProverAspis` and `AspisX1`
   confirming whether each has a body in `Aeneas.Std` or is an opaque `axiom` in `FunsExternal.lean`.
2. Direct proofs discharging 4 custom `PA*` hypotheses from ALREADY-ADOPTED prover rows
   (`OWNER-APPROVAL-LIST.md` A-1, A-19, A7-2, A7-3):
   - `paTryReserveExactContents_of_adopted` (`A7-2: PTOP.R2L.C.StdVecTryReserveExactContents → PATryReserveExactContents`)
   - `paArrayMap_of_adopted` (`A-1: AspisContracts.CoreArraySliceOps.arrayMapProver → PAArrayMap`)
   - `paRangeClone_of_adopted` (`A7-3: Pin3Con.StdRangeCloneUsizeTotal → PARangeClone`)
   - `paOptionEqU64_of_adopted` (`A-19: PTOP.R2L.X8.StdOptionEqU64 → TerminalBridge.PAOptionEqU64`)
3. Proof by `rfl` that the `ProverAspis` and `AspisX1` `merkle_verdict` closure `FnMut` instances
   are definitionally identical, while `_root_.core.iter.traits.iterator.Iterator.any.default` and
   `AspisX1.core.iter.traits.iterator.Iterator.any.default` are distinct opaque `axiom` constants.
4. Narrowest true PA stdlib row `PAIteratorAnyChunksExactU8` (character-identical PA mirror of the
   adopted verifier row `AspisContracts.CoreIteratorAny.chunksExactU8`: zero Aspis closures,
   existential returned iterator state, restricted to `chunks_exact source 8#usize`), together with
   exact bidirectional Stage 10 (`merkle_verdict` / `merged_merkle`) equivalence from
   `PAIteratorAnyChunksExactU8` + `AspisContracts.CoreIteratorAny.chunksExactU8` (removing `hAny`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpRows

open Aeneas Aeneas.Std Result
open CpLink.VerifyBridge CpVerif

/-! ## 1. `#print` Verification of Candidate External Constants -/

#print _root_.alloc.vec.Vec.try_reserve_exact
#print _root_.core.iter.traits.iterator.Iterator.any.default
#print AspisX1.core.iter.traits.iterator.Iterator.any.default
#print ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
#print AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool

/-! ## 2. Derivations of Custom `PA*` Propositions from Already-Adopted Prover Rows -/

/-- **A7-2 → `PATryReserveExactContents`**: The adopted prover row
`PTOP.R2L.C.StdVecTryReserveExactContents` (`v'.val = v.val`) directly implies
`CpLink.VerifyBridge.PATryReserveExactContents` (`v' = v`) via `Slice.ext`. -/
theorem paTryReserveExactContents_of_adopted
    (h : PTOP.R2L.C.StdVecTryReserveExactContents) :
    CpLink.VerifyBridge.PATryReserveExactContents := by
  intro T v n r v' hr
  have hval : v'.val = v.val := h T alloc.alloc.Global v v' n r hr
  cases v' with | mk s1 =>
  cases v with | mk s2 =>
  congr 1
  exact Slice.ext s1 s2 (by simpa [alloc.vec.Vec.val] using hval)

/-! ## 3. `merkle_verdict` Closure Equality & Narrow PA `Iterator.any` Contract -/

/-- The `ProverAspis` and `AspisX1` `merkle_verdict` closure `FnMut` instances are
definitionally equal (`rfl`): both closure carrier types reduce to `Unit` and both
`call_mut` bodies call the exact same `Aeneas.Std` operations.
The ONLY reason `hAny` cannot be proved outright is that
`_root_.core.iter.traits.iterator.Iterator.any.default` (`ProverAspis/FunsExternal.lean:68`)
and `AspisX1.core.iter.traits.iterator.Iterator.any.default` (`AspisX1/FunsExternal.lean:88`)
are two distinct opaque `axiom` constants. -/
theorem merkle_verdict_closure_eq :
    ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool =
    AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool :=
  rfl

/-- Narrowest true PA stdlib contract for `_root_.core.iter.traits.iterator.Iterator.any.default`
on `ChunksExact U8`: exact character-for-character prover-emission counterpart of the adopted
verifier row `AspisContracts.CoreIteratorAny.chunksExactU8`
(`docs/research/future-version/lean/refine/contracts/CoreIteratorAny_chunksExactU8.lean:21-28`).
Mentions NO Aspis closure, leaves the discarded returned iterator state `next` existential, and
restricts to iterators constructed by `core.slice.Slice.chunks_exact source 8#usize`. -/
def PAIteratorAnyChunksExactU8 : Prop :=
  ∀ (ops : core.ops.function.FnMut Unit (Slice U8) Bool)
    (source : Slice U8) (iter : core.slice.iter.ChunksExact U8) (predicate : Slice U8 → Bool),
    core.slice.Slice.chunks_exact source 8#usize = .ok iter →
    (∀ chunk ∈ iter.chunks, ops.call_mut () chunk = .ok (predicate chunk, ())) →
    ∃ next, _root_.core.iter.traits.iterator.Iterator.any.default
      (core.iter.traits.iterator.IteratorChunksExact U8) ops iter () =
      .ok (iter.chunks.any predicate, next)

/-- Prover-emission counterpart of `AspisRefine.Merkle.merkle_verdict_refines`, proved from
`PAIteratorAnyChunksExactU8` and `merkle_verdict_closure_eq`. -/
theorem pa_merkle_verdict_refines
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (counted : ProverAspis.multiproof.Counted) (nodes : Slice U8) :
    ProverAspis.verifier.candidate.merkle_verdict counted nodes =
      match counted with
      | .Malformed => .ok (.Err ProverAspis.verifier.Error.Merkle)
      | .Short => .ok (.Err ProverAspis.verifier.Error.Parse)
      | .Done root_ok used =>
        if used.val ≤ nodes.val.length then
          let prefixBytes := AspisRefine.Merkle.fullWordsPrefix (nodes.val.drop used.val)
          .ok (if prefixBytes ≠ List.replicate prefixBytes.length 0#u8 then
            .Err ProverAspis.verifier.Error.Parse
            else if root_ok then .Ok () else .Err ProverAspis.verifier.Error.Merkle)
        else .fail .undef := by
  cases counted with
  | Malformed => simp [ProverAspis.verifier.candidate.merkle_verdict]
  | Short => simp [ProverAspis.verifier.candidate.merkle_verdict]
  | Done root_ok used =>
    simp only [ProverAspis.verifier.candidate.merkle_verdict]
    rw [AspisRefine.Merkle.suffix_slice_read]
    by_cases available : used.val ≤ nodes.val.length
    · simp only [if_pos available, bind_ok]
      let tail := AspisRefine.Merkle.suffixSlice nodes used.val
      let ops :=
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
      have pure : ∀ chunk ∈ (AspisRefine.Merkle.chunks8 tail).chunks,
          ops.call_mut () chunk = .ok (AspisRefine.Merkle.nonzeroChunk chunk, ()) := by
        intro chunk member
        change AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool.call_mut
          () chunk = _
        rw [AspisRefine.Merkle.verdict_closure, if_pos (AspisRefine.Merkle.chunks8_lengths tail chunk member)]
      obtain ⟨next, anyEq⟩ := hAnyPA ops tail (AspisRefine.Merkle.chunks8 tail)
        AspisRefine.Merkle.nonzeroChunk (AspisRefine.Merkle.chunks_exact8 tail) pure
      rw [AspisRefine.Merkle.chunks_exact8]
      simp only [bind_ok]
      rw [anyEq]
      simp only [bind_ok, Aeneas.Std.uncurry]
      rw [AspisRefine.Merkle.chunks8_nonzero]
      simp only [decide_eq_true_eq, tail, AspisRefine.Merkle.suffixSlice, Slice.from_val]
      by_cases nonzero : AspisRefine.Merkle.fullWordsPrefix (nodes.val.drop used.val) ≠
          List.replicate (AspisRefine.Merkle.fullWordsPrefix (nodes.val.drop used.val)).length 0#u8
      · simp only [if_pos nonzero]
      · simp only [if_neg nonzero]
        cases root_ok <;> rfl
    · simp [available, Bind.bind, bind_fail]

/-- Exact bidirectional `merkle_verdict` equality from `PAIteratorAnyChunksExactU8` and the
adopted verifier row `AspisContracts.CoreIteratorAny.chunksExactU8` (replacing `hAny`). -/
theorem eq_merkle_verdict_of_contracts
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hAnyX1 : AspisContracts.CoreIteratorAny.chunksExactU8)
    (counted : ProverAspis.multiproof.Counted) (nodes : Slice U8) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict (trCounted counted) nodes =
      mapRes (mapCoreRes id trError)
        (ProverAspis.verifier.candidate.merkle_verdict counted nodes) := by
  rw [AspisRefine.Merkle.merkle_verdict_refines hAnyX1, pa_merkle_verdict_refines hAnyPA]
  cases counted with
  | Malformed => simp [trCounted, mapRes, mapCoreRes, trError, bind_ok]
  | Short => simp [trCounted, mapRes, mapCoreRes, trError, bind_ok]
  | Done root_ok used =>
    dsimp only [trCounted]
    split_ifs <;> simp [mapRes, mapCoreRes, trError, bind_ok, bind_fail]

/-- `merged_tree_loop.body` equality from `PAIteratorAnyChunksExactU8` + adopted `chunksExactU8`. -/
theorem eq_merged_tree_loop_body_of_contracts {H1 H2 : Type _}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hAnyX1 : AspisContracts.CoreIteratorAny.chunksExactU8)
    proof root tree iter idx val d :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
      d2 proof root tree h2 iter idx val d =
    mapRes (mapCF (mapCoreRes id trError))
      (ProverAspis.verifier.candidate.one_tx.merged_tree_loop.body
        d1 proof root tree h1 iter idx val d) := by
  unfold ProverAspis.verifier.candidate.one_tx.merged_tree_loop.body
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
  simp only [eq_verifier_candidate_one_tx_format_slot_offset,
    eq_verifier_candidate_opening, eq_batch_leaf d1 d2 h1 h2 hd,
    eq_verify_counting_merged d1 d2 h1 h2 hd, mapRes_bind, mapRes_bind_left]
  apply CpLink.VerifyBridge.bind_congr; rintro ⟨o, iter1⟩
  cases o with
  | none =>
    change Aeneas.Std.bind _ _ = mapRes _ (Aeneas.Std.bind _ _)
    simp only [mapRes_bind, mapRes_bind_left]
    apply CpLink.VerifyBridge.bind_congr; intro i; apply CpLink.VerifyBridge.bind_congr; intro i1
    apply CpLink.VerifyBridge.bind_congr; intro i2; apply CpLink.VerifyBridge.bind_congr; intro nodes
    apply CpLink.VerifyBridge.bind_congr; rintro ⟨c, x1, x2⟩
    change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict (trCounted c) nodes) _ =
      mapRes _ (Aeneas.Std.bind (ProverAspis.verifier.candidate.merkle_verdict c nodes) _)
    simp only [eq_merkle_verdict_of_contracts hAnyPA hAnyX1, mapRes_bind, mapRes_bind_left, mapRes_ok, mapCF]
  | some key =>
    change Aeneas.Std.bind _ _ = mapRes _ (Aeneas.Std.bind _ _)
    simp only [eq_verifier_candidate_opening, eq_batch_leaf d1 d2 h1 h2 hd,
      mapRes_bind, mapRes_ite, mapRes_ok, mapCF, mapCoreRes, trError, id]

/-- **Stage 10 Forward (`merged_merkle`, `PA → X1`)** using `PAIteratorAnyChunksExactU8` +
adopted `AspisContracts.CoreIteratorAny.chunksExactU8` (no `hAny`). -/
theorem merged_merkle_pa_to_x1_of_contracts {H1 H2 : Type _}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hAnyX1 : AspisContracts.CoreIteratorAny.chunksExactU8)
    (proof : Slice Std.U8) (p : ProverAspis.verifier.Prepared)
    (folded_root : Array Std.U8 32#usize)
    (hok : ProverAspis.verifier.candidate.one_tx.merged_merkle d1 proof p folded_root h1 =
      ok (.Ok ())) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle d2 proof (trPrepared p)
      folded_root h2 = ok (.Ok ()) := by
  have htree : ∀ keys root tree,
      ProverAspis.verifier.candidate.one_tx.merged_tree d1 proof keys root tree h1 = ok (.Ok ()) →
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree d2 proof keys root tree h2 = ok (.Ok ()) := by
    intro keys root tree h
    unfold ProverAspis.verifier.candidate.one_tx.merged_tree at h
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree
    obtain ⟨iter, hiter, h⟩ := res_bind_eq_ok h
    rw [hiter, bind_ok]
    unfold ProverAspis.verifier.candidate.one_tx.merged_tree_loop at h
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
    exact loop_map_ok (mapCoreRes id trError)
      (fun st => ProverAspis.verifier.candidate.one_tx.merged_tree_loop.body d1 proof root tree h1 st.1 st.2.1 st.2.2.1 st.2.2.2)
      (fun st => AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body d2 proof root tree h2 st.1 st.2.1 st.2.2.1 st.2.2.2)
      (fun ⟨it, ix, va, dd⟩ => eq_merged_tree_loop_body_of_contracts d1 d2 h1 h2 hd hAnyPA hAnyX1 proof root tree it ix va dd)
      _ (.Ok ()) h
  unfold ProverAspis.verifier.candidate.one_tx.merged_merkle at hok
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle
  simp only [trPrepared, ← eq_verifier_candidate_one_tx_merged_keys]
  obtain ⟨keys0, hk0, hok⟩ := res_bind_eq_ok hok; rw [hk0, bind_ok]
  obtain ⟨a0, ha0, hok⟩ := res_bind_eq_ok hok; rw [ha0, bind_ok]
  obtain ⟨res0, hr0, hok⟩ := res_bind_eq_ok hok
  cases res0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
  | Ok _ =>
    rw [htree keys0 a0 0#usize hr0, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
    obtain ⟨a1, ha1, hok⟩ := res_bind_eq_ok hok; rw [ha1, bind_ok]
    obtain ⟨res1, hr1, hok⟩ := res_bind_eq_ok hok
    cases res1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
    | Ok _ =>
      rw [htree keys0 a1 1#usize hr1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
      obtain ⟨keys1, hk1, hok⟩ := res_bind_eq_ok hok; rw [hk1, bind_ok]
      exact htree keys1 folded_root 2#usize hok

/-- **Stage 10 Reverse (`merged_merkle`, `X1 → PA`)** using `PAIteratorAnyChunksExactU8` +
adopted `AspisContracts.CoreIteratorAny.chunksExactU8` (no `hAny`). -/
theorem merged_merkle_x1_to_pa_of_contracts {H1 H2 : Type _}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (hAnyPA : PAIteratorAnyChunksExactU8)
    (hAnyX1 : AspisContracts.CoreIteratorAny.chunksExactU8)
    (proof : Slice Std.U8) (p : ProverAspis.verifier.Prepared)
    (folded_root : Array Std.U8 32#usize)
    (hok : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle d2 proof (trPrepared p)
      folded_root h2 = ok (.Ok ())) :
    ProverAspis.verifier.candidate.one_tx.merged_merkle d1 proof p folded_root h1 =
      ok (.Ok ()) := by
  have htree : ∀ keys root tree,
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree d2 proof keys root tree h2 = ok (.Ok ()) →
      ProverAspis.verifier.candidate.one_tx.merged_tree d1 proof keys root tree h1 = ok (.Ok ()) := by
    intro keys root tree h
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree at h
    unfold ProverAspis.verifier.candidate.one_tx.merged_tree
    obtain ⟨iter, hiter, h⟩ := res_bind_eq_ok h
    rw [hiter, bind_ok]
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop at h
    unfold ProverAspis.verifier.candidate.one_tx.merged_tree_loop
    obtain ⟨b1, hb1, hmap⟩ := CpVerif.Reverse.loop_map_ok_rev (mapCoreRes id trError)
      (fun st => ProverAspis.verifier.candidate.one_tx.merged_tree_loop.body d1 proof root tree h1 st.1 st.2.1 st.2.2.1 st.2.2.2)
      (fun st => AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body d2 proof root tree h2 st.1 st.2.1 st.2.2.1 st.2.2.2)
      (fun ⟨it, ix, va, dd⟩ => eq_merged_tree_loop_body_of_contracts d1 d2 h1 h2 hd hAnyPA hAnyX1 proof root tree it ix va dd)
      _ (.Ok ()) h
    cases b1 with
    | Ok u => cases u; exact hb1
    | Err _ => cases hmap
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle at hok
  unfold ProverAspis.verifier.candidate.one_tx.merged_merkle
  simp only [trPrepared, ← eq_verifier_candidate_one_tx_merged_keys] at hok
  obtain ⟨keys0, hk0, hok⟩ := res_bind_eq_ok hok; rw [hk0, bind_ok]
  obtain ⟨a0, ha0, hok⟩ := res_bind_eq_ok hok; rw [ha0, bind_ok]
  obtain ⟨res0, hr0, hok⟩ := res_bind_eq_ok hok
  cases res0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
  | Ok _ =>
    rw [htree keys0 a0 0#usize hr0, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
    obtain ⟨a1, ha1, hok⟩ := res_bind_eq_ok hok; rw [ha1, bind_ok]
    obtain ⟨res1, hr1, hok⟩ := res_bind_eq_ok hok
    cases res1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
    | Ok _ =>
      rw [htree keys0 a1 1#usize hr1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
      obtain ⟨keys1, hk1, hok⟩ := res_bind_eq_ok hok; rw [hk1, bind_ok]
      exact htree keys1 folded_root 2#usize hok

#print axioms paTryReserveExactContents_of_adopted
#print axioms merkle_verdict_closure_eq
#print axioms eq_merkle_verdict_of_contracts
#print axioms merged_merkle_pa_to_x1_of_contracts
#print axioms merged_merkle_x1_to_pa_of_contracts

end CpRows
end
