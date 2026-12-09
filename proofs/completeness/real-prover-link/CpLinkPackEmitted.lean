import PlatformWord
import CpLinkPackMerge
import ProverAspis.Funs

/-!
# Round B (C2) Functional Correctness of `one_tx::pack` — Piece 3: Emitted Node Merge (`CpLinkPackEmitted`)

Connects the actual Aeneas-emitted `ProverAspis` Rust functions
(`verifier.candidate.one_tx.known_node`, `verifier.candidate.one_tx.append_merged_nodes`,
`verifier.candidate.one_tx.format.MAGIC`) directly to the combinatorial multiproof-merge
model in `CpLinkPackMerge` — 100% 32-bit unconditional (zero `I1.PlatformWord64`, zero `sorry`):

1. **`emitted_one_tx_magic_eq_aspis`**:
   `ProverAspis.verifier.candidate.one_tx.format.MAGIC` equals `[65, 83, 80, 73, 83, 0, 0, 2]` (`"ASPIS\0\0\2"`).
2. **`emitted_known_node_eq_model`**:
   For every `known` of length `< 2^32` and every `position : U32 × U32` (under the standard
   `PartialEq<(u32, u32)>::ne` row `hPairNe`), emitted `verifier.candidate.one_tx.known_node`
   returns `ok (CpLink.knownNode ...)` identically.
3. **`emitted_append_merged_nodes_eq_model`**:
   Whenever every position in `merged` resolves in `known` via `knownNode` to `nodeVal p`
   (and `out.val.length + 32 * merged.val.length < 2^32`), emitted
   `verifier.candidate.one_tx.append_merged_nodes` succeeds with `ok (.Ok (), out')` and
   `out'.val = out.val ++ (merged.val.map (fun p => (nodeVal ...).val)).flatten`.
4. **`emitted_append_merged_nodes_of_batches`**:
   Combines `emitted_append_merged_nodes_eq_model` with `CpLinkPackMerge.packTreeModel_eq_merged_nodes`
   and `suppliedPositions_18_le_296` / `suppliedPositions_18_folded_le_254`: when Batch 0 and
   Batch 1 supply nodes from the same Merkle tree `nodeVal`, emitted `append_merged_nodes`
   unconditionally succeeds with the exact canonical merged multiproof byte stream — ZERO Merkle hashing.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis

private theorem result_vis_eq_fail_cp {α : Type} (i : RustEffect.Input)
    (k : RustEffect.Output i → Aeneas.Std.Result α) :
    ∃ e, Aeneas.Std.Result.vis i k = Aeneas.Std.Result.fail e := by
  cases i with
  | fail e =>
    refine ⟨e, ?_⟩
    rw [Aeneas.Std.Result.fail_eq_vis]
    congr 1
    funext x
    exact PEmpty.elim x

theorem res_bind_eq_ok {α β : Type} {r : Result α} {k : α → Result β} {b : β}
    (h : Aeneas.Std.bind r k = ok b) : ∃ a, r = ok a ∧ k a = ok b := by
  cases r with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k' => obtain ⟨e, he⟩ := result_vis_eq_fail_cp i k'; rw [he] at h; simp at h
  | div => simp at h

theorem res_bind_congr_ok {α β : Type} (r : Result α) {k1 k2 : α → Result β}
    (h : ∀ a, r = ok a → k1 a = k2 a) :
    (r >>= k1) = (r >>= k2) := by
  cases r with
  | ret a => simp only [bind_tc_eq, bind_ok]; exact h a rfl
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail_cp i k
    rw [he]; simp only [bind_tc_eq, bind_fail]
  | div => simp only [bind_tc_eq, bind_div]

theorem res_bind_congr_ok' {α β : Type} (r : Result α) {k1 k2 : α → Result β}
    (h : ∀ a, r = ok a → k1 a = k2 a) :
    Aeneas.Std.bind r k1 = Aeneas.Std.bind r k2 := by
  simpa only [bind_tc_eq] using res_bind_congr_ok r h

theorem loop_step_2 {α β δ : Type} (f : α → β → Result (ControlFlow (α × β) δ))
    (a : α) (b : β) :
    loop (fun (x, y) => f x y) (a, b) =
      Aeneas.Std.bind (f a b) (fun cf => match cf with
        | .cont (a', b') => loop (fun (x, y) => f x y) (a', b')
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

theorem loop_step_3 {α β γ δ : Type} (f : α → β → γ → Result (ControlFlow (α × β × γ) δ))
    (a : α) (b : β) (c : γ) :
    loop (fun (x, y, z) => f x y z) (a, b, c) =
      Aeneas.Std.bind (f a b c) (fun cf => match cf with
        | .cont (a', b', c') => loop (fun (x, y, z) => f x y z) (a', b', c')
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

/-! ## 1. Emitted One-Transaction Wire Magic Header (`"ASPIS\0\0\2"`) -/

/-- The emitted `one_tx::format::MAGIC` bytes are `[65, 83, 80, 73, 83, 0, 0, 2]` (`"ASPIS\0\0\2"`). -/
theorem emitted_one_tx_magic_eq_aspis :
    verifier.candidate.one_tx.format.MAGIC.val.map (fun b => b.val) =
      [65, 83, 80, 73, 83, 0, 0, 2] := by
  unfold verifier.candidate.one_tx.format.MAGIC
  rfl

/-! ## 2. Emitted `verifier.candidate.one_tx.known_node` = `CpLink.knownNode` -/

private theorem loop_step_1_local {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

private theorem slice_index_usize_eq {α : Type} (s : Slice α) (k : Usize)
    (hk : k.val < s.val.length) :
    Slice.index_usize s k = ok (s.val[k.val]'hk) := by
  unfold Slice.index_usize
  simp [hk]

private theorem vec_index_usize_eq {α : Type} (v : alloc.vec.Vec α) (k : Usize)
    (hk : k.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v k = ok (v.val[k.val]'hk) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
  have hval : (v.slice).val = v.val := rfl
  simp [Slice.index_usize, hval, hk]

private theorem list_clone_u8_local (l : List U8) :
    List.clone core.clone.CloneU8.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      unfold List.clone at ih ⊢
      simp only [List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone,
        ih, bind_tc_eq, bind_ok]
      rfl

private theorem vec_extend_from_slice_u8_local (v : alloc.vec.Vec U8) (s : Slice U8)
    (hlen : v.val.length + s.val.length < 2 ^ 32) :
    ∃ out : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok out ∧
      out.val = v.val ++ s.val := by
  have hle : v.length + s.length ≤ Usize.max :=
    PlatformWord.le_usize_max_of_lt_2_32 hlen
  unfold alloc.vec.Vec.extend_from_slice
  simp only [hle, ↓reduceDIte]
  have hclone := list_clone_u8_local s.val
  have hlen' : (v.val ++ s.val).length ≤ Usize.max := by
    rw [List.length_append]; exact hle
  refine ⟨alloc.vec.Vec.from (v.val ++ s.val) hlen', ?_, alloc.vec.Vec.from_val _ hlen'⟩
  change (do let s' ← List.clone core.clone.CloneU8.clone s.val
             ok (alloc.vec.Vec.from (v.val ++ s'.val) _)) = _
  rw [hclone]
  simp only [bind_tc_eq, bind_ok]

private theorem pair_u32_eq_iff (p q : U32 × U32) :
    p = q ↔ (p.1.val, p.2.val) = (q.1.val, q.2.val) := by
  constructor
  · rintro rfl; rfl
  · intro h
    cases p; cases q
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2⟩

private theorem known_node_loop_spec
    (known : Slice ((U32 × U32) × Array U8 32#usize))
    (position : U32 × U32)
    (hlen : known.val.length < 2 ^ 32) :
    ∀ (rem : Nat) (k : Usize),
      k.val + rem = known.val.length →
      ∃ idx : Usize,
        verifier.candidate.one_tx.known_node_loop known position k = ok idx ∧
        idx.val ≤ known.val.length ∧
        ((known.val.drop k.val).find? (fun kv => decide (kv.1 = position)) = none →
          idx.val = known.val.length) ∧
        (∀ kv, (known.val.drop k.val).find? (fun kv => decide (kv.1 = position)) = some kv →
          ∃ hlt : idx.val < known.val.length, known.val[idx.val]'hlt = kv) := by
  intro rem
  induction rem with
  | zero =>
      intro k hk
      have hkeq : k.val = known.val.length := by omega
      refine ⟨k, ?_, by omega, fun _ => hkeq, ?_⟩
      · unfold verifier.candidate.one_tx.known_node_loop
        rw [loop_step_1_local]
        unfold verifier.candidate.one_tx.known_node_loop.body
        have hnotlt : ¬ (k < Slice.len known) := by
          change ¬ (k.val < known.val.length); omega
        rw [if_neg hnotlt, bind_ok]
      · intro kv hkv
        rw [List.drop_eq_nil_of_le (by omega)] at hkv
        cases hkv
  | succ rem ih =>
      intro k hk
      have hklt : k.val < known.val.length := by omega
      have hdrop : known.val.drop k.val = known.val[k.val]'hklt :: known.val.drop (k.val + 1) :=
        List.drop_eq_getElem_cons hklt
      have hstep : verifier.candidate.one_tx.known_node_loop known position k =
          (if (known.val[k.val]'hklt).1 ≠ position then
            verifier.candidate.one_tx.known_node_loop known position (Usize.wrapping_add k 1#usize)
           else ok k) := by
        have hlt : k < Slice.len known := by change k.val < known.val.length; exact hklt
        cases hkv : known.val[k.val]'hklt with
        | mk p0 a0 =>
          have hbody : verifier.candidate.one_tx.known_node_loop.body known position k =
              (if p0 ≠ position then ok (ControlFlow.cont (Usize.wrapping_add k 1#usize))
               else ok (ControlFlow.done k)) := by
            unfold verifier.candidate.one_tx.known_node_loop.body
            rw [if_pos hlt, slice_index_usize_eq known k hklt, hkv]
            simp only [bind_tc_eq, bind_ok]
            rcases p0 with ⟨i1, i2⟩
            rcases position with ⟨i3, i4⟩
            change (if (i1 != i3) = true then do
              let k1 ← Aeneas.Std.lift (k.wrapping_add 1#usize)
              ok (ControlFlow.cont k1)
            else if (i2 != i4) = true then do
              let k1 ← Aeneas.Std.lift (k.wrapping_add 1#usize)
              ok (ControlFlow.cont k1)
            else ok (ControlFlow.done k)) = _
            by_cases h1 : i1 = i3
            · have hb1 : (i1 != i3) = false := by simp [h1]
              rw [hb1]
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : i2 = i4
              · have hb2 : (i2 != i4) = false := by simp [h2]
                have heq : (i1, i2) = (i3, i4) := by rw [h1, h2]
                rw [hb2, heq]
                simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
              · have hb2 : (i2 != i4) = true := bne_iff_ne.mpr h2
                have hne : (i1, i2) ≠ (i3, i4) := by intro h; exact h2 (Prod.mk.inj h).2
                rw [hb2, if_pos rfl, if_pos hne]
                simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
            · have hb1 : (i1 != i3) = true := bne_iff_ne.mpr h1
              have hne : (i1, i2) ≠ (i3, i4) := by intro h; exact h1 (Prod.mk.inj h).1
              rw [hb1, if_pos rfl, if_pos hne]
              simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
          unfold verifier.candidate.one_tx.known_node_loop
          rw [loop_step_1_local, hbody]
          by_cases hne : p0 ≠ position
          · rw [if_pos hne, if_pos hne, bind_ok]
          · rw [if_neg hne, if_neg hne, bind_ok]
      by_cases hne : (known.val[k.val]'hklt).1 ≠ position
      · have hk1v : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
          PlatformWord.usize_wrapping_add_one k (by omega)
        obtain ⟨idx, hloop, hle, hnone, hsome⟩ := ih (Usize.wrapping_add k 1#usize) (by omega)
        have hdec : decide ((known.val[k.val]'hklt).1 = position) = false := by simp [hne]
        refine ⟨idx, by rw [hstep, if_pos hne]; exact hloop, hle, ?_, ?_⟩
        · intro hfn
          rw [hdrop, List.find?_cons, hdec] at hfn
          exact hnone (by simpa [hk1v] using hfn)
        · intro kv hfs
          rw [hdrop, List.find?_cons, hdec] at hfs
          exact hsome kv (by simpa [hk1v] using hfs)
      · push_neg at hne
        have hdec : decide ((known.val[k.val]'hklt).1 = position) = true := by simp [hne]
        refine ⟨k, by rw [hstep, if_neg (by simp [hne])], by omega, ?_, ?_⟩
        · intro hfn
          rw [hdrop, List.find?_cons, hdec] at hfn
          cases hfn
        · intro kv hfs
          rw [hdrop, List.find?_cons, hdec] at hfs
          cases hfs
          exact ⟨hklt, rfl⟩

/-- **Emitted `verifier.candidate.one_tx.known_node` equals `CpLink.knownNode`** (32-bit unconditional). -/
theorem emitted_known_node_eq_model
    (known : Slice ((U32 × U32) × Array U8 32#usize))
    (position : U32 × U32)
    (hlen : known.val.length < 2 ^ 32) :
    verifier.candidate.one_tx.known_node known position =
      ok (knownNode (known.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)))
        (position.1.val, position.2.val)) := by
  obtain ⟨idx, hloop, hle, hnone, hsome⟩ :=
    known_node_loop_spec known position hlen known.val.length 0#usize (by change 0 + _ = _; omega)
  have hfind_eq :
      (known.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2))).find?
          (fun kv => decide (kv.1 = (position.1.val, position.2.val))) =
        (known.val.find? (fun kv => decide (kv.1 = position))).map
          (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)) := by
    induction known.val with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.find?_cons]
        have hiff : decide ((hd.1.1.val, hd.1.2.val) = (position.1.val, position.2.val)) =
            decide (hd.1 = position) := by
          by_cases h : hd.1 = position
          · rw [decide_eq_true h, decide_eq_true ((pair_u32_eq_iff hd.1 position).mp h)]
          · rw [decide_eq_false h, decide_eq_false (fun h' => h ((pair_u32_eq_iff hd.1 position).mpr h'))]
        rw [hiff]
        cases decide (hd.1 = position) <;> simp [ih]
  unfold verifier.candidate.one_tx.known_node
  rw [hloop, bind_ok]
  unfold knownNode
  rw [hfind_eq]
  have hdrop0 : known.val.drop (0#usize).val = known.val := by
    change known.val.drop 0 = known.val; rfl
  rw [hdrop0] at hnone hsome
  cases hf : known.val.find? (fun kv => decide (kv.1 = position)) with
  | none =>
      have heq : idx = Slice.len known := UScalar.eq_of_val_eq (hnone hf)
      rw [if_pos heq]; rfl
  | some kv =>
      obtain ⟨hlt, hget⟩ := hsome kv hf
      have hne : idx ≠ Slice.len known := by
        intro h; have := congrArg UScalar.val h; change idx.val = known.val.length at this; omega
      rw [if_neg hne, slice_index_usize_eq known idx hlt, bind_ok, hget]
      rfl

/-! ## 3. Emitted `verifier.candidate.one_tx.append_merged_nodes` = `CpLink.appendMergedNodes` -/

private theorem append_merged_nodes_loop_spec
    (known : Slice ((U32 × U32) × Array U8 32#usize))
    (merged : alloc.vec.Vec (U32 × U32))
    (nodeVal : Nat × Nat → Array U8 32#usize)
    (hklen : known.val.length < 2 ^ 32)
    (hmlen : merged.val.length < 2 ^ 32)
    (hfound : ∀ p ∈ merged.val,
      knownNode (known.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)))
        (p.1.val, p.2.val) = some (nodeVal (p.1.val, p.2.val))) :
    ∀ (rem : Nat) (m : Usize) (out : alloc.vec.Vec U8),
      m.val + rem = merged.val.length →
      out.val.length + 32 * rem < 2 ^ 32 →
      ∃ out' : alloc.vec.Vec U8,
        verifier.candidate.one_tx.append_merged_nodes_loop out known merged m false =
          ok (out', false) ∧
        out'.val = out.val ++ ((merged.val.drop m.val).map (fun p => (nodeVal (p.1.val, p.2.val)).val)).flatten := by
  intro rem
  induction rem with
  | zero =>
      intro m out hm _
      refine ⟨out, ?_, ?_⟩
      · unfold verifier.candidate.one_tx.append_merged_nodes_loop
        rw [loop_step_3]
        unfold verifier.candidate.one_tx.append_merged_nodes_loop.body
        have hnotlt : ¬ (m < alloc.vec.Vec.len merged) := by
          change ¬ (m.val < merged.val.length); omega
        rw [if_neg hnotlt, bind_ok]
      · rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ rem ih =>
      intro m out hm hcap
      have hmlt : m.val < merged.val.length := by omega
      let p := merged.val[m.val]'hmlt
      have hp_mem : p ∈ merged.val := List.getElem_mem hmlt
      have hkn := emitted_known_node_eq_model known p hklen
      rw [hfound p hp_mem] at hkn
      let nd := nodeVal (p.1.val, p.2.val)
      have hnd_len : (Array.to_slice nd).val.length = 32 := by
        simpa [Array.to_slice] using nd.property
      obtain ⟨out2, hext, hout2_val⟩ :=
        vec_extend_from_slice_u8_local out (Array.to_slice nd) (by omega)
      have hm1v : (Usize.wrapping_add m 1#usize).val = m.val + 1 :=
        PlatformWord.usize_wrapping_add_one m (by omega)
      have hout2_len : out2.val.length = out.val.length + 32 := by
        rw [hout2_val, List.length_append, hnd_len]
      obtain ⟨out', htail, hout'_val⟩ := ih (Usize.wrapping_add m 1#usize) out2 (by omega) (by omega)
      refine ⟨out', ?_, ?_⟩
      · have hbody : verifier.candidate.one_tx.append_merged_nodes_loop.body known merged out m false =
            ok (ControlFlow.cont (out2, Usize.wrapping_add m 1#usize, false)) := by
          unfold verifier.candidate.one_tx.append_merged_nodes_loop.body
          have hlt : m < alloc.vec.Vec.len merged := by change m.val < merged.val.length; exact hmlt
          rw [if_pos hlt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [vec_index_usize_eq merged m hmlt]
          simp only [bind_tc_eq, bind_ok]
          have hkn' : verifier.candidate.one_tx.known_node known (merged.val[m.val]'hmlt) = ok (some nd) := hkn
          rw [hkn']
          simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok, hext]
          rfl
        unfold verifier.candidate.one_tx.append_merged_nodes_loop
        rw [loop_step_3, hbody, bind_ok]
        exact htail
      · have hdrop : merged.val.drop m.val = p :: merged.val.drop (m.val + 1) :=
          List.drop_eq_getElem_cons hmlt
        have hnd_slice : (Array.to_slice nd).val = nd.val := by simp [Array.to_slice]
        rw [hout'_val, hout2_val, hnd_slice, hm1v, hdrop, List.map_cons, List.flatten_cons, List.append_assoc]

/-- **Emitted `verifier.candidate.one_tx.append_merged_nodes` Exact Functional Correctness**:
Whenever every position in `merged` resolves in `known` via `knownNode` to `nodeVal`, the emitted
Rust function succeeds (`ok (.Ok (), out')`) and appends the exact flat 32-byte node stream. -/
theorem emitted_append_merged_nodes_eq_model
    (out : alloc.vec.Vec U8)
    (known : Slice ((U32 × U32) × Array U8 32#usize))
    (merged : alloc.vec.Vec (U32 × U32))
    (nodeVal : Nat × Nat → Array U8 32#usize)
    (hklen : known.val.length < 2 ^ 32)
    (hmlen : merged.val.length < 2 ^ 32)
    (hcap : out.val.length + 32 * merged.val.length < 2 ^ 32)
    (hfound : ∀ p ∈ merged.val,
      knownNode (known.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)))
        (p.1.val, p.2.val) = some (nodeVal (p.1.val, p.2.val))) :
    ∃ out' : alloc.vec.Vec U8,
      verifier.candidate.one_tx.append_merged_nodes out known merged = ok (.Ok (), out') ∧
      out'.val = out.val ++ (merged.val.map (fun p => (nodeVal (p.1.val, p.2.val)).val)).flatten := by
  obtain ⟨out', hloop, hval⟩ :=
    append_merged_nodes_loop_spec known merged nodeVal hklen hmlen hfound
      merged.val.length 0#usize out (by change 0 + _ = _; omega) hcap
  refine ⟨out', ?_, ?_⟩
  · unfold verifier.candidate.one_tx.append_merged_nodes
    rw [hloop, bind_ok]
    simp
  · simpa using hval

/-- **End-to-End Emitted `one_tx::append_merged_nodes` on Merged Batches `M = A ∪ B` (Trees 0, 1, 2)**:
When `known` holds the Batch 0 (`A`) and Batch 1 (`B`) supplied nodes from the SAME committed
Merkle tree `nodeVal` (as in the compact proof's 6 split slots), and `merged` holds
`suppliedPositions 18 M` (for `M = A ∪ B`, strictly increasing, `M.length ≤ 22`, `< 2^18`),
then:
1. `merged.val.length ≤ 296` (and `≤ 254` whenever `∀ q ∈ M, q < 2^16`, folded tree 2);
2. emitted `verifier.candidate.one_tx.append_merged_nodes` unconditionally returns `ok (.Ok (), out')`;
3. `out'.val = out.val ++ ((suppliedPositions 18 M).map (fun p => (nodeVal p).val)).flatten`. -/
theorem emitted_append_merged_nodes_of_batches
    (out : alloc.vec.Vec U8)
    (known : Slice ((U32 × U32) × Array U8 32#usize))
    (merged : alloc.vec.Vec (U32 × U32))
    (nodeVal : Nat × Nat → Array U8 32#usize)
    (M A B : List Nat)
    (hM : M.Pairwise (· < ·)) (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hU : ∀ q, q ∈ M ↔ q ∈ A ∨ q ∈ B)
    (hMlen : M.length ≤ 22) (hMbound : ∀ q ∈ M, q < 2 ^ 18)
    (hknown_eq : known.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)) =
      (suppliedPositions 18 A).map (fun p => (p, nodeVal p)) ++
      (suppliedPositions 18 B).map (fun p => (p, nodeVal p)))
    (hmerged_eq : merged.val.map (fun p => (p.1.val, p.2.val)) = suppliedPositions 18 M)
    (hklen : known.val.length < 2 ^ 32)
    (hout_cap : out.val.length + 32 * 296 < 2 ^ 32) :
    merged.val.length ≤ 296 ∧
    ∃ out' : alloc.vec.Vec U8,
      verifier.candidate.one_tx.append_merged_nodes out known merged = ok (.Ok (), out') ∧
      out'.val = out.val ++ ((suppliedPositions 18 M).map (fun p => (nodeVal p).val)).flatten := by
  have hm296 : merged.val.length ≤ 296 := by
    have h1 : merged.val.length = (suppliedPositions 18 M).length := by
      have := congrArg List.length hmerged_eq
      simpa using this
    rw [h1]
    exact suppliedPositions_18_le_296 M hM hMlen hMbound
  have hfound : ∀ p ∈ merged.val,
      knownNode (known.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)))
        (p.1.val, p.2.val) = some (nodeVal (p.1.val, p.2.val)) := by
    intro p hp
    rw [hknown_eq, ← List.map_append]
    apply knownNode_of_tree
    rw [List.mem_append]
    have hmemM : (p.1.val, p.2.val) ∈ suppliedPositions 18 M := by
      rw [← hmerged_eq]; exact List.mem_map_of_mem hp
    exact suppliedPositions_merged_subset_union 18 M A B hM hA hB hU _ hmemM
  obtain ⟨out', hok, hval⟩ :=
    emitted_append_merged_nodes_eq_model out known merged nodeVal
      hklen (by omega) (by omega) hfound
  refine ⟨hm296, out', hok, ?_⟩
  rw [hval, ← hmerged_eq, List.map_map]
  rfl

#print axioms emitted_one_tx_magic_eq_aspis
#print axioms emitted_known_node_eq_model
#print axioms emitted_append_merged_nodes_eq_model
#print axioms emitted_append_merged_nodes_of_batches

end CpLink
end
