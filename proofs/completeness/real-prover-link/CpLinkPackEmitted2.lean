import PlatformWord
import CpLinkPackEmitted
import CpLinkSafety

/-!
# Round B (C2) Functional Correctness of `one_tx::pack` — Piece 4: Full Emitted `pack_nodes` (`CpLinkPackEmitted2`)

Extends `CpLinkPackEmitted` all the way through the entire emitted Rust node-packing pipeline
in `ProverAspis.verifier.candidate.one_tx` (`crates/aspis-r1-cost-probe/src/one_tx.rs:994-1115`)
— 100% 32-bit unconditional (zero `I1.PlatformWord64`, zero `sorry`):

1. **`compact_slot_offset_eq`** & **`one_tx_slot_offset_eq`**:
   Exact 32-bit unconditional offsets of all 6 compact slots (`28359..57607`) and all 3 packed
   slots (`28359, 37831, 47303, 55431`).
2. **`emitted_packed_node_at_eq`**:
   `verifier.candidate.one_tx.packed_node_at proof slot_index node_index` extracts the exact
   32-byte slice at `32 * node_index .. 32 * node_index + 32` of compact slot `slot_index`.
3. **`emitted_append_known_nodes_eq`**:
   `verifier.candidate.one_tx.append_known_nodes` appends `(pos[k], node_k)` for all `k < positions.len`.
4. **`emitted_distinct_sorted_eq`**:
   Under standard-library contracts for `Slice.sort_unstable` and `Vec.dedup` on `U32`,
   `verifier.candidate.one_tx.distinct_sorted queries folded` returns a strictly increasing `Vec U32`
   containing the exact image `{ if folded then q / 4 else q | q ∈ queries }`.
5. **`emitted_supplied_positions_eq_model`**:
   `verifier.candidate.one_tx.supplied_positions indices` (18-level nested loop) returns the EXACT
   list `CpLink.suppliedPositions 18 (indices.val.map UScalar.val)` — ZERO stdlib axioms.
6. **`emitted_collect_batch_nodes_eq`** & **`emitted_pack_tree_eq`**:
   When Batch 0 and Batch 1 slots hold committed nodes of the same Merkle tree `nodeVal`,
   `verifier.candidate.one_tx.pack_tree` unconditionally returns `ok (.Ok (), out')` appending
   the exact merged multiproof stream zero-padded to `oneTxSlotOff (tree + 1)` — ZERO Merkle hashing.
7. **`emitted_pack_nodes_eq_wire`**:
   Full end-to-end functional correctness of `verifier.candidate.one_tx.pack_nodes proof queries certificate`:
   produces the exact 55,815-byte packed wire:
   `"ASPIS\0\0\2" ++ proof[8..28359] ++ paddedSlot 0 ++ paddedSlot 1 ++ paddedSlot 2 ++ certificate`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis

/-- 32-byte Merkle node digest (`[u8; 32]`). -/
abbrev Node32 := Array U8 32#usize

@[simp] private theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem mem_of_mem_slice {α : Type} {l : List α} {a b : Nat} {x : α}
    (h : x ∈ l.slice a b) : x ∈ l := by
  unfold List.slice at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

/-! ## 1. Unconditional 32-Bit Aeneas Helpers -/

private theorem wp_to_ok {α : Type _} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
  | vis e k => exact ((Aeneas.Std.WP.spec_vis e k).mp h).elim

private theorem loop_step_1_p2 {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

private theorem mkUsize_lt (n : Nat) (h : n < 2 ^ 32) :
    ∃ u : Usize, u.val = n :=
  ⟨Usize.ofNatCore n (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 h),
   PlatformWord.usize_ofNatCore_val n (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 h)⟩

private theorem slice_index_usize_p2 {α : Type} (s : Slice α) (k : Usize)
    (hk : k.val < s.val.length) :
    Slice.index_usize s k = ok (s.val[k.val]'hk) := by
  unfold Slice.index_usize; simp [hk]

private theorem vec_index_usize_p2 {α : Type} (v : alloc.vec.Vec α) (k : Usize)
    (hk : k.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v k = ok (v.val[k.val]'hk) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
  have hval : (v.slice).val = v.val := rfl
  simp [Slice.index_usize, hval, hk]

private theorem vec_push_ok {α : Type} (v : alloc.vec.Vec α) (x : α)
    (h : v.val.length + 1 < 2 ^ 32) :
    ∃ v' : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.val.length < Usize.max := by
    have hm := PlatformWord.usize_max_ge; omega
  exact wp_to_ok (alloc.vec.Vec.push_spec v x hlt)

private theorem list_clone_u8_p2 (l : List U8) :
    List.clone core.clone.CloneU8.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      unfold List.clone at ih ⊢
      simp only [List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone,
        ih, bind_tc_eq, bind_ok]
      rfl

private theorem vec_extend_from_slice_u8_p2 (v : alloc.vec.Vec U8) (s : Slice U8)
    (hlen : v.val.length + s.val.length < 2 ^ 32) :
    ∃ out : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok out ∧
      out.val = v.val ++ s.val := by
  have hle : v.length + s.length ≤ Usize.max :=
    PlatformWord.le_usize_max_of_lt_2_32 hlen
  unfold alloc.vec.Vec.extend_from_slice
  simp only [hle, ↓reduceDIte]
  have hclone := list_clone_u8_p2 s.val
  have hlen' : (v.val ++ s.val).length ≤ Usize.max := by
    rw [List.length_append]; exact hle
  refine ⟨alloc.vec.Vec.from (v.val ++ s.val) hlen', ?_, alloc.vec.Vec.from_val _ hlen'⟩
  change (do let s' ← List.clone core.clone.CloneU8.clone s.val
             ok (alloc.vec.Vec.from (v.val ++ s'.val) _)) = _
  rw [hclone]; simp only [bind_tc_eq, bind_ok]

private theorem listN_eq_of_toList_eq {α : Type} :
    ∀ {n : Nat} {a b : Aeneas.Data.ListN.ListN α n}, a.toList = b.toList → a = b
  | _, .nil, .nil, _ => rfl
  | _, .cons _ _, .cons _ _, h => by
    simp only [Aeneas.Data.ListN.ListN.toList, List.cons.injEq] at h
    rw [h.1, listN_eq_of_toList_eq h.2]

private theorem array_eq_of_val_eq {α : Type} {n : Usize} {a b : Array α n}
    (h : a.val = b.val) : a = b := by
  cases a; cases b
  congr 1
  exact listN_eq_of_toList_eq h

private theorem u32_xor_one_val (x : U32) (_hx : x.val < 2 ^ 31) :
    (x ^^^ 1#u32).val = merkleSib x.val := by
  unfold merkleSib
  change (BitVec.xor x.bv (BitVec.ofNat 32 1)).toNat = x.bv.toNat ^^^ 1
  simp [BitVec.toNat_xor]

private theorem u32_wrapping_shr_one_val (x : U32) :
    (U32.wrapping_shr x 1#u32).val = x.val / 2 := by
  change (BitVec.ushiftRight x.bv (1 % 32)).toNat = x.bv.toNat / 2
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem u32_div_four_ok (u : U32) :
    ∃ q : U32, (u / 4#u32) = ok q ∧ q.val = u.val / 4 := by
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := u) (y := 4#u32) (by decide)
  exact ⟨q, hq, by simpa using hqv⟩

/-! ## 2. Exact Unconditional Offsets for Compact Slots (0..6) and Packed Slots (0..3) -/

/-- Number of 32-byte nodes in compact slot `s` (`compact::SLOT_NODES`). -/
def compactSlotNodes : Nat → Nat
  | 0 => 146
  | 1 => 146
  | 2 => 128
  | 3 => 172
  | 4 => 172
  | 5 => 150
  | _ => 0

/-- Exact byte offset of compact slot `s` (`compact::slot_offset`). -/
def compactSlotOff : Nat → Nat
  | 0 => 28359
  | 1 => 33031
  | 2 => 37703
  | 3 => 41799
  | 4 => 47303
  | 5 => 52807
  | _ => 57607

/-- Number of 32-byte nodes in packed slot `t` (`one_tx::format::SLOT_NODES`). -/
def oneTxSlotNodes : Nat → Nat
  | 0 => 296
  | 1 => 296
  | 2 => 254
  | _ => 0

/-- Exact byte offset of packed slot `t` (`one_tx::format::slot_offset`). -/
def oneTxSlotOff : Nat → Nat
  | 0 => 28359
  | 1 => 37831
  | 2 => 47303
  | _ => 55431

private theorem compact_slot_nodes_idx (i : Usize) (hi : i.val < 6) :
    ∃ n : Usize, Array.index_usize compact.SLOT_NODES i = ok n ∧ n.val = compactSlotNodes i.val := by
  have hcases : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize ∨ i = 3#usize ∨ i = 4#usize ∨ i = 5#usize := by
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases this with h | h | h | h | h | h
    · left; exact UScalar.eq_of_val_eq h
    · right; left; exact UScalar.eq_of_val_eq h
    · right; right; left; exact UScalar.eq_of_val_eq h
    · right; right; right; left; exact UScalar.eq_of_val_eq h
    · right; right; right; right; left; exact UScalar.eq_of_val_eq h
    · right; right; right; right; right; exact UScalar.eq_of_val_eq h
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨146#usize, by unfold compact.SLOT_NODES; rfl, rfl⟩
  · exact ⟨146#usize, by unfold compact.SLOT_NODES; rfl, rfl⟩
  · exact ⟨128#usize, by unfold compact.SLOT_NODES; rfl, rfl⟩
  · exact ⟨172#usize, by unfold compact.SLOT_NODES; rfl, rfl⟩
  · exact ⟨172#usize, by unfold compact.SLOT_NODES; rfl, rfl⟩
  · exact ⟨150#usize, by unfold compact.SLOT_NODES; rfl, rfl⟩

/-- Unconditional 32-bit evaluation of `compact.slot_offset s` for `s ≤ 6`. -/
theorem compact_slot_offset_eq (s : Usize) (hs : s.val ≤ 6) :
    ∃ r : Usize, compact.slot_offset s = ok r ∧ r.val = compactSlotOff s.val := by
  obtain ⟨at0, hat0, hat0v⟩ := compact_off_nodes_eq_28359
  have hloop : ∀ rem (i atv : Usize),
      i.val + rem = s.val → atv.val = compactSlotOff i.val →
      ∃ r : Usize, compact.slot_offset_loop s atv i = ok r ∧ r.val = compactSlotOff s.val := by
    intro rem
    induction rem with
    | zero =>
      intro i atv hsum hatv
      have hge : ¬ (i < s) := by change ¬ (i.val < s.val); omega
      have his : i.val = s.val := by omega
      refine ⟨atv, ?_, by rw [hatv, his]⟩
      unfold compact.slot_offset_loop
      rw [loop_step_2]
      unfold compact.slot_offset_loop.body
      simp only [hge, ↓reduceIte, bind_ok]
    | succ k ih =>
      intro i atv hsum hatv
      have hlt : i < s := by change i.val < s.val; omega
      have hi6 : i.val < 6 := by omega
      obtain ⟨n, hn, hnv⟩ := compact_slot_nodes_idx i hi6
      have h32 : (32#usize).val = 32 := rfl
      have hm : (Usize.wrapping_mul 32#usize n).val = 32 * compactSlotNodes i.val := by
        have := PlatformWord.usize_wrapping_mul_val 32#usize n (by
          rw [h32, hnv]; unfold compactSlotNodes; split <;> omega)
        rw [h32, hnv] at this; exact this
      have hstep : compactSlotOff i.val + 32 * compactSlotNodes i.val = compactSlotOff (i.val + 1) := by
        have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
        rcases this with h | h | h | h | h | h <;> rw [h] <;> decide
      have ha : (Usize.wrapping_add atv (Usize.wrapping_mul 32#usize n)).val = compactSlotOff (i.val + 1) := by
        have := PlatformWord.usize_wrapping_add_val atv (Usize.wrapping_mul 32#usize n) (by
          rw [hatv, hm, hstep]
          have : i.val + 1 = 1 ∨ i.val + 1 = 2 ∨ i.val + 1 = 3 ∨ i.val + 1 = 4 ∨ i.val + 1 = 5 ∨ i.val + 1 = 6 := by omega
          rcases this with h | h | h | h | h | h <;> rw [h] <;> decide)
        omega
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        PlatformWord.usize_wrapping_add_one i (by omega)
      obtain ⟨r, hr, hrv⟩ := ih (Usize.wrapping_add i 1#usize)
        (Usize.wrapping_add atv (Usize.wrapping_mul 32#usize n))
        (by omega) (by rw [ha, hi1])
      refine ⟨r, ?_, hrv⟩
      have hbody : compact.slot_offset_loop.body s atv i =
          ok (.cont (Usize.wrapping_add atv (Usize.wrapping_mul 32#usize n),
                     Usize.wrapping_add i 1#usize)) := by
        unfold compact.slot_offset_loop.body
        simp only [hlt, ↓reduceIte, hn, Aeneas.Std.lift, bind_tc_eq, bind_ok]
      unfold compact.slot_offset_loop
      rw [loop_step_2, hbody, bind_ok]
      exact hr
  unfold compact.slot_offset
  rw [hat0, bind_ok]
  exact hloop s.val 0#usize at0 (by change 0 + s.val = s.val; omega)
    (by simpa [compactSlotOff] using hat0v)

private theorem one_tx_slot_nodes_idx (i : Usize) (hi : i.val < 3) :
    ∃ n : Usize, Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES i = ok n ∧
      n.val = oneTxSlotNodes i.val := by
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases this with h | h | h
  · have he : i = 0#usize := UScalar.eq_of_val_eq h; subst he
    exact ⟨296#usize, by unfold verifier.candidate.one_tx.format.SLOT_NODES; rfl, rfl⟩
  · have he : i = 1#usize := UScalar.eq_of_val_eq h; subst he
    exact ⟨296#usize, by unfold verifier.candidate.one_tx.format.SLOT_NODES; rfl, rfl⟩
  · have he : i = 2#usize := UScalar.eq_of_val_eq h; subst he
    exact ⟨254#usize, by unfold verifier.candidate.one_tx.format.SLOT_NODES; rfl, rfl⟩

/-- Unconditional 32-bit evaluation of `verifier.candidate.one_tx.format.slot_offset s` for `s ≤ 3`. -/
theorem one_tx_slot_offset_eq (s : Usize) (hs : s.val ≤ 3) :
    ∃ r : Usize, verifier.candidate.one_tx.format.slot_offset s = ok r ∧
      r.val = oneTxSlotOff s.val := by
  obtain ⟨at0, hat0, hat0v⟩ := compact_off_nodes_eq_28359
  have hloop : ∀ rem (i atv : Usize),
      i.val + rem = s.val → atv.val = oneTxSlotOff i.val →
      ∃ r : Usize, verifier.candidate.one_tx.format.slot_offset_loop s atv i = ok r ∧
        r.val = oneTxSlotOff s.val := by
    intro rem
    induction rem with
    | zero =>
      intro i atv hsum hatv
      have hge : ¬ (i < s) := by change ¬ (i.val < s.val); omega
      have his : i.val = s.val := by omega
      refine ⟨atv, ?_, by rw [hatv, his]⟩
      unfold verifier.candidate.one_tx.format.slot_offset_loop
      rw [loop_step_2]
      unfold verifier.candidate.one_tx.format.slot_offset_loop.body
      simp only [hge, ↓reduceIte, bind_ok]
    | succ k ih =>
      intro i atv hsum hatv
      have hlt : i < s := by change i.val < s.val; omega
      have hi3 : i.val < 3 := by omega
      obtain ⟨n, hn, hnv⟩ := one_tx_slot_nodes_idx i hi3
      have h32 : (32#usize).val = 32 := rfl
      have hm : (Usize.wrapping_mul 32#usize n).val = 32 * oneTxSlotNodes i.val := by
        have := PlatformWord.usize_wrapping_mul_val 32#usize n (by
          rw [h32, hnv]; unfold oneTxSlotNodes; split <;> omega)
        rw [h32, hnv] at this; exact this
      have hstep : oneTxSlotOff i.val + 32 * oneTxSlotNodes i.val = oneTxSlotOff (i.val + 1) := by
        have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases this with h | h | h <;> rw [h] <;> decide
      have ha : (Usize.wrapping_add atv (Usize.wrapping_mul 32#usize n)).val = oneTxSlotOff (i.val + 1) := by
        have := PlatformWord.usize_wrapping_add_val atv (Usize.wrapping_mul 32#usize n) (by
          rw [hatv, hm, hstep]
          have : i.val + 1 = 1 ∨ i.val + 1 = 2 ∨ i.val + 1 = 3 := by omega
          rcases this with h | h | h <;> rw [h] <;> decide)
        omega
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        PlatformWord.usize_wrapping_add_one i (by omega)
      obtain ⟨r, hr, hrv⟩ := ih (Usize.wrapping_add i 1#usize)
        (Usize.wrapping_add atv (Usize.wrapping_mul 32#usize n))
        (by omega) (by rw [ha, hi1])
      refine ⟨r, ?_, hrv⟩
      have hbody : verifier.candidate.one_tx.format.slot_offset_loop.body s atv i =
          ok (.cont (Usize.wrapping_add atv (Usize.wrapping_mul 32#usize n),
                     Usize.wrapping_add i 1#usize)) := by
        unfold verifier.candidate.one_tx.format.slot_offset_loop.body
        simp only [hlt, ↓reduceIte, hn, Aeneas.Std.lift, bind_tc_eq, bind_ok]
      unfold verifier.candidate.one_tx.format.slot_offset_loop
      rw [loop_step_2, hbody, bind_ok]
      exact hr
  unfold verifier.candidate.one_tx.format.slot_offset verifier.candidate.one_tx.format.OFF_NODES
  rw [hat0, bind_ok]
  exact hloop s.val 0#usize at0 (by change 0 + s.val = s.val; omega)
    (by simpa [oneTxSlotOff] using hat0v)

/-- Exact slice returned by `verifier.candidate.slot proof s` for `s < 6` and `proof.len ≥ 57607`. -/
theorem emitted_slot_eq (proof : Slice U8) (s : Usize)
    (hs : s.val < 6) (hplen : 57607 ≤ proof.val.length) :
    ∃ sl : Slice U8,
      verifier.candidate.slot proof s = ok sl ∧
      sl.val = proof.val.slice (compactSlotOff s.val) (compactSlotOff (s.val + 1)) ∧
      sl.val.length = 32 * compactSlotNodes s.val := by
  obtain ⟨lo, hlo, hlov⟩ := compact_slot_offset_eq s (by omega)
  have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
    PlatformWord.usize_wrapping_add_one s (by omega)
  obtain ⟨hi, hhi, hhiv⟩ := compact_slot_offset_eq (Usize.wrapping_add s 1#usize) (by omega)
  rw [hs1v] at hhiv
  have hord : lo.val ≤ hi.val ∧ hi.val ≤ proof.val.length ∧
      hi.val - lo.val = 32 * compactSlotNodes s.val := by
    have : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 ∨ s.val = 4 ∨ s.val = 5 := by omega
    rcases this with h | h | h | h | h | h
    · rw [hlov, hhiv, h]; simp [compactSlotOff, compactSlotNodes]; omega
    · rw [hlov, hhiv, h]; simp [compactSlotOff, compactSlotNodes]; omega
    · rw [hlov, hhiv, h]; simp [compactSlotOff, compactSlotNodes]; omega
    · rw [hlov, hhiv, h]; simp [compactSlotOff, compactSlotNodes]; omega
    · rw [hlov, hhiv, h]; simp [compactSlotOff, compactSlotNodes]; omega
    · rw [hlov, hhiv, h]; simp [compactSlotOff, compactSlotNodes]; omega
  have hspec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := lo, «end» := hi } proof
    (by change lo.val ≤ hi.val; exact hord.1)
    (by change hi.val ≤ proof.val.length; exact hord.2.1)
  obtain ⟨sl, hsl, hslv, hsll⟩ := wp_to_ok hspec
  refine ⟨sl, ?_, ?_, ?_⟩
  · unfold verifier.candidate.slot
    rw [hlo, bind_ok]
    simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok, hhi]
    exact hsl
  · rw [hslv, hlov, hhiv]
  · have : sl.val.length = hi.val - lo.val := by simpa [Slice.length] using hsll
    omega

/-! ## 3. Emitted `packed_node_at` and `append_known_nodes` -/

/-- Exact 32-byte slice extracted by `verifier.candidate.one_tx.packed_node_at`. -/
theorem emitted_packed_node_at_eq (proof : Slice U8) (s k : Usize)
    (hs : s.val < 6) (hk : k.val < compactSlotNodes s.val)
    (hplen : 57607 ≤ proof.val.length) :
    ∃ a : Array U8 32#usize,
      verifier.candidate.one_tx.packed_node_at proof s k = ok a ∧
      a.val = (proof.val.slice (compactSlotOff s.val) (compactSlotOff (s.val + 1))).slice
        (32 * k.val) (32 * k.val + 32) := by
  obtain ⟨sl, hsl, hslv, hsll⟩ := emitted_slot_eq proof s hs hplen
  have h32 : (32#usize).val = 32 := rfl
  have hkbound : compactSlotNodes s.val ≤ 172 := by
    unfold compactSlotNodes; split <;> omega
  have hm : (Usize.wrapping_mul 32#usize k).val = 32 * k.val := by
    have := PlatformWord.usize_wrapping_mul_val 32#usize k (by rw [h32]; omega)
    rw [h32] at this; exact this
  have hadd : (Usize.wrapping_add (Usize.wrapping_mul 32#usize k) 32#usize).val = 32 * k.val + 32 := by
    have := PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 32#usize k) 32#usize (by rw [hm, h32]; omega)
    rw [hm, h32] at this; exact this
  have hspec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := Usize.wrapping_mul 32#usize k,
      «end» := Usize.wrapping_add (Usize.wrapping_mul 32#usize k) 32#usize } sl
    (by change (Usize.wrapping_mul 32#usize k).val ≤ (Usize.wrapping_add _ _).val; omega)
    (by change (Usize.wrapping_add _ _).val ≤ sl.val.length; omega)
  obtain ⟨s1, hs1, hs1v, hs1l⟩ := wp_to_ok hspec
  have hs1len : s1.val.length = 32 := by
    have : s1.val.length = (Usize.wrapping_add (Usize.wrapping_mul 32#usize k) 32#usize).val -
      (Usize.wrapping_mul 32#usize k).val := by simpa [Slice.length] using hs1l
    omega
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Array.to_slice (Array.repeat 32#usize 0#u8)) s1 = ok s1 := by
    unfold core.slice.Slice.copy_from_slice
    have hlen_eq : (Array.to_slice (Array.repeat 32#usize 0#u8)).len = s1.len := by
      apply UScalar.eq_of_val_eq
      change (Array.to_slice (Array.repeat 32#usize 0#u8)).val.length = s1.val.length
      simp [Array.to_slice, hs1len]
    simp [hlen_eq]
  refine ⟨Array.from_slice (Array.repeat 32#usize 0#u8) s1, ?_, ?_⟩
  · unfold verifier.candidate.one_tx.packed_node_at
    rw [hsl, bind_ok]
    change Aeneas.Std.bind (ok (Array.to_slice (Array.repeat 32#usize 0#u8),
      Array.from_slice (Array.repeat 32#usize 0#u8))) _ = _
    rw [bind_ok]
    simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
    change Aeneas.Std.bind (core.slice.index.SliceIndexRangeUsizeSlice.index _ sl) _ = _
    rw [hs1, bind_ok, hcopy, bind_ok]
  · rw [Array.from_slice_val _ _ (by change s1.val.length = 32; exact hs1len)]
    rw [hs1v, hslv, hm, hadd]

/-- A compact slot `s` faithfully encodes a committed Merkle tree `nodeVal` on `positions`
when node `k` of slot `s` equals `(nodeVal positions[k]).val` for every `k < positions.length`. -/
def SlotMatchesTree (proof : Slice U8) (s : Nat)
    (positions : List (Nat × Nat)) (nodeVal : Nat × Nat → Array U8 32#usize) : Prop :=
  ∀ (k : Nat) (hk : k < positions.length),
    (proof.val.slice (compactSlotOff s) (compactSlotOff (s + 1))).slice (32 * k) (32 * k + 32) =
      (nodeVal (positions[k]'hk)).val

private theorem append_known_nodes_loop_spec
    (positions : alloc.vec.Vec (U32 × U32)) (proof : Slice U8) (s : Usize)
    (nodeVal : Nat × Nat → Node32)
    (hs : s.val < 6) (hplen : 57607 ≤ proof.val.length)
    (hpos_le : positions.val.length ≤ compactSlotNodes s.val)
    (hmatch : SlotMatchesTree proof s.val
      (positions.val.map (fun p => (p.1.val, p.2.val))) nodeVal) :
    ∀ (rem : Nat) (k : Usize) (known : alloc.vec.Vec ((U32 × U32) × Node32)),
      k.val + rem = positions.val.length →
      known.val.length + rem < 2 ^ 32 →
      ∃ known' : alloc.vec.Vec ((U32 × U32) × Node32),
        verifier.candidate.one_tx.append_known_nodes_loop known positions proof s k = ok known' ∧
        known'.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)) =
          known.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)) ++
            (positions.val.drop k.val).map (fun p => ((p.1.val, p.2.val), nodeVal (p.1.val, p.2.val))) := by
  intro rem
  induction rem with
  | zero =>
    intro k known hsum _
    have hge : ¬ (k < alloc.vec.Vec.len positions) := by
      change ¬ (k.val < positions.val.length); omega
    refine ⟨known, ?_, ?_⟩
    · have hbody : verifier.candidate.one_tx.append_known_nodes_loop.body positions proof s known k =
          ok (.done known) := by
        unfold verifier.candidate.one_tx.append_known_nodes_loop.body
        simp only [hge, ↓reduceIte]
      unfold verifier.candidate.one_tx.append_known_nodes_loop
      rw [loop_step_2, hbody, bind_ok]
    · have hdrop : positions.val.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hdrop]
  | succ r ih =>
    intro k known hsum hcap
    have hklt : k.val < positions.val.length := by omega
    have hklt_u : k < alloc.vec.Vec.len positions := hklt
    obtain ⟨a, ha, hav⟩ := emitted_packed_node_at_eq proof s k hs (by omega) hplen
    have ha_eq : a = nodeVal ((positions.val[k.val]'hklt).1.val, (positions.val[k.val]'hklt).2.val) := by
      have hm := hmatch k.val (by simp [hklt])
      simp only [List.getElem_map] at hm
      exact array_eq_of_val_eq (hav.trans hm)
    obtain ⟨known1, hpush, hpushv⟩ := vec_push_ok known (positions.val[k.val]'hklt, a) (by omega)
    have hk1v : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      PlatformWord.usize_wrapping_add_one k (by
        have : compactSlotNodes s.val ≤ 172 := by unfold compactSlotNodes; split <;> omega
        omega)
    obtain ⟨known', htail, htailv⟩ := ih (Usize.wrapping_add k 1#usize) known1
      (by omega) (by rw [hpushv, List.length_append]; simp; omega)
    refine ⟨known', ?_, ?_⟩
    · have hbody : verifier.candidate.one_tx.append_known_nodes_loop.body positions proof s known k =
          ok (.cont (known1, Usize.wrapping_add k 1#usize)) := by
        unfold verifier.candidate.one_tx.append_known_nodes_loop.body
        simp only [hklt_u, ↓reduceIte, vec_index_usize_p2 positions k hklt, bind_ok, ha, hpush,
          Aeneas.Std.lift, bind_tc_eq]
      unfold verifier.candidate.one_tx.append_known_nodes_loop
      rw [loop_step_2, hbody, bind_ok]
      exact htail
    · rw [htailv, hpushv, List.map_append, List.map_singleton, ha_eq, hk1v]
      have hdrop : positions.val.drop k.val =
          (positions.val[k.val]'hklt) :: positions.val.drop (k.val + 1) :=
        List.drop_eq_getElem_cons hklt
      rw [hdrop, List.map_cons, List.append_assoc]
      rfl

/-- **Emitted `append_known_nodes` Exact Functional Correctness**. -/
theorem emitted_append_known_nodes_eq
    (known : alloc.vec.Vec ((U32 × U32) × Node32))
    (positions : alloc.vec.Vec (U32 × U32)) (proof : Slice U8) (s : Usize)
    (nodeVal : Nat × Nat → Node32)
    (hs : s.val < 6) (hplen : 57607 ≤ proof.val.length)
    (hpos_le : positions.val.length ≤ compactSlotNodes s.val)
    (hcap : known.val.length + positions.val.length < 2 ^ 32)
    (hmatch : SlotMatchesTree proof s.val
      (positions.val.map (fun p => (p.1.val, p.2.val))) nodeVal) :
    ∃ known' : alloc.vec.Vec ((U32 × U32) × Node32),
      verifier.candidate.one_tx.append_known_nodes known positions proof s = ok known' ∧
      known'.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)) =
        known.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)) ++
          (positions.val.map (fun p => ((p.1.val, p.2.val), nodeVal (p.1.val, p.2.val)))) := by
  obtain ⟨known', hok, hv⟩ :=
    append_known_nodes_loop_spec positions proof s nodeVal hs hplen hpos_le hmatch
      positions.val.length 0#usize known (by change 0 + _ = _; omega) hcap
  exact ⟨known', hok, by simpa using hv⟩

/-! ## 4. Emitted `distinct_sorted` -/

/-- Standard-library `slice::sort_unstable` contract on `U32`. -/
def StdSortUnstableU32 : Prop :=
  ∀ s : Slice U32, ∃ s' : Slice U32,
    core.slice.Slice.sort_unstable core.cmp.OrdU32 s = ok s' ∧
    s'.val.Perm s.val ∧
    s'.val.Pairwise (fun a b => a.val ≤ b.val)

/-- Standard-library `Vec::dedup` contract on sorted `Vec U32`. -/
def StdVecDedupU32 : Prop :=
  ∀ v : alloc.vec.Vec U32, v.val.Pairwise (fun a b => a.val ≤ b.val) →
    ∃ v' : alloc.vec.Vec U32,
      alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU32 v = ok v' ∧
      v'.val.Pairwise (fun a b => a.val < b.val) ∧
      v'.val.length ≤ v.val.length ∧
      (∀ x : U32, x ∈ v'.val ↔ x ∈ v.val)

private theorem distinct_sorted_loop_spec (queries : Slice U32) (folded : Bool)
    (hqlen : queries.val.length < 2 ^ 32) :
    ∀ (rem : Nat) (i : Usize) (out : alloc.vec.Vec U32),
      i.val + rem = queries.val.length →
      out.val.length + rem < 2 ^ 32 →
      ∃ out' : alloc.vec.Vec U32,
        verifier.candidate.one_tx.distinct_sorted_loop queries folded out i = ok out' ∧
        out'.val.map UScalar.val =
          out.val.map UScalar.val ++
            (queries.val.drop i.val).map (fun u => if folded then u.val / 4 else u.val) := by
  intro rem
  induction rem with
  | zero =>
    intro i out hsum _
    have hge : ¬ (i < Slice.len queries) := by change ¬ (i.val < queries.val.length); omega
    refine ⟨out, ?_, ?_⟩
    · unfold verifier.candidate.one_tx.distinct_sorted_loop
      rw [loop_step_2]
      unfold verifier.candidate.one_tx.distinct_sorted_loop.body
      simp only [hge, ↓reduceIte, bind_ok]
    · have hdrop : queries.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hdrop]
  | succ r ih =>
    intro i out hsum hcap
    have hilt : i.val < queries.val.length := by omega
    have hilt_u : i < Slice.len queries := hilt
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      PlatformWord.usize_wrapping_add_one i (by omega)
    have hdrop : queries.val.drop i.val =
        (queries.val[i.val]'hilt) :: queries.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hilt
    cases folded with
    | true =>
      obtain ⟨q, hq, hqv⟩ := u32_div_four_ok (queries.val[i.val]'hilt)
      obtain ⟨out1, hpush, hpushv⟩ := vec_push_ok out q (by omega)
      obtain ⟨out', htail, htailv⟩ := ih (Usize.wrapping_add i 1#usize) out1
        (by omega) (by rw [hpushv, List.length_append]; simp; omega)
      refine ⟨out', ?_, ?_⟩
      · have hbody : verifier.candidate.one_tx.distinct_sorted_loop.body queries true out i =
            ok (.cont (out1, Usize.wrapping_add i 1#usize)) := by
          unfold verifier.candidate.one_tx.distinct_sorted_loop.body
          simp only [hilt_u, ↓reduceIte, slice_index_usize_p2 queries i hilt, bind_ok,
            hq, hpush, Aeneas.Std.lift, bind_tc_eq]
        unfold verifier.candidate.one_tx.distinct_sorted_loop
        rw [loop_step_2, hbody, bind_ok]
        exact htail
      · rw [htailv, hpushv, List.map_append, List.map_singleton, hqv, hi1v, hdrop,
          List.map_cons, List.append_assoc]
        rfl
    | false =>
      obtain ⟨out1, hpush, hpushv⟩ := vec_push_ok out (queries.val[i.val]'hilt) (by omega)
      obtain ⟨out', htail, htailv⟩ := ih (Usize.wrapping_add i 1#usize) out1
        (by omega) (by rw [hpushv, List.length_append]; simp; omega)
      refine ⟨out', ?_, ?_⟩
      · have hbody : verifier.candidate.one_tx.distinct_sorted_loop.body queries false out i =
            ok (.cont (out1, Usize.wrapping_add i 1#usize)) := by
          unfold verifier.candidate.one_tx.distinct_sorted_loop.body
          simp only [hilt_u, ↓reduceIte, slice_index_usize_p2 queries i hilt, bind_ok,
            Bool.false_eq_true, hpush, Aeneas.Std.lift, bind_tc_eq]
        unfold verifier.candidate.one_tx.distinct_sorted_loop
        rw [loop_step_2, hbody, bind_ok]
        exact htail
      · rw [htailv, hpushv, List.map_append, List.map_singleton, hi1v, hdrop,
          List.map_cons, List.append_assoc]
        rfl

/-- **Emitted `distinct_sorted` Exact Functional Correctness**. -/
theorem emitted_distinct_sorted_eq
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (queries : Slice U32) (folded : Bool) (hqlen : queries.val.length < 2 ^ 32) :
    ∃ v : alloc.vec.Vec U32,
      verifier.candidate.one_tx.distinct_sorted queries folded = ok v ∧
      (v.val.map UScalar.val).Pairwise (· < ·) ∧
      v.val.length ≤ queries.val.length ∧
      (∀ q : Nat, q ∈ v.val.map UScalar.val ↔
        ∃ u ∈ queries.val, q = if folded then u.val / 4 else u.val) := by
  have hcap0 : (alloc.vec.Vec.with_capacity U32 (Slice.len queries)).val.length = 0 := by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨out1, hloop, hloopv⟩ :=
    distinct_sorted_loop_spec queries folded hqlen queries.val.length 0#usize
      (alloc.vec.Vec.with_capacity U32 (Slice.len queries))
      (by change 0 + _ = _; omega) (by omega)
  have hloopv' : out1.val.map UScalar.val =
      queries.val.map (fun u => if folded then u.val / 4 else u.val) := by
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hloopv
  have hout1len : out1.val.length = queries.val.length := by
    have := congrArg List.length hloopv'; simpa using this
  obtain ⟨s1, hs1, hperm, hsorted⟩ := hSort out1.slice
  have hs1len : s1.val.length = queries.val.length := by
    rw [hperm.length_eq]; exact hout1len
  obtain ⟨v, hv, hstrict, hvlen, hvmem⟩ := hDedup ⟨s1⟩ hsorted
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · unfold verifier.candidate.one_tx.distinct_sorted
    dsimp only
    rw [hloop, bind_ok]
    change Aeneas.Std.bind (ok (alloc.vec.Vec.deref_mut out1)) _ = _
    rw [bind_ok]
    change Aeneas.Std.bind (core.slice.Slice.sort_unstable core.cmp.OrdU32 out1.slice) _ = _
    rw [hs1, bind_ok]
    exact hv
  · exact List.pairwise_map.mpr hstrict
  · exact Nat.le_trans hvlen (by simpa [alloc.vec.Vec.val] using hs1len.le)
  · intro q
    constructor
    · intro hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      have hxs1 : x ∈ s1.val := (hvmem x).mp hx
      have hxout1 : x ∈ out1.val := hperm.mem_iff.mp hxs1
      have hmem : x.val ∈ out1.val.map UScalar.val := List.mem_map_of_mem hxout1
      rw [hloopv'] at hmem
      obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
      exact ⟨u, hu, heq.symm⟩
    · rintro ⟨u, hu, rfl⟩
      have hmem : (if folded then u.val / 4 else u.val) ∈ out1.val.map UScalar.val := by
        rw [hloopv']; exact List.mem_map_of_mem hu
      obtain ⟨x, hxout1, hxv⟩ := List.mem_map.mp hmem
      have hxs1 : x ∈ s1.val := hperm.mem_iff.mpr hxout1
      have hxv' : x ∈ v.val := (hvmem x).mpr hxs1
      exact List.mem_map.mpr ⟨x, hxv', hxv⟩

/-! ## 5. Emitted `supplied_positions` = `CpLink.suppliedPositions 18` (ZERO Stdlib Axioms!) -/

private theorem siblingStep_pair_bound (L : List Nat) (B : Nat) (hB : ∀ x ∈ L, x < 2 * B) :
    ∀ y ∈ (siblingStep L).2, y < B := by
  match L with
  | [] => intro y hy; cases hy
  | [x] =>
    intro y hy
    simp only [siblingStep, List.mem_singleton] at hy
    subst hy; have := hB x List.mem_cons_self; omega
  | x :: y :: rest =>
    intro z hz
    unfold siblingStep at hz
    split_ifs at hz with h
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz'
      · have := hB x List.mem_cons_self; omega
      · exact siblingStep_pair_bound rest B
          (fun a ha => hB a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))) z hz'
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz'
      · have := hB x List.mem_cons_self; omega
      · exact siblingStep_pair_bound (y :: rest) B
          (fun a ha => hB a (List.mem_cons_of_mem _ ha)) z hz'

private theorem siblingStep_len_le (L : List Nat) :
    (siblingStep L).1.length ≤ L.length ∧ (siblingStep L).2.length ≤ L.length := by
  match L with
  | [] => simp [siblingStep]
  | [x] => simp [siblingStep]
  | x :: y :: rest =>
    unfold siblingStep
    split_ifs with h
    · have ih := siblingStep_len_le rest
      simp only [List.length_cons] at ih ⊢; omega
    · have ih := siblingStep_len_le (y :: rest)
      simp only [List.length_cons] at ih ⊢; omega

private theorem supplied_positions_inner_spec
    (level : alloc.vec.Vec U32) (depth : U32)
    (hlen : level.val.length < 2 ^ 20)
    (hbound : ∀ x ∈ level.val, x.val < 2 ^ 31) :
    ∀ (rem : Nat) (i : Usize) (out : alloc.vec.Vec (U32 × U32)) (next : alloc.vec.Vec U32),
      i.val + rem = level.val.length →
      out.val.length + rem < 2 ^ 30 →
      next.val.length + rem < 2 ^ 30 →
      ∃ (out' : alloc.vec.Vec (U32 × U32)) (next' : alloc.vec.Vec U32),
        verifier.candidate.one_tx.supplied_positions_loop0_loop0 out level depth next i =
          ok (out', next') ∧
        out'.val.map (fun p => (p.1.val, p.2.val)) =
          out.val.map (fun p => (p.1.val, p.2.val)) ++
            ((siblingStep ((level.val.drop i.val).map UScalar.val)).1.map (fun s => (depth.val, s))) ∧
        next'.val.map UScalar.val =
          next.val.map UScalar.val ++ (siblingStep ((level.val.drop i.val).map UScalar.val)).2 := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i out next hsum houtcap hnextcap
    cases rem with
    | zero =>
      have hge : ¬ (i < alloc.vec.Vec.len level) := by change ¬ (i.val < level.val.length); omega
      refine ⟨out, next, ?_, ?_, ?_⟩
      · unfold verifier.candidate.one_tx.supplied_positions_loop0_loop0
        rw [loop_step_3]
        unfold verifier.candidate.one_tx.supplied_positions_loop0_loop0.body
        simp only [hge, ↓reduceIte, bind_ok]
      · have hd : level.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [hd, siblingStep]
      · have hd : level.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [hd, siblingStep]
    | succ r =>
      have hilt : i.val < level.val.length := by omega
      have hilt_u : i < alloc.vec.Vec.len level := hilt
      have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        PlatformWord.usize_wrapping_add_one i (by omega)
      let x : U32 := level.val[i.val]'hilt
      have hx_b : x.val < 2 ^ 31 := hbound x (List.getElem_mem hilt)
      have hx_sib : (x ^^^ 1#u32).val = merkleSib x.val := u32_xor_one_val x hx_b
      cases r with
      | zero =>
        -- Last element: i + 1 = level.length
        have hdrop : level.val.drop i.val = [x] := by
          rw [List.drop_eq_getElem_cons hilt, List.drop_eq_nil_of_le (by omega)]
        have hnotlt : ¬ (Usize.wrapping_add i 1#usize < alloc.vec.Vec.len level) := by
          change ¬ ((Usize.wrapping_add i 1#usize).val < level.val.length); omega
        obtain ⟨out2, hpush_out, hpush_outv⟩ := vec_push_ok out (depth, x ^^^ 1#u32) (by omega)
        have hi5v : Usize.wrapping_sub (Usize.wrapping_add i 1#usize) 1#usize = i := by
          apply UScalar.eq_of_val_eq
          have := PlatformWord.usize_wrapping_sub_val (Usize.wrapping_add i 1#usize) 1#usize (by
            change (1#usize).val ≤ (Usize.wrapping_add i 1#usize).val
            have : (1#usize).val = 1 := rfl; omega)
          have : (1#usize).val = 1 := rfl; omega
        obtain ⟨next1, hpush_nxt, hpush_nxtv⟩ :=
          vec_push_ok next (U32.wrapping_shr x 1#u32) (by omega)
        obtain ⟨out', next', htail, hout', hnext'⟩ := ih 0 (by omega)
          (Usize.wrapping_add i 1#usize) out2 next1 (by omega)
          (by rw [hpush_outv, List.length_append]; simp; omega)
          (by rw [hpush_nxtv, List.length_append]; simp; omega)
        refine ⟨out', next', ?_, ?_, ?_⟩
        · have hbody : verifier.candidate.one_tx.supplied_positions_loop0_loop0.body level depth out next i =
              ok (.cont (out2, next1, Usize.wrapping_add i 1#usize)) := by
            unfold verifier.candidate.one_tx.supplied_positions_loop0_loop0.body
            simp only [hilt_u, ↓reduceIte, hnotlt, Aeneas.Std.lift, bind_tc_eq, bind_ok,
              vec_index_usize_p2 level i hilt]
            change Aeneas.Std.bind (Aeneas.Std.bind (alloc.vec.Vec.push out (depth, x ^^^ 1#u32)) _) _ = _
            rw [hpush_out, bind_ok, bind_ok]
            change Aeneas.Std.bind (alloc.vec.Vec.index _ level (Usize.wrapping_sub (Usize.wrapping_add i 1#usize) 1#usize)) _ = _
            rw [hi5v, vec_index_usize_p2 level i hilt, bind_ok]
            change Aeneas.Std.bind (alloc.vec.Vec.push next (U32.wrapping_shr x 1#u32)) _ = _
            rw [hpush_nxt, bind_ok]
          unfold verifier.candidate.one_tx.supplied_positions_loop0_loop0
          rw [loop_step_3, hbody, bind_ok]
          exact htail
        · have hd1 : level.val.drop (Usize.wrapping_add i 1#usize).val = [] :=
            List.drop_eq_nil_of_le (by omega)
          rw [hout', hd1, hpush_outv, List.map_append, List.map_singleton, hdrop]
          simp [siblingStep, hx_sib]
        · have hd1 : level.val.drop (Usize.wrapping_add i 1#usize).val = [] :=
            List.drop_eq_nil_of_le (by omega)
          rw [hnext', hd1, hpush_nxtv, List.map_append, List.map_singleton, hdrop]
          simp [siblingStep, u32_wrapping_shr_one_val]
      | succ r' =>
        -- At least two elements: x = level[i], y = level[i + 1]
        have hi1lt : i.val + 1 < level.val.length := by omega
        have hi1lt_u : Usize.wrapping_add i 1#usize < alloc.vec.Vec.len level := by
          change (Usize.wrapping_add i 1#usize).val < level.val.length; omega
        let y : U32 := level.val[i.val + 1]'hi1lt
        have hdrop : level.val.drop i.val = x :: y :: level.val.drop (i.val + 2) := by
          rw [List.drop_eq_getElem_cons hilt, List.drop_eq_getElem_cons hi1lt]
        have hidx_i1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) level
            (Usize.wrapping_add i 1#usize) = ok y := by
          have := vec_index_usize_p2 level (Usize.wrapping_add i 1#usize) (by omega)
          simpa [hi1v, y] using this
        by_cases hpair : y = (x ^^^ 1#u32)
        · -- Matched sibling pair: skip both (i4 = i + 2), no sibling emitted
          have hy_val : y.val = merkleSib x.val := by rw [hpair, hx_sib]
          have hi2v : (Usize.wrapping_add i 2#usize).val = i.val + 2 := by
            have := PlatformWord.usize_wrapping_add_val i 2#usize (by
              have : (2#usize).val = 2 := rfl; omega)
            have : (2#usize).val = 2 := rfl; omega
          have hi5_eq : Usize.wrapping_sub (Usize.wrapping_add i 2#usize) 1#usize =
              Usize.wrapping_add i 1#usize := by
            apply UScalar.eq_of_val_eq
            have := PlatformWord.usize_wrapping_sub_val (Usize.wrapping_add i 2#usize) 1#usize (by
              have : (1#usize).val = 1 := rfl; omega)
            have : (1#usize).val = 1 := rfl; omega
          obtain ⟨next1, hpush_nxt, hpush_nxtv⟩ :=
            vec_push_ok next (U32.wrapping_shr y 1#u32) (by omega)
          obtain ⟨out', next', htail, hout', hnext'⟩ := ih r' (by omega)
            (Usize.wrapping_add i 2#usize) out next1 (by omega)
            (by omega) (by rw [hpush_nxtv, List.length_append]; simp; omega)
          refine ⟨out', next', ?_, ?_, ?_⟩
          · have hbody : verifier.candidate.one_tx.supplied_positions_loop0_loop0.body level depth out next i =
                ok (.cont (out, next1, Usize.wrapping_add i 2#usize)) := by
              unfold verifier.candidate.one_tx.supplied_positions_loop0_loop0.body
              simp only [hilt_u, ↓reduceIte, hi1lt_u, Aeneas.Std.lift, bind_tc_eq, bind_ok,
                hidx_i1, vec_index_usize_p2 level i hilt]
              have hpair' : y = (level.val[i.val]'hilt ^^^ 1#u32) := hpair
              simp only [hpair', ↓reduceIte, bind_ok]
              change Aeneas.Std.bind (alloc.vec.Vec.index _ level (Usize.wrapping_sub (Usize.wrapping_add i 2#usize) 1#usize)) _ = _
              rw [hi5_eq, hidx_i1, bind_ok]
              change Aeneas.Std.bind (alloc.vec.Vec.push next (U32.wrapping_shr y 1#u32)) _ = _
              rw [hpush_nxt, bind_ok]
            unfold verifier.candidate.one_tx.supplied_positions_loop0_loop0
            rw [loop_step_3, hbody, bind_ok]
            exact htail
          · rw [hout', hdrop, hi2v]
            simp only [List.map_cons, siblingStep, hy_val, ↓reduceIte]
          · rw [hnext', hpush_nxtv, List.map_append, List.map_singleton, hdrop, hi2v]
            simp only [List.map_cons, siblingStep, hy_val, ↓reduceIte,
              u32_wrapping_shr_one_val, merkleSib_div_two, List.append_assoc]
            rfl
        · -- Unmatched sibling: emit (depth, merkleSib x), advance by 1 (i4 = i + 1)
          have hne_val : y.val ≠ merkleSib x.val := by
            intro h; apply hpair; apply UScalar.eq_of_val_eq; rw [h, hx_sib]
          obtain ⟨out2, hpush_out, hpush_outv⟩ := vec_push_ok out (depth, x ^^^ 1#u32) (by omega)
          have hi5_eq : Usize.wrapping_sub (Usize.wrapping_add i 1#usize) 1#usize = i := by
            apply UScalar.eq_of_val_eq
            have := PlatformWord.usize_wrapping_sub_val (Usize.wrapping_add i 1#usize) 1#usize (by
              have : (1#usize).val = 1 := rfl; omega)
            have : (1#usize).val = 1 := rfl; omega
          obtain ⟨next1, hpush_nxt, hpush_nxtv⟩ :=
            vec_push_ok next (U32.wrapping_shr x 1#u32) (by omega)
          obtain ⟨out', next', htail, hout', hnext'⟩ := ih (r' + 1) (by omega)
            (Usize.wrapping_add i 1#usize) out2 next1 (by omega)
            (by rw [hpush_outv, List.length_append]; simp; omega)
            (by rw [hpush_nxtv, List.length_append]; simp; omega)
          refine ⟨out', next', ?_, ?_, ?_⟩
          · have hbody : verifier.candidate.one_tx.supplied_positions_loop0_loop0.body level depth out next i =
                ok (.cont (out2, next1, Usize.wrapping_add i 1#usize)) := by
              unfold verifier.candidate.one_tx.supplied_positions_loop0_loop0.body
              simp only [hilt_u, ↓reduceIte, hi1lt_u, Aeneas.Std.lift, bind_tc_eq, bind_ok,
                hidx_i1, vec_index_usize_p2 level i hilt]
              have hpair' : ¬ (y = (level.val[i.val]'hilt ^^^ 1#u32)) := hpair
              simp only [hpair', ↓reduceIte]
              change Aeneas.Std.bind (Aeneas.Std.bind (alloc.vec.Vec.push out (depth, x ^^^ 1#u32)) _) _ = _
              rw [hpush_out, bind_ok, bind_ok]
              change Aeneas.Std.bind (alloc.vec.Vec.index _ level (Usize.wrapping_sub (Usize.wrapping_add i 1#usize) 1#usize)) _ = _
              rw [hi5_eq, vec_index_usize_p2 level i hilt, bind_ok]
              change Aeneas.Std.bind (alloc.vec.Vec.push next (U32.wrapping_shr x 1#u32)) _ = _
              rw [hpush_nxt, bind_ok]
            unfold verifier.candidate.one_tx.supplied_positions_loop0_loop0
            rw [loop_step_3, hbody, bind_ok]
            exact htail
          · have hdrop1 : level.val.drop (i.val + 1) = y :: level.val.drop (i.val + 2) :=
              List.drop_eq_getElem_cons hi1lt
            rw [hout', hpush_outv, List.map_append, List.map_singleton, hdrop, hi1v, hdrop1]
            simp only [List.map_cons, siblingStep, hne_val, ↓reduceIte, hx_sib, List.append_assoc]
            rfl
          · have hdrop1 : level.val.drop (i.val + 1) = y :: level.val.drop (i.val + 2) :=
              List.drop_eq_getElem_cons hi1lt
            rw [hnext', hpush_nxtv, List.map_append, List.map_singleton, hdrop, hi1v, hdrop1]
            simp only [List.map_cons, siblingStep, hne_val, ↓reduceIte, u32_wrapping_shr_one_val,
              List.append_assoc]
            rfl

private theorem supplied_positions_outer_spec :
    ∀ (rem : Nat) (d : U32) (out : alloc.vec.Vec (U32 × U32)) (level : alloc.vec.Vec U32),
      d.val + rem = 18 →
      level.val.length < 2 ^ 16 →
      out.val.length + rem * level.val.length < 2 ^ 28 →
      (∀ x ∈ level.val, x.val < 2 ^ 31) →
      ∃ out' : alloc.vec.Vec (U32 × U32),
        verifier.candidate.one_tx.supplied_positions_loop0
          { start := d, «end» := multiproof.LEAF_BITS } out level = ok out' ∧
        out'.val.map (fun p => (p.1.val, p.2.val)) =
          out.val.map (fun p => (p.1.val, p.2.val)) ++
            suppliedPositionsFrom d.val rem (level.val.map UScalar.val) := by
  intro rem
  induction rem with
  | zero =>
    intro d out level hsum _ _ _
    have hlb : multiproof.LEAF_BITS = 18#u32 := by unfold multiproof.LEAF_BITS; rfl
    have hnext := wp_to_ok (core.iter.range.IteratorRange.next_U32_none_spec
      { start := d, «end» := multiproof.LEAF_BITS } (by
        rw [hlb]; change d.val ≥ (18#u32).val; have : (18#u32).val = 18 := rfl; omega))
    obtain ⟨⟨opt, r'⟩, hr, hopt, _⟩ := hnext
    subst hopt
    refine ⟨out, ?_, by simp [suppliedPositionsFrom]⟩
    have hbody : verifier.candidate.one_tx.supplied_positions_loop0.body
        { start := d, «end» := multiproof.LEAF_BITS } out level = ok (.done out) := by
      unfold verifier.candidate.one_tx.supplied_positions_loop0.body
      rw [hr, bind_ok]; rfl
    unfold verifier.candidate.one_tx.supplied_positions_loop0
    rw [loop_step_3, hbody, bind_ok]
  | succ k ih =>
    intro d out level hsum hllen houtcap hbound
    have hlb : multiproof.LEAF_BITS = 18#u32 := by unfold multiproof.LEAF_BITS; rfl
    have hnext := wp_to_ok (core.iter.range.IteratorRange.next_U32_some_spec
      { start := d, «end» := multiproof.LEAF_BITS } (by
        rw [hlb]; change d.val < (18#u32).val; have : (18#u32).val = 18 := rfl; omega))
    obtain ⟨⟨opt, r'⟩, hr, hopt, hr's, hr'e⟩ := hnext
    subst hopt
    have hr'_eq : r' = { start := r'.start, «end» := multiproof.LEAF_BITS } := by
      cases r'; simp only [core.ops.range.Range.mk.injEq, true_and]; exact hr'e
    obtain ⟨out1, next, hinner, hout1v, hnextv⟩ :=
      supplied_positions_inner_spec level d (by omega) hbound
        level.val.length 0#usize out (alloc.vec.Vec.new U32)
        (by change 0 + _ = _; omega) (by omega)
        (by simp [alloc.vec.Vec.new]; omega)
    have hinner_out : out1.val.map (fun p => (p.1.val, p.2.val)) =
        out.val.map (fun p => (p.1.val, p.2.val)) ++
          ((siblingStep (level.val.map UScalar.val)).1.map (fun s => (d.val, s))) := by
      simpa using hout1v
    have hinner_nxt : next.val.map UScalar.val = (siblingStep (level.val.map UScalar.val)).2 := by
      simpa [alloc.vec.Vec.new] using hnextv
    have hlens := siblingStep_len_le (level.val.map UScalar.val)
    have hout1_len : out1.val.length ≤ out.val.length + level.val.length := by
      have h1 := congrArg List.length hinner_out
      simp only [List.length_map, List.length_append] at h1 hlens
      omega
    have hnxt_len : next.val.length ≤ level.val.length := by
      have h1 := congrArg List.length hinner_nxt
      simp only [List.length_map] at h1 hlens
      omega
    have hnxt_bound : ∀ x ∈ next.val, x.val < 2 ^ 31 := by
      intro x hx
      have hmem : x.val ∈ (siblingStep (level.val.map UScalar.val)).2 := by
        rw [← hinner_nxt]; exact List.mem_map_of_mem hx
      have hb2 : ∀ y ∈ level.val.map UScalar.val, y < 2 * 2 ^ 31 := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        have := hbound u hu; omega
      exact siblingStep_pair_bound _ (2 ^ 31) hb2 x.val hmem
    have hr's' : r'.start.val = d.val + 1 := hr's
    obtain ⟨out', htail, hout'v⟩ := ih r'.start out1 next
      (by omega) (by omega)
      (by
        have hmul : k * next.val.length ≤ k * level.val.length := Nat.mul_le_mul_left k hnxt_len
        have hmul2 : (k + 1) * level.val.length = k * level.val.length + level.val.length := by ring
        calc out1.val.length + k * next.val.length
            ≤ (out.val.length + level.val.length) + k * level.val.length := Nat.add_le_add hout1_len hmul
          _ = out.val.length + (k + 1) * level.val.length := by rw [hmul2]; ring
          _ < 2 ^ 28 := houtcap)
      hnxt_bound
    refine ⟨out', ?_, ?_⟩
    · have hbody : verifier.candidate.one_tx.supplied_positions_loop0.body
          { start := d, «end» := multiproof.LEAF_BITS } out level =
          ok (.cont ({ start := r'.start, «end» := multiproof.LEAF_BITS }, out1, next)) := by
        unfold verifier.candidate.one_tx.supplied_positions_loop0.body
        rw [hr, bind_ok]
        change Aeneas.Std.bind (verifier.candidate.one_tx.supplied_positions_loop0_loop0 out level d
          (alloc.vec.Vec.new U32) 0#usize) _ = _
        rw [hinner, bind_ok]
        rw [hr'_eq]
        rfl
      unfold verifier.candidate.one_tx.supplied_positions_loop0
      rw [loop_step_3, hbody, bind_ok]
      exact htail
    · rw [hout'v, hinner_out, hinner_nxt, hr's, suppliedPositionsFrom, List.append_assoc]

/-- **Emitted `verifier.candidate.one_tx.supplied_positions` = `CpLink.suppliedPositions 18`** (ZERO stdlib axioms!). -/
theorem emitted_supplied_positions_eq_model (indices : Slice U32)
    (hlen : indices.val.length < 2 ^ 16)
    (hbound : ∀ x ∈ indices.val, x.val < 2 ^ 31) :
    ∃ pos : alloc.vec.Vec (U32 × U32),
      verifier.candidate.one_tx.supplied_positions indices = ok pos ∧
      pos.val.map (fun p => (p.1.val, p.2.val)) =
        suppliedPositions 18 (indices.val.map UScalar.val) := by
  have htovec := wp_to_ok (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 indices
    (fun _ _ => rfl))
  obtain ⟨level, hlv, hlv_eq⟩ := htovec
  have hlv_val : level.val = indices.val := by
    have := congrArg Slice.val hlv_eq; exact this.symm
  obtain ⟨pos, hpos, hposv⟩ := supplied_positions_outer_spec 18 0#u32
    (alloc.vec.Vec.new (U32 × U32)) level
    (by change 0 + 18 = 18; omega) (by rw [hlv_val]; exact hlen)
    (by simp [alloc.vec.Vec.new, hlv_val]; omega) (by rw [hlv_val]; exact hbound)
  refine ⟨pos, ?_, ?_⟩
  · unfold verifier.candidate.one_tx.supplied_positions
    rw [hlv, bind_ok]
    exact hpos
  · simpa [alloc.vec.Vec.new, hlv_val, suppliedPositions] using hposv

/-! ## 6. Emitted `collect_batch_nodes` and `pack_tree` -/

private theorem batch_slice_eq (queries : Array U32 22#usize) (batch : Usize)
    (hb : batch = 0#usize ∨ batch = 1#usize) :
    ∃ s : Slice U32,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U32)) queries
        { start := if batch = 0#usize then 0#usize else compact.SPLIT,
          «end» := if batch = 0#usize then compact.SPLIT else 22#usize } = ok s ∧
      s.val = queries.val.slice (if batch = 0#usize then 0 else 10)
                                (if batch = 0#usize then 10 else 22) ∧
      s.val.length = (if batch = 0#usize then 10 else 12) := by
  rcases hb with rfl | rfl
  · have hsp : compact.SPLIT = 10#usize := by unfold compact.SPLIT; rfl
    have hspec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := 0#usize, «end» := 10#usize } queries.to_slice
      (by change (0 : Nat) ≤ 10; omega)
      (by change (10 : Nat) ≤ queries.to_slice.val.length; simp [Array.to_slice])
    obtain ⟨s, hs, hsv, hsl⟩ := wp_to_ok hspec
    refine ⟨s, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, hsp]; exact hs
    · simp only [↓reduceIte]; simpa [Array.to_slice] using hsv
    · simp only [↓reduceIte]; simpa [Slice.length] using hsl
  · have hne : ¬ (1#usize = 0#usize) := by decide
    have hsp : compact.SPLIT = 10#usize := by unfold compact.SPLIT; rfl
    have hspec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := 10#usize, «end» := 22#usize } queries.to_slice
      (by change (10 : Nat) ≤ 22; omega)
      (by change (22 : Nat) ≤ queries.to_slice.val.length; simp [Array.to_slice])
    obtain ⟨s, hs, hsv, hsl⟩ := wp_to_ok hspec
    refine ⟨s, ?_, ?_, ?_⟩
    · simp only [hne, ↓reduceIte, hsp]; exact hs
    · simp only [hne, ↓reduceIte]; simpa [Array.to_slice] using hsv
    · simp only [hne, ↓reduceIte]; simpa [Slice.length] using hsl

/-- **Emitted `collect_batch_nodes` Exact Functional Correctness**. -/
theorem emitted_collect_batch_nodes_eq
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (known : alloc.vec.Vec ((U32 × U32) × Node32))
    (proof : Slice U8) (queries : Array U32 22#usize)
    (tree batch : Usize) (nodeVal : Nat × Nat → Node32)
    (htree : tree.val < 3) (hbatch : batch = 0#usize ∨ batch = 1#usize)
    (hplen : 57607 ≤ proof.val.length)
    (hqbound : ∀ u ∈ queries.val, u.val < 2 ^ 18)
    (hknown_cap : known.val.length + 200 < 2 ^ 32)
    (hbatch_slot_ok : ∀ B : List Nat,
      B.Pairwise (· < ·) →
      (∀ q, q ∈ B ↔ ∃ u ∈ queries.val.slice (if batch = 0#usize then 0 else 10)
          (if batch = 0#usize then 10 else 22),
          q = if tree = 2#usize then u.val / 4 else u.val) →
      (suppliedPositions 18 B).length ≤ compactSlotNodes (3 * batch.val + tree.val) ∧
      SlotMatchesTree proof (3 * batch.val + tree.val) (suppliedPositions 18 B) nodeVal) :
    ∃ (B : List Nat) (known' : alloc.vec.Vec ((U32 × U32) × Node32)),
      B.Pairwise (· < ·) ∧
      (∀ q, q ∈ B ↔ ∃ u ∈ queries.val.slice (if batch = 0#usize then 0 else 10)
          (if batch = 0#usize then 10 else 22),
          q = if tree = 2#usize then u.val / 4 else u.val) ∧
      verifier.candidate.one_tx.collect_batch_nodes known proof queries tree batch =
        ok (.Ok (), known') ∧
      known'.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)) =
        known.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)) ++
          (suppliedPositions 18 B).map (fun p => (p, nodeVal p)) := by
  obtain ⟨s, hs, hsv, hslen⟩ := batch_slice_eq queries batch hbatch
  obtain ⟨v, hv, hv_strict, hv_len, hv_mem⟩ :=
    emitted_distinct_sorted_eq hSort hDedup s (decide (tree = 2#usize)) (by split_ifs at hslen <;> omega)
  have hvb : ∀ x ∈ v.val, x.val < 2 ^ 31 := by
    intro x hx
    have hmem : x.val ∈ v.val.map UScalar.val := List.mem_map_of_mem hx
    obtain ⟨u, hu, heq⟩ := (hv_mem x.val).mp hmem
    have huq : u ∈ queries.val := by
      rw [hsv] at hu
      exact mem_of_mem_slice hu
    have := hqbound u huq
    split_ifs at heq <;> omega
  obtain ⟨pos, hpos, hposv⟩ :=
    emitted_supplied_positions_eq_model (alloc.vec.Vec.deref v) (by
      rw [vec_deref_val]; split_ifs at hslen <;> omega) (by simpa [vec_deref_val] using hvb)
  rw [vec_deref_val] at hposv
  let B : List Nat := v.val.map UScalar.val
  have hB_mem : ∀ q, q ∈ B ↔ ∃ u ∈ queries.val.slice (if batch = 0#usize then 0 else 10)
      (if batch = 0#usize then 10 else 22),
      q = if tree = 2#usize then u.val / 4 else u.val := by
    intro q
    rw [hv_mem q, hsv]
    simp only [decide_eq_true_eq]
  obtain ⟨hpos_le, hmatch⟩ := hbatch_slot_ok B hv_strict hB_mem
  have hpos_len_eq : pos.val.length = (suppliedPositions 18 B).length := by
    have := congrArg List.length hposv; simpa [B] using this
  have hbval : batch.val = 0 ∨ batch.val = 1 := by
    rcases hbatch with rfl | rfl <;> simp
  let slotIdx : Usize := Usize.wrapping_add (Usize.wrapping_mul 3#usize batch) tree
  have hslotIdx_val : slotIdx.val = 3 * batch.val + tree.val := by
    have h3 : (3#usize).val = 3 := rfl
    have hm := PlatformWord.usize_wrapping_mul_val 3#usize batch (by rw [h3]; omega)
    rw [h3] at hm
    have ha := PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 3#usize batch) tree (by omega)
    change (Usize.wrapping_add (Usize.wrapping_mul 3#usize batch) tree).val = 3 * batch.val + tree.val
    omega
  have hslot_lt6 : slotIdx.val < 6 := by omega
  obtain ⟨sl, hsl, _, hsll⟩ := emitted_slot_eq proof slotIdx hslot_lt6 hplen
  have h32 : (32#usize).val = 32 := rfl
  have hslot_bound : compactSlotNodes slotIdx.val ≤ 172 := by
    unfold compactSlotNodes; split <;> omega
  have hpos_le' : pos.val.length ≤ compactSlotNodes slotIdx.val := by
    rw [hpos_len_eq, hslotIdx_val]; exact hpos_le
  have hmul32 : (Usize.wrapping_mul 32#usize (alloc.vec.Vec.len pos)).val = 32 * pos.val.length := by
    have := PlatformWord.usize_wrapping_mul_val 32#usize (alloc.vec.Vec.len pos) (by
      change (32#usize).val * pos.val.length < 2 ^ 32; rw [h32]; omega)
    rw [h32] at this; exact this
  have hnot_gt : ¬ (Usize.wrapping_mul 32#usize (alloc.vec.Vec.len pos) > Slice.len sl) := by
    change ¬ ((Usize.wrapping_mul 32#usize (alloc.vec.Vec.len pos)).val > sl.val.length)
    omega
  obtain ⟨known', hkn, hknv⟩ := emitted_append_known_nodes_eq known pos proof slotIdx nodeVal
    hslot_lt6 hplen hpos_le' (by omega)
    (by rw [hposv, hslotIdx_val]; exact hmatch)
  refine ⟨B, known', hv_strict, hB_mem, ?_, ?_⟩
  · unfold verifier.candidate.one_tx.collect_batch_nodes
    rcases hbatch with rfl | rfl
    · simp only [↓reduceIte, bind_ok]
      simp only [↓reduceIte] at hs
      change Aeneas.Std.bind (core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U32)) queries { start := 0#usize, «end» := compact.SPLIT }) _ = _
      rw [hs, bind_ok, hv, bind_ok, hpos, bind_ok]
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
      change Aeneas.Std.bind (verifier.candidate.slot proof slotIdx) _ = _
      rw [hsl, bind_ok]
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok, hnot_gt, ↓reduceIte]
      change Aeneas.Std.bind (verifier.candidate.one_tx.append_known_nodes known pos proof slotIdx) _ = _
      rw [hkn, bind_ok]
    · have hne : ¬ (1#usize = 0#usize) := by decide
      simp only [hne, ↓reduceIte, bind_ok]
      simp only [hne, ↓reduceIte] at hs
      change Aeneas.Std.bind (core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U32)) queries { start := compact.SPLIT, «end» := 22#usize }) _ = _
      rw [hs, bind_ok, hv, bind_ok, hpos, bind_ok]
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
      change Aeneas.Std.bind (verifier.candidate.slot proof slotIdx) _ = _
      rw [hsl, bind_ok]
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok, hnot_gt, ↓reduceIte]
      change Aeneas.Std.bind (verifier.candidate.one_tx.append_known_nodes known pos proof slotIdx) _ = _
      rw [hkn, bind_ok]
  · rw [hknv, ← hposv, List.map_map]; rfl

/-- Canonical padded merged-node slot bytes for tree `t` (`one_tx::pack_tree` output). -/
def paddedTreeSlot (t : Nat) (M : List Nat) (nodeVal : Nat × Nat → Array U8 32#usize) : List U8 :=
  let raw := ((suppliedPositions 18 M).map (fun p => (nodeVal p).val)).flatten
  raw ++ List.replicate (32 * oneTxSlotNodes t - raw.length) 0#u8

/-- **Emitted `verifier.candidate.one_tx.pack_tree` Exact Functional Correctness**:
Unconditionally succeeds (ZERO Merkle hashing, 32-bit unconditional) and appends the exact
zero-padded merged multiproof for `M = distinct_sorted(queries, tree = 2)` of exact length
`32 * oneTxSlotNodes tree`. -/
theorem emitted_pack_tree_eq
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (out : alloc.vec.Vec U8) (proof : Slice U8) (queries : Array U32 22#usize)
    (tree : Usize) (nodeVal : Nat × Nat → Array U8 32#usize)
    (htree : tree.val < 3)
    (hout_len : out.val.length = oneTxSlotOff tree.val)
    (hplen : 57607 ≤ proof.val.length)
    (hqbound : ∀ u ∈ queries.val, u.val < 2 ^ 18)
    (hbatch0_ok : ∀ B : List Nat, B.Pairwise (· < ·) →
      (∀ q, q ∈ B ↔ ∃ u ∈ queries.val.slice 0 10, q = if tree = 2#usize then u.val / 4 else u.val) →
      (suppliedPositions 18 B).length ≤ compactSlotNodes tree.val ∧
      SlotMatchesTree proof tree.val (suppliedPositions 18 B) nodeVal)
    (hbatch1_ok : ∀ B : List Nat, B.Pairwise (· < ·) →
      (∀ q, q ∈ B ↔ ∃ u ∈ queries.val.slice 10 22, q = if tree = 2#usize then u.val / 4 else u.val) →
      (suppliedPositions 18 B).length ≤ compactSlotNodes (3 + tree.val) ∧
      SlotMatchesTree proof (3 + tree.val) (suppliedPositions 18 B) nodeVal) :
    ∃ (M : List Nat) (out' : alloc.vec.Vec U8),
      M.Pairwise (· < ·) ∧
      (∀ q, q ∈ M ↔ ∃ u ∈ queries.val, q = if tree = 2#usize then u.val / 4 else u.val) ∧
      verifier.candidate.one_tx.pack_tree out proof queries tree = ok (.Ok (), out') ∧
      out'.val = out.val ++ paddedTreeSlot tree.val M nodeVal ∧
      out'.val.length = oneTxSlotOff (tree.val + 1) := by
  -- Batch 0
  obtain ⟨A, known0, hA, hAmem, hcb0, hkn0v⟩ :=
    emitted_collect_batch_nodes_eq hSort hDedup (alloc.vec.Vec.new _) proof queries tree 0#usize nodeVal
      htree (Or.inl rfl) hplen hqbound (by simp [alloc.vec.Vec.new]) (by simpa using hbatch0_ok)
  have hkn0_len : known0.val.length = (suppliedPositions 18 A).length := by
    have := congrArg List.length hkn0v; simpa [alloc.vec.Vec.new] using this
  have hA_le : (suppliedPositions 18 A).length ≤ compactSlotNodes tree.val :=
    (hbatch0_ok A hA (by simpa using hAmem)).1
  have hcs0_le : compactSlotNodes tree.val ≤ 146 := by unfold compactSlotNodes; split <;> omega
  -- Batch 1
  obtain ⟨B, known1, hB, hBmem, hcb1, hkn1v⟩ :=
    emitted_collect_batch_nodes_eq hSort hDedup known0 proof queries tree 1#usize nodeVal
      htree (Or.inr rfl) hplen hqbound (by omega) (by simpa using hbatch1_ok)
  have hkn1_eq : known1.val.map (fun kv => ((kv.1.1.val, kv.1.2.val), kv.2)) =
      (suppliedPositions 18 A).map (fun p => (p, nodeVal p)) ++
      (suppliedPositions 18 B).map (fun p => (p, nodeVal p)) := by
    rw [hkn1v, hkn0v]; simp [alloc.vec.Vec.new]
  have hB_le : (suppliedPositions 18 B).length ≤ compactSlotNodes (3 + tree.val) :=
    (hbatch1_ok B hB (by simpa using hBmem)).1
  have hcs1_le : compactSlotNodes (3 + tree.val) ≤ 172 := by unfold compactSlotNodes; split <;> omega
  have hkn1_len : known1.val.length < 2 ^ 32 := by
    have := congrArg List.length hkn1_eq
    simp only [List.length_map, List.length_append] at this
    omega
  -- Merged queries M = A ∪ B
  obtain ⟨vM, hvM, hM, hMlen, hMmem⟩ :=
    emitted_distinct_sorted_eq hSort hDedup (Array.to_slice queries) (decide (tree = 2#usize))
      (by simp [Array.to_slice])
  let M : List Nat := vM.val.map UScalar.val
  have hMlen22 : M.length ≤ 22 := by
    simp only [M, List.length_map]; simpa [Array.to_slice] using hMlen
  have hMmem' : ∀ q, q ∈ M ↔ ∃ u ∈ queries.val, q = if tree = 2#usize then u.val / 4 else u.val := by
    intro q; rw [hMmem q]; simp [Array.to_slice]
  have hMbound : ∀ q ∈ M, q < 2 ^ 18 := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := (hMmem' q).mp hq
    have := hqbound u hu
    split_ifs <;> omega
  have hU : ∀ q, q ∈ M ↔ q ∈ A ∨ q ∈ B := by
    intro q
    rw [hMmem', hAmem, hBmem]
    simp only [↓reduceIte, show ¬ (1#usize = 0#usize) from by decide]
    have hsplit : queries.val = queries.val.slice 0 10 ++ queries.val.slice 10 22 := by
      have hlen22 : queries.val.length = 22 := by simp
      unfold List.slice
      simp only [Nat.sub_zero, List.drop_zero, show (22 - 10 : Nat) = 12 from rfl]
      have h12 : (queries.val.drop 10).take 12 = queries.val.drop 10 :=
        List.take_of_length_le (by rw [List.length_drop, hlen22])
      rw [h12]
      exact (List.take_append_drop 10 queries.val).symm
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hsplit, List.mem_append] at hu
      rcases hu with hu0 | hu1
      · exact Or.inl ⟨u, hu0, rfl⟩
      · exact Or.inr ⟨u, hu1, rfl⟩
    · rintro (⟨u, hu0, rfl⟩ | ⟨u, hu1, rfl⟩)
      · exact ⟨u, by rw [hsplit, List.mem_append]; exact Or.inl hu0, rfl⟩
      · exact ⟨u, by rw [hsplit, List.mem_append]; exact Or.inr hu1, rfl⟩
  have hvMb : ∀ x ∈ vM.val, x.val < 2 ^ 31 := by
    intro x hx; have := hMbound x.val (List.mem_map_of_mem hx); omega
  obtain ⟨merged, hmerged, hmerged_v⟩ :=
    emitted_supplied_positions_eq_model (alloc.vec.Vec.deref vM) (by
      rw [vec_deref_val]; simp only [M, List.length_map] at hMlen22; omega)
      (by simpa [vec_deref_val] using hvMb)
  rw [vec_deref_val] at hmerged_v
  have hmerged_len_eq : merged.val.length = (suppliedPositions 18 M).length := by
    have := congrArg List.length hmerged_v; simpa [M] using this
  obtain ⟨slotCap, hslotCap, hslotCap_v⟩ := one_tx_slot_nodes_idx tree htree
  have hmerged_le_cap : merged.val.length ≤ slotCap.val := by
    rw [hmerged_len_eq, hslotCap_v]
    by_cases ht2 : tree = 2#usize
    · subst ht2
      have hM16 : ∀ q ∈ M, q < 2 ^ 16 := by
        intro q hq; obtain ⟨u, hu, rfl⟩ := (hMmem' q).mp hq
        simp only [↓reduceIte]; have := hqbound u hu; omega
      exact suppliedPositions_18_folded_le_254 M hM hMlen22 hM16
    · have h296 : oneTxSlotNodes tree.val = 296 := by
        have : tree.val = 0 ∨ tree.val = 1 := by
          have : tree.val ≠ 2 := fun h => ht2 (UScalar.eq_of_val_eq h)
          omega
        rcases this with h | h <;> rw [h] <;> rfl
      rw [h296]
      exact suppliedPositions_18_le_296 M hM hMlen22 hMbound
  have hnot_gt : ¬ (alloc.vec.Vec.len merged > slotCap) := by
    change ¬ (merged.val.length > slotCap.val); omega
  have hout_cap : out.val.length + 32 * 296 < 2 ^ 32 := by
    rw [hout_len]
    have : tree.val = 0 ∨ tree.val = 1 ∨ tree.val = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  obtain ⟨_, out1, happ, hout1v⟩ :=
    emitted_append_merged_nodes_of_batches out (alloc.vec.Vec.deref known1) merged nodeVal
      M A B hM hA hB hU hMlen22 hMbound (by simpa [vec_deref_val] using hkn1_eq) hmerged_v
      (by simpa [vec_deref_val] using hkn1_len) hout_cap
  have ht1v : (Usize.wrapping_add tree 1#usize).val = tree.val + 1 :=
    PlatformWord.usize_wrapping_add_one tree (by omega)
  obtain ⟨offNext, hoffNext, hoffNext_v⟩ :=
    one_tx_slot_offset_eq (Usize.wrapping_add tree 1#usize) (by omega)
  rw [ht1v] at hoffNext_v
  obtain ⟨out2, hres, hout2v⟩ :=
    wp_to_ok (alloc.vec.Vec.resize_spec core.clone.CloneU8 out1 offNext 0#u8 rfl)
  have hraw_len : (((suppliedPositions 18 M).map (fun p => (nodeVal p).val)).flatten).length =
      32 * (suppliedPositions 18 M).length := by
    rw [List.length_flatten, List.map_map]
    have hconst : ∀ p ∈ suppliedPositions 18 M, (nodeVal p).val.length = 32 := fun p _ => by simp
    have hmap : (suppliedPositions 18 M).map (fun p => (nodeVal p).val.length) =
        List.replicate (suppliedPositions 18 M).length 32 := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp [hconst _ (List.getElem_mem _)]
    rw [show (List.length ∘ fun p => (nodeVal p).val) = (fun p => (nodeVal p).val.length) from rfl,
      hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hoff_step : oneTxSlotOff tree.val + 32 * oneTxSlotNodes tree.val = oneTxSlotOff (tree.val + 1) := by
    have : tree.val = 0 ∨ tree.val = 1 ∨ tree.val = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  have hout1_len_le : out1.val.length ≤ offNext.val := by
    rw [hout1v, List.length_append, hout_len, hraw_len, hoffNext_v, ← hoff_step]
    have : (suppliedPositions 18 M).length ≤ oneTxSlotNodes tree.val := by omega
    omega
  refine ⟨M, out2, hM, hMmem', ?_, ?_, ?_⟩
  · unfold verifier.candidate.one_tx.pack_tree
    rw [hcb0, bind_ok]
    change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ())) _ = _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hcb1, bind_ok]
    change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ())) _ = _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok, hvM, hmerged, hslotCap, hnot_gt, ↓reduceIte]
    rw [happ, bind_ok]
    change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ())) _ = _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.lift, bind_tc_eq,
      hoffNext, hres]
  · rw [hout2v, List.resize]
    simp only [Nat.zero_le, ↓reduceIte, List.take_of_length_le hout1_len_le]
    rw [hout1v, List.length_append, hout_len, hoffNext_v, ← hoff_step, List.append_assoc]
    have hsub : oneTxSlotOff tree.val + 32 * oneTxSlotNodes tree.val -
        (oneTxSlotOff tree.val + (((suppliedPositions 18 M).map (fun p => (nodeVal p).val)).flatten).length) =
        32 * oneTxSlotNodes tree.val - (((suppliedPositions 18 M).map (fun p => (nodeVal p).val)).flatten).length := by
      omega
    rw [hsub]; rfl
  · rw [hout2v, List.resize]
    simp only [Nat.zero_le, ↓reduceIte, List.length_append, List.length_take, List.length_replicate,
      Nat.min_eq_left hout1_len_le]
    omega

/-! ## 7. Full End-to-End Emitted `verifier.candidate.one_tx.pack_nodes` -/

/-- **Full Emitted `verifier.candidate.one_tx.pack_nodes` Functional Correctness (C2 Core Theorem)**:
Given any 57,607-byte compact core proof `proof` whose 6 split node slots hold committed Merkle
nodes from trees `nodeVal 0, nodeVal 1, nodeVal 2`, any 22 query indices `< 2^18`, and any
384-byte Stage-D sumcheck `certificate`, emitted `verifier.candidate.one_tx.pack_nodes`
UNCONDITIONALLY returns `ok (.Ok out)` where `out.val` is the exact 55,815-byte packed wire:
```
"ASPIS\0\0\2" ++ proof[8..28359]
  ++ paddedTreeSlot 0 M0 (nodeVal 0)
  ++ paddedTreeSlot 1 M1 (nodeVal 1)
  ++ paddedTreeSlot 2 M2 (nodeVal 2)
  ++ certificate
```
with ZERO Merkle hashing and ZERO 64-bit platform assumptions. -/
theorem emitted_pack_nodes_eq_wire
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (proof : Slice U8) (queries : Array U32 22#usize) (certificate : Slice U8)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (hplen : 57607 ≤ proof.val.length)
    (hcert : certificate.val.length = 384)
    (hqbound : ∀ u ∈ queries.val, u.val < 2 ^ 18)
    (hslots : ∀ (t : Nat) (_ : t < 3) (b : Nat) (_ : b < 2) (B : List Nat),
      B.Pairwise (· < ·) →
      (∀ q, q ∈ B ↔ ∃ u ∈ queries.val.slice (if b = 0 then 0 else 10) (if b = 0 then 10 else 22),
        q = if t = 2 then u.val / 4 else u.val) →
      (suppliedPositions 18 B).length ≤ compactSlotNodes (3 * b + t) ∧
      SlotMatchesTree proof (3 * b + t) (suppliedPositions 18 B) (nodeVal t)) :
    ∃ (M0 M1 M2 : List Nat) (out : alloc.vec.Vec U8),
      M0.Pairwise (· < ·) ∧ M1.Pairwise (· < ·) ∧ M2.Pairwise (· < ·) ∧
      (∀ q, q ∈ M0 ↔ ∃ u ∈ queries.val, q = u.val) ∧
      (∀ q, q ∈ M1 ↔ ∃ u ∈ queries.val, q = u.val) ∧
      (∀ q, q ∈ M2 ↔ ∃ u ∈ queries.val, q = u.val / 4) ∧
      verifier.candidate.one_tx.pack_nodes proof queries certificate = ok (.Ok out) ∧
      out.val.length = 55815 ∧
      out.val =
        verifier.candidate.one_tx.format.MAGIC.val ++
        (proof.val.slice 0 28359).drop 8 ++
        paddedTreeSlot 0 M0 (nodeVal 0) ++
        paddedTreeSlot 1 M1 (nodeVal 1) ++
        paddedTreeSlot 2 M2 (nodeVal 2) ++
        certificate.val := by
  obtain ⟨rPB, hPB, hPBv⟩ := one_tx_proof_bytes_eq_55815
  obtain ⟨rON, hON, hONv⟩ := compact_off_nodes_eq_28359
  -- Slice proof[..28359]
  obtain ⟨sPre, hsPre, hsPrev, hsPrel⟩ := wp_to_ok
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := rON } proof
      (by change rON.val ≤ proof.val.length; omega))
  have hsPre_len : sPre.val.length = 28359 := by
    have : sPre.val.length = rON.val := by simpa [Slice.length] using hsPrel
    omega
  -- Extend empty vec with proof[..28359]
  let out0 := alloc.vec.Vec.with_capacity U8 rPB
  have hout0v : out0.val = [] := by simp [out0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨out1, hext1, hout1v⟩ := vec_extend_from_slice_u8_p2 out0 sPre (by rw [hout0v]; simp; omega)
  have hout1v' : out1.val = proof.val.slice 0 28359 := by
    rw [hout1v, hout0v, List.nil_append, hsPrev, hONv]
  have hout1_len : out1.val.length = 28359 := by rw [hout1v, hout0v, List.nil_append, hsPre_len]
  -- Overwrite out1[..8] with MAGIC
  obtain ⟨⟨s1, back1⟩, himut, hs1v, hs1l, hback1⟩ := wp_to_ok
    (alloc.vec.Vec.index_mut_RangeTo_spec out1 { «end» := 8#usize }
      (by change (8#usize).val ≤ out1.val.length; have : (8#usize).val = 8 := rfl; omega))
  have hs1len8 : s1.val.length = 8 := by
    have : s1.val.length = (8#usize).val := by simpa [Slice.length] using hs1l
    exact this
  have hcopy_magic : core.slice.Slice.copy_from_slice core.marker.CopyU8 s1
      (Array.to_slice verifier.candidate.one_tx.format.MAGIC) =
      ok (Array.to_slice verifier.candidate.one_tx.format.MAGIC) := by
    unfold core.slice.Slice.copy_from_slice
    have hleq : s1.len = (Array.to_slice verifier.candidate.one_tx.format.MAGIC).len := by
      apply UScalar.eq_of_val_eq
      change s1.val.length = (Array.to_slice verifier.candidate.one_tx.format.MAGIC).val.length
      simp [Array.to_slice, hs1len8]
    simp [hleq]
  let out2 := back1 (Array.to_slice verifier.candidate.one_tx.format.MAGIC)
  have hM8 : verifier.candidate.one_tx.format.MAGIC.val.length = 8 := by simp
  have hout2v : out2.val = verifier.candidate.one_tx.format.MAGIC.val ++ (proof.val.slice 0 28359).drop 8 := by
    have hb := hback1 (Array.to_slice verifier.candidate.one_tx.format.MAGIC)
    rw [hb, hout1v']
    unfold List.setSlice!
    have hplen28 : (proof.val.slice 0 28359).length = 28359 := by
      rw [← hout1v']; exact hout1_len
    have hmin8 : min 8 (min 28359 proof.val.length) = 8 := by omega
    simp only [Array.to_slice, Slice.from_val, List.slice, Nat.sub_zero, List.drop_zero,
      List.length_take, hM8, hmin8, List.take_zero, List.nil_append, Nat.zero_add]
    have htake8 : verifier.candidate.one_tx.format.MAGIC.val.take 8 =
        verifier.candidate.one_tx.format.MAGIC.val := List.take_of_length_le (by omega)
    rw [htake8]
  have hout2_len : out2.val.length = oneTxSlotOff 0 := by
    rw [hout2v, List.length_append, List.length_drop, hM8]
    have hplen28 : (proof.val.slice 0 28359).length = 28359 := by
      rw [← hout1v']; exact hout1_len
    rw [hplen28]; decide
  -- Tree 0
  obtain ⟨M0, out3, hM0, hM0m, hpt0, hout3v, hout3l⟩ :=
    emitted_pack_tree_eq hSort hDedup out2 proof queries 0#usize (nodeVal 0)
      (by decide) hout2_len hplen hqbound
      (fun B hB hm => by
        have := hslots 0 (by decide) 0 (by decide) B hB (by
          intro q; rw [hm q]; simp [show ¬ (0#usize = 2#usize) from by decide])
        simpa using this)
      (fun B hB hm => by
        have := hslots 0 (by decide) 1 (by decide) B hB (by
          intro q; rw [hm q]; simp [show ¬ (0#usize = 2#usize) from by decide])
        simpa using this)
  -- Tree 1
  obtain ⟨M1, out4, hM1, hM1m, hpt1, hout4v, hout4l⟩ :=
    emitted_pack_tree_eq hSort hDedup out3 proof queries 1#usize (nodeVal 1)
      (by decide) hout3l hplen hqbound
      (fun B hB hm => by
        have := hslots 1 (by decide) 0 (by decide) B hB (by
          intro q; rw [hm q]; simp [show ¬ (1#usize = 2#usize) from by decide])
        simpa using this)
      (fun B hB hm => by
        have := hslots 1 (by decide) 1 (by decide) B hB (by
          intro q; rw [hm q]; simp [show ¬ (1#usize = 2#usize) from by decide])
        simpa using this)
  -- Tree 2 (folded)
  obtain ⟨M2, out5, hM2, hM2m, hpt2, hout5v, hout5l⟩ :=
    emitted_pack_tree_eq hSort hDedup out4 proof queries 2#usize (nodeVal 2)
      (by decide) hout4l hplen hqbound
      (fun B hB hm => by
        have := hslots 2 (by decide) 0 (by decide) B hB (by
          intro q; rw [hm q]; simp)
        simpa using this)
      (fun B hB hm => by
        have := hslots 2 (by decide) 1 (by decide) B hB (by
          intro q; rw [hm q]; simp)
        simpa using this)
  -- Append certificate (384 bytes) → total 55,431 + 384 = 55,815 bytes
  have hout5_len : out5.val.length = 55431 := by simpa [oneTxSlotOff] using hout5l
  obtain ⟨out6, hext6, hout6v⟩ := vec_extend_from_slice_u8_p2 out5 certificate (by omega)
  have hout6_len : out6.val.length = 55815 := by rw [hout6v, List.length_append]; omega
  have hlen_eq : alloc.vec.Vec.len out6 = rPB := by
    apply UScalar.eq_of_val_eq
    change out6.val.length = rPB.val; omega
  have hnot_ne : ¬ (alloc.vec.Vec.len out6 != rPB) := by
    simp [hlen_eq]
  refine ⟨M0, M1, M2, out6, hM0, hM1, hM2,
    by intro q; rw [hM0m q]; simp [show ¬ (0#usize = 2#usize) from by decide],
    by intro q; rw [hM1m q]; simp [show ¬ (1#usize = 2#usize) from by decide],
    by intro q; rw [hM2m q]; simp,
    ?_, hout6_len, ?_⟩
  · unfold verifier.candidate.one_tx.pack_nodes
    rw [hPB, bind_ok, hON, bind_ok]
    change Aeneas.Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := rON } proof) _ = _
    rw [hsPre, bind_ok]
    change Aeneas.Std.bind (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out0 sPre) _ = _
    rw [hext1, bind_ok, himut, bind_ok]
    change Aeneas.Std.bind (Aeneas.Std.lift (Array.to_slice verifier.candidate.one_tx.format.MAGIC)) _ = _
    simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok, hcopy_magic]
    change Aeneas.Std.bind (verifier.candidate.one_tx.pack_tree out2 proof queries 0#usize) _ = _
    rw [hpt0, bind_ok]
    change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ())) _ = _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hpt1, bind_ok]
    change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ())) _ = _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hpt2, bind_ok]
    change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ())) _ = _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hext6, bind_ok]
    simp only [hnot_ne, ↓reduceIte]; rfl
  · rw [hout6v, hout5v, hout4v, hout3v, hout2v]
    simp only [List.append_assoc]; rfl

#print axioms compact_slot_offset_eq
#print axioms one_tx_slot_offset_eq
#print axioms emitted_packed_node_at_eq
#print axioms emitted_append_known_nodes_eq
#print axioms emitted_distinct_sorted_eq
#print axioms emitted_supplied_positions_eq_model
#print axioms emitted_collect_batch_nodes_eq
#print axioms emitted_pack_tree_eq
#print axioms emitted_pack_nodes_eq_wire

end CpLink
end
