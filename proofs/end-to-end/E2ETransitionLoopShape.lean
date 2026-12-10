import AspisBlitzRustConvW14Step1
import AspisSemBEmptyRoot
import AspisSemBCarry
import E2EPoseidonCompressBridge

/-!
# E2ETransitionLoopShape — non-carry frontier shape from the verifier's `validate_transition_loop`

Stage 4 of `docs/end-to-end/TERMINAL-APPEND-PLAN.md`.  If the emitted verifier host check
`validate_transition_loop` succeeds, every non-carry level of the candidate afterstate frontier
equals the empty root (levels below the carry, or levels whose index bit is zero) or the live
frontier cell.  Current pin only (`AspisX1`); see the "Re-check on HVZK" section of
`docs/end-to-end/E2E-F16-RESULT.md`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.LoopShape

open Aeneas Aeneas.Std Aeneas.Std.WP
open AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_terminal
open AspisE2E.MerkleForest AspisE2E.ForestBase

private theorem usize_size_gt_96_ls : 96 < UScalar.size UScalarTy.Usize := by
  rw [UScalar.size_def]
  change 96 < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem range20_next_ls (i : Usize) (hi : i.val < 20) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := i, «end» := 20#usize } : core.ops.range.Range Usize) =
      .ok (some i, { start := Usize.wrapping_add i 1#usize, «end» := 20#usize }) := by
  have hw := usize_size_gt_96_ls
  have hs := core.iter.range.IteratorRange.next_UScalar_some_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) ({ start := i, «end» := 20#usize }) (by
      change i.val < (20#usize).val; scalar_tac)
  have res : ∀ {α : Type} (m : Result α) (p : α → Prop), WP.spec m p → ∃ a, m = .ok a ∧ p a := by
    intro α m p hm
    cases h : m with
    | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
    | vis e k => simp [h] at hm
    | div => simp [h] at hm
  obtain ⟨⟨o, r⟩, he, ho, hstart, hend⟩ := res _ _ hs
  subst o
  have hr : r = ({ start := Usize.wrapping_add i 1#usize, «end» := 20#usize } :
      core.ops.range.Range Usize) := by
    cases r with
    | mk rs re =>
      simp only at hstart hend
      have h1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        simp only [show (1#usize).val = 1 from by scalar_tac]
        exact Nat.mod_eq_of_lt (by omega)
      have e1 : rs = Usize.wrapping_add i 1#usize := UScalar.eq_of_val_eq (by rw [h1]; exact hstart)
      subst e1; subst hend; rfl
  simpa only [hr] using he

theorem range20_none_ls (i : Usize) (hi : 20 ≤ i.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := i, «end» := 20#usize } : core.ops.range.Range Usize) =
      .ok (none, { start := i, «end» := 20#usize }) := by
  have hs := core.iter.range.IteratorRange.next_UScalar_none_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro a b; rfl) ({ start := i, «end» := 20#usize }) (by
      change (20#usize).val ≤ i.val; scalar_tac)
  cases h : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := i, «end» := 20#usize } : core.ops.range.Range Usize) with
  | ret p =>
    simp only [h, WP.spec_ok] at hs
    rcases p with ⟨o, r⟩
    rcases hs with ⟨rfl, rfl⟩
    rfl
  | vis e k => simp [h] at hs
  | div => simp [h] at hs

theorem wrapping_add_one_val (k : Usize) (hk : k.val < 20) :
    (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
  have hw := usize_size_gt_96_ls
  rw [Usize.wrapping_add_val_eq]
  simp only [show (1#usize).val = 1 from by scalar_tac]
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_wrapping_shr_val_ls (x : U64) (s : U32) (hs : s.val < 64) :
    (U64.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  unfold U64.wrapping_shr UScalar.wrapping_shr
  have hmod : s.bv.toNat % 64 = s.bv.toNat := Nat.mod_eq_of_lt hs
  change (x.bv >>> (s.bv.toNat % 64)).toNat = x.bv.toNat / 2 ^ s.bv.toNat
  rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem spec_result_ls {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

theorem m31_slice_eq_ls (a b : Slice aspis_core.field.M31) :
    core.slice.cmp.PartialEqSlice.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b (by
      intro x y
      simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bind_tc_eq])
  obtain ⟨out, he, hp⟩ := spec_result_ls hs
  rw [he]
  cases out <;> simp_all

theorem m31_array_eq_ls {n : Usize} (a b : Array aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a.val = b.val)) := by
  have hs := m31_slice_eq_ls (Array.to_slice a) (Array.to_slice b)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs

theorem m31_array_ne_ls {n : Usize} (a b : Array aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (!decide (a.val = b.val)) := by
  simp [core.array.equality.PartialEqArray.ne, m31_array_eq_ls, bind_tc_eq]

theorem empty_root_of_lt (k : Usize) (hk : k.val < 20) :
    empty_root k = .ok (emptyNode poolCompress poolEmptyLeaf k.val) := by
  have e : k = Usize.ofNatCore (Fin.mk k.val hk).val (by scalar_tac) :=
    UScalar.eq_of_val_eq (by simp)
  rw [e]
  exact AspisE2E.PoseidonBridge.empty_root_x1_eq_emptyNode ⟨k.val, hk⟩

theorem bit_zero_iff (index : U64) (k : Usize) (hk : k.val < 20) :
    (((index.wrapping_shr (UScalar.cast UScalarTy.U32 k)) &&& 1#u64) = 0#u64) ↔
      bitAt index.val k.val = false := by
  have hcast : (UScalar.cast UScalarTy.U32 k).val = k.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change k.val < 2 ^ 32; omega)
  have hsh := u64_wrapping_shr_val_ls index (UScalar.cast UScalarTy.U32 k) (by omega)
  rw [hcast] at hsh
  have hv : (((index.wrapping_shr (UScalar.cast UScalarTy.U32 k)) &&& 1#u64)).val =
      (index.val / 2 ^ k.val) % 2 := by
    rw [UScalar.val_and, hsh]
    have : (1#u64).val = 1 := by scalar_tac
    rw [this, Nat.and_one_is_mod]
  constructor
  · intro h0
    have := congrArg UScalar.val h0
    rw [hv] at this
    have h0' : (0#u64).val = 0 := by scalar_tac
    rw [h0'] at this
    rw [bitAt_eq_mod]
    simp [this]
  · intro hb
    rw [bitAt_eq_mod] at hb
    apply UScalar.eq_of_val_eq
    rw [hv]
    have h0' : (0#u64).val = 0 := by scalar_tac
    rw [h0']
    have : ¬ ((index.val / 2 ^ k.val) % 2 = 1) := by simpa using hb
    omega

abbrev Rng (k : Usize) : core.ops.range.Range Usize := { start := k, «end» := 20#usize }

theorem body_carry (k : Usize) (hk : k.val < 20)
    (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (after : PoolV1PairVerifiedAfterstateV1) (index : U64) :
    validate_transition_loop.body a after index k (Rng k) =
      .ok (.cont (Rng (Usize.wrapping_add k 1#usize))) := by
  have hc20 : k < 20#usize := by scalar_tac
  unfold validate_transition_loop.body
  rw [range20_next_ls k hk]
  simp! only [bind_tc_eq, bind_ok, if_pos rfl, if_pos hc20, if_true, ite_true, Rng]

theorem body_below (k carry : Usize) (hk : k.val < 20) (hkc : ¬ k = carry) (hlt : k < carry)
    (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (after : PoolV1PairVerifiedAfterstateV1) (index : U64) :
    validate_transition_loop.body a after index carry (Rng k) =
      if (!decide ((AspisRefine.Semantic.arrayAt after.next_frontier ⟨k.val, by scalar_tac⟩ :
            Array aspis_core.field.M31 8#usize).val = (emptyNode poolCompress poolEmptyLeaf k.val).val)) = true
      then .ok (.done (.Err PoolV1PairForestSemanticTerminalErrorV1.InvalidAppendTransition))
      else .ok (.cont (Rng (Usize.wrapping_add k 1#usize))) := by
  have hE := empty_root_of_lt k hk
  have hI := AspisRefine.Semantic.array_index_at after.next_frontier k (by scalar_tac)
  unfold validate_transition_loop.body
  rw [range20_next_ls k hk]
  simp! only [bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, if_neg hkc, if_pos hlt,
    hE, hI, m31_array_ne_ls, lift, Rng]

theorem body_above (k carry : Usize) (hk : k.val < 20) (hkc : ¬ k = carry) (hlt : ¬ k < carry)
    (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (after : PoolV1PairVerifiedAfterstateV1) (index : U64) :
    validate_transition_loop.body a after index carry (Rng k) =
      if (!decide ((AspisRefine.Semantic.arrayAt after.next_frontier ⟨k.val, by scalar_tac⟩ :
            Array aspis_core.field.M31 8#usize).val =
          (if bitAt index.val k.val = false then emptyNode poolCompress poolEmptyLeaf k.val
           else AspisRefine.Semantic.arrayAt a ⟨k.val, by scalar_tac⟩).val)) = true
      then .ok (.done (.Err PoolV1PairForestSemanticTerminalErrorV1.InvalidAppendTransition))
      else .ok (.cont (Rng (Usize.wrapping_add k 1#usize))) := by
  have hE := empty_root_of_lt k hk
  have hI := AspisRefine.Semantic.array_index_at after.next_frontier k (by scalar_tac)
  have hA := AspisRefine.Semantic.array_index_at a k (by scalar_tac)
  unfold validate_transition_loop.body
  rw [range20_next_ls k hk]
  by_cases hb0 : (((index.wrapping_shr (UScalar.cast UScalarTy.U32 k)) &&& 1#u64) = 0#u64)
  · have hbit := (bit_zero_iff index k hk).mp hb0
    simp! only [bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, if_neg hkc, if_neg hlt,
      hE, hI, hA, m31_array_ne_ls, lift, if_pos hb0, hbit, if_true, ite_true, Rng]
  · have hbit : ¬ bitAt index.val k.val = false := fun h => hb0 ((bit_zero_iff index k hk).mpr h)
    simp! only [bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, if_neg hkc, if_neg hlt,
      hE, hI, hA, m31_array_ne_ls, lift, if_neg hb0, if_neg hbit, if_false, ite_false, Rng]

theorem validate_transition_loop_shape :
    ∀ (n : Nat) (k : Usize) (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
      (after : PoolV1PairVerifiedAfterstateV1) (index : U64) (carry : Usize),
      20 - k.val = n → k.val ≤ 20 →
      validate_transition_loop (Rng k) a after index carry = .ok (.Ok ()) →
      ∀ (j : Nat) (hj : j < 20), k.val ≤ j → j ≠ carry.val →
        (AspisRefine.Semantic.arrayAt after.next_frontier ⟨j, by scalar_tac⟩ : Array aspis_core.field.M31 8#usize) =
          (if j < carry.val ∨ bitAt index.val j = false then emptyNode poolCompress poolEmptyLeaf j
           else AspisRefine.Semantic.arrayAt a ⟨j, by scalar_tac⟩) := by
  intro n
  induction n with
  | zero =>
    intro k a after index carry hn hk20 h j hj hkj hjc
    omega
  | succ n ih =>
    intro k a after index carry hn hk20 h j hj hkj hjc
    have hk : k.val < 20 := by omega
    have hw1 := wrapping_add_one_val k hk
    have hNext : validate_transition_loop (Rng (Usize.wrapping_add k 1#usize)) a after index carry = .ok (.Ok ()) →
        ∀ (j : Nat) (hj : j < 20), k.val + 1 ≤ j → j ≠ carry.val →
          (AspisRefine.Semantic.arrayAt after.next_frontier ⟨j, by scalar_tac⟩ : Array aspis_core.field.M31 8#usize) =
            (if j < carry.val ∨ bitAt index.val j = false then emptyNode poolCompress poolEmptyLeaf j
             else AspisRefine.Semantic.arrayAt a ⟨j, by scalar_tac⟩) := by
      intro ht j hj hkj hjc
      exact ih _ a after index carry (by omega) (by omega) ht j hj (by omega) hjc
    unfold validate_transition_loop at h
    rw [loop.eq_1] at h
    have hNext' : loop (fun iter1 => validate_transition_loop.body a after index carry iter1)
        (Rng (Usize.wrapping_add k 1#usize)) = .ok (.Ok ()) →
        ∀ (j : Nat) (hj : j < 20), k.val + 1 ≤ j → j ≠ carry.val →
          (AspisRefine.Semantic.arrayAt after.next_frontier ⟨j, by scalar_tac⟩ : Array aspis_core.field.M31 8#usize) =
            (if j < carry.val ∨ bitAt index.val j = false then emptyNode poolCompress poolEmptyLeaf j
             else AspisRefine.Semantic.arrayAt a ⟨j, by scalar_tac⟩) := fun ht => hNext (by
      unfold validate_transition_loop; exact ht)
    by_cases hkc : k = carry
    · subst hkc
      rw [body_carry k hk a after index] at h
      simp only [bind_ok] at h
      exact hNext' h j hj (by omega) hjc
    · by_cases hlt : k < carry
      · rw [body_below k carry hk hkc hlt a after index] at h
        by_cases hb : (!decide ((AspisRefine.Semantic.arrayAt after.next_frontier ⟨k.val, by scalar_tac⟩ :
            Array aspis_core.field.M31 8#usize).val = (emptyNode poolCompress poolEmptyLeaf k.val).val)) = true
        · rw [if_pos hb] at h
          simp at h
        · rw [if_neg hb] at h
          simp only [bind_ok] at h
          by_cases hjk : j = k.val
          · subst hjk
            have hd : (AspisRefine.Semantic.arrayAt after.next_frontier ⟨k.val, by scalar_tac⟩ :
                Array aspis_core.field.M31 8#usize).val = (emptyNode poolCompress poolEmptyLeaf k.val).val := by
              simpa using hb
            rw [if_pos (Or.inl (by scalar_tac))]
            apply Aeneas.Std.Array.ext
            exact hd
          · exact hNext' h j hj (by omega) hjc
      · rw [body_above k carry hk hkc hlt a after index] at h
        by_cases hb : (!decide ((AspisRefine.Semantic.arrayAt after.next_frontier ⟨k.val, by scalar_tac⟩ :
            Array aspis_core.field.M31 8#usize).val =
          (if bitAt index.val k.val = false then emptyNode poolCompress poolEmptyLeaf k.val
           else AspisRefine.Semantic.arrayAt a ⟨k.val, by scalar_tac⟩).val)) = true
        · rw [if_pos hb] at h
          simp at h
        · rw [if_neg hb] at h
          simp only [bind_ok] at h
          by_cases hjk : j = k.val
          · subst hjk
            have hd : (AspisRefine.Semantic.arrayAt after.next_frontier ⟨k.val, by scalar_tac⟩ :
                Array aspis_core.field.M31 8#usize).val =
              (if bitAt index.val k.val = false then emptyNode poolCompress poolEmptyLeaf k.val
               else AspisRefine.Semantic.arrayAt a ⟨k.val, by scalar_tac⟩).val := by
              simpa using hb
            have hnl : ¬ k.val < carry.val := fun h' => hlt (by scalar_tac)
            have hcond : (k.val < carry.val ∨ bitAt index.val k.val = false) ↔ bitAt index.val k.val = false := by
              constructor
              · rintro (h1 | h1)
                · exact absurd h1 hnl
                · exact h1
              · exact Or.inr
            rw [if_congr hcond rfl rfl]
            apply Aeneas.Std.Array.ext
            exact hd
          · exact hNext' h j hj (by omega) hjc

theorem validate_transition_loop_shape_from_zero
    (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (after : PoolV1PairVerifiedAfterstateV1) (index : U64) (carry : Usize)
    (h : validate_transition_loop (Rng 0#usize) a after index carry = .ok (.Ok ())) :
    ∀ (j : Nat) (hj : j < 20), j ≠ carry.val →
      (AspisRefine.Semantic.arrayAt after.next_frontier ⟨j, by scalar_tac⟩ : Array aspis_core.field.M31 8#usize) =
        (if j < carry.val ∨ bitAt index.val j = false then emptyNode poolCompress poolEmptyLeaf j
         else AspisRefine.Semantic.arrayAt a ⟨j, by scalar_tac⟩) := fun j hj hjc =>
  validate_transition_loop_shape 20 0#usize a after index carry (by scalar_tac) (by scalar_tac) h j hj
    (by scalar_tac) hjc

#print axioms validate_transition_loop_shape_from_zero

end AspisE2E.LoopShape
end
