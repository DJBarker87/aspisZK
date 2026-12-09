import PlatformWord
import CpVerifMain
import G37CompilerChecks
import AspisHonestTransitionW11

/-!
# CpAlign Stage 24 Statement & Afterstate Codecs (`CpAlignStage24Codecs`)

Pure `AspisX1` / `ProverAspis` statement-codec and validation lemmas used by
`CpAlignStage24Pub` to discharge `PublicPre`, `TransitionConsistent`, and
`frame_for_publication` directly from `hcompile` with ZERO extra library rows.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open CpLink.VerifyBridge

attribute [local instance] Classical.propDecidable

/-! ## 1. Basic Helpers (`Usize`, `Array`, `digest_is_canonical`, `encode_digest_canonical`) -/

theorem usize_32_lt_s24 : 2 ^ 32 ≤ UScalar.size UScalarTy.Usize :=
  CpVerif.Reverse.hsz_usize_rs

theorem usize_cMax_ge_s24 : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Usize.max, Usize.numBits, h]

@[simp] theorem to_slice_len_eq {α : Type} {n : Usize} (a : Array α n) :
    (Array.to_slice a).length = n.val := by
  simp [Slice.length, Array.to_slice, Slice.from_val, a.property]

@[simp] theorem to_slice_val_len_eq {α : Type} {n : Usize} (a : Array α n) :
    (Array.to_slice a).val.length = n.val := by
  simp [Array.to_slice, Slice.from_val, a.property]

theorem of_wp_s24 {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases hm : m with
  | ret v => exact ⟨v, rfl, by simpa [hm] using h⟩
  | vis _ _ => simp [hm] at h
  | div => simp [hm] at h

theorem usize_add_ok_s24 (i k : Usize) (hb : i.val + k.val < 2 ^ 32) :
    (i + k : Result Usize) = ok (Usize.wrapping_add i k) ∧ (Usize.wrapping_add i k).val = i.val + k.val := by
  have hsz := usize_32_lt_s24
  have hcm := usize_cMax_ge_s24
  have hval : (Usize.wrapping_add i k).val = i.val + k.val := by
    rw [Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hle : i.val + k.val ≤ Usize.max := by omega
  obtain ⟨v, hv, hvv⟩ := of_wp_s24 (Usize.add_spec (x := i) (y := k) hle)
  have hveq : v = Usize.wrapping_add i k := UScalar.eq_of_val_eq (by omega)
  exact ⟨by rw [← hveq]; exact hv, hval⟩

theorem array_u8_eq_decide {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  obtain ⟨r, hr, hspec⟩ := of_wp_s24
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
      (Array.to_slice a) (Array.to_slice b) (by intro x y; simp))
  have hr' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok r := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using hr
  rw [hr']
  congr 1
  have hab : (Array.to_slice a = Array.to_slice b) ↔ (a = b) := by
    constructor
    · intro h
      apply Aeneas.Std.Array.ext
      simpa [Array.to_slice, Slice.from_val] using congrArg Slice.val h
    · intro h; rw [h]
  by_cases h : a = b
  · have ht : r = true := hspec.mpr (hab.mpr h)
    simp [h, ht]
  · have hf : r = false := by
      cases r with
      | false => rfl
      | true => exact absurd (hab.mp (hspec.mp rfl)) h
    simp [h, hf]

theorem array_u8_ne_decide {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (a ≠ b)) := by
  change (Aeneas.Std.bind (core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b)
    (fun b => ok (!b))) = ok (decide (a ≠ b))
  rw [array_u8_eq_decide a b, bind_ok]
  by_cases h : a = b <;> simp [h]

theorem array32_ne_zero_of_map_ne (a : Array U8 32#usize)
    (hne : a.val.map AspisRefine.Semantic.byteAbs ≠ AspisRefine.HonestWallet.zero32) :
    a ≠ Array.repeat 32#usize 0#u8 := by
  intro heq; apply hne; rw [heq]
  simp [Array.repeat_val, AspisRefine.HonestWallet.zero32, AspisRefine.Semantic.byteAbs]

def nonZero32 : Array U8 32#usize := Array.repeat 32#usize 1#u8

theorem nonZero32_ne_zero : nonZero32 ≠ Array.repeat 32#usize 0#u8 := by
  intro h
  have h0 := congrArg (fun x : Array U8 32#usize => x.val[0]?) h
  simp [nonZero32, Array.repeat_val] at h0

theorem x1_digest_ne_self (d : Array AspisX1.aspis_core.field.M31 8#usize) :
    core.array.equality.PartialEqArray.ne
      AspisX1.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 d d = ok false := by
  obtain ⟨r, hr, hspec⟩ := of_wp_s24
    (core.slice.cmp.PartialEqSlice.eq_homo_spec
      AspisX1.aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      (Array.to_slice d) (Array.to_slice d)
      (by
        intro x y
        simp [AspisX1.aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
          core.cmp.PartialEq.ne.default,
          AspisX1.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]))
  have hrt : r = true := hspec.mpr rfl
  subst hrt
  have hr' : core.array.equality.PartialEqArray.eq
      AspisX1.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 d d = ok true := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using hr
  change (Aeneas.Std.bind
    (core.array.equality.PartialEqArray.eq AspisX1.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 d d)
    (fun b => ok (!b))) = ok false
  rw [hr', bind_ok]; rfl

theorem x1_pair_capacity_eq :
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY = ok 1048576#u64 := by
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
  rfl

theorem pa_pair_capacity_eq :
    ProverAspis.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY = ok 1048576#u64 := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
    ProverAspis.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
  rfl

theorem x1_digest_is_canonical_of_canon (d : Array AspisX1.aspis_core.field.M31 8#usize)
    (hc : ∀ x ∈ d.val, AspisRefine.CanonM31 x) :
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical d = ok true := by
  have hlen : d.val.length = 8 := d.property
  have hslen : (Slice.len (Array.to_slice d)).val = 8 := by
    rw [Slice.len_val, Array.length_to_slice]; rfl
  have hloop : ∀ (i : Usize), i.val ≤ 8 →
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop d i = ok true := by
    intro i hi
    induction hrem : 8 - i.val generalizing i with
    | zero =>
      have hbody : AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body d i = ok (.done true) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body
        simp only [Aeneas.Std.lift, bind_ok]
        have hge : ¬ (i < Slice.len (Array.to_slice d)) := by
          rw [UScalar.lt_equiv, hslen]; omega
        rw [ite_eq_right hge]
      unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop
      rw [Aeneas.Std.loop.eq_def, hbody, bind_ok]
    | succ rem ih =>
      have hilt : i.val < 8 := by omega
      have hilt' : i < Slice.len (Array.to_slice d) := by
        rw [UScalar.lt_equiv, hslen]; omega
      have hidx : Array.index_usize d i = ok (d.val[i.val]'(by omega)) := by
        simp [Array.index_usize, hlen, hilt]
      have hcan : ¬ (d.val[i.val]'(by omega) ≥ AspisX1.aspis_core.field.P) := by
        have hci := hc _ (List.getElem_mem (by omega : i.val < d.val.length))
        simp only [AspisX1.aspis_core.field.P, ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq]
        change (d.val[i.val]'(by omega)).val < 2147483647 at hci
        omega
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        simpa using (usize_add_ok_s24 i 1#usize (by simp; omega)).2
      have hbody : AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body d i =
          ok (.cont (Usize.wrapping_add i 1#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body
        simp only [Aeneas.Std.lift, bind_ok]
        rw [ite_eq_left hilt', hidx, bind_ok, ite_eq_right hcan]
      unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop
      rw [Aeneas.Std.loop.eq_def, hbody, bind_ok]
      exact ih (Usize.wrapping_add i 1#usize) (by omega) (by omega)
  exact hloop 0#usize (by decide)

theorem x1_payment_digest_is_canonical_of_canon (d : Array AspisX1.aspis_core.field.M31 8#usize)
    (hc : ∀ x ∈ d.val, AspisRefine.CanonM31 x) :
    AspisX1.aspis_statement.pool_v1.payment_relation.digest_is_canonical d = ok true := by
  have hlt : ∀ i : Nat, (hi : i < 8) → (d.val[i]'(by rw [d.property]; exact hi)).val < 2147483647 :=
    fun i hi => hc _ (List.getElem_mem _)
  have hlen : d.val.length = 8 := d.property
  have hidx : ∀ (k : Usize) (hk : k.val < 8), Array.index_usize d k = ok (d.val[k.val]'(by omega)) := fun k hk => by
    simp [Array.index_usize, hlen, hk]
  have hltU : ∀ i : Nat, (hi : i < 8) → (d.val[i]'(by omega) < 2147483647#u32) := fun i hi => by
    simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq]; exact hlt i hi
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.digest_is_canonical
  simp only [hidx 0#usize (by decide), hidx 1#usize (by decide), hidx 2#usize (by decide),
    hidx 3#usize (by decide), hidx 4#usize (by decide), hidx 5#usize (by decide),
    hidx 6#usize (by decide), hidx 7#usize (by decide),
    UScalar.ofNatCore_val_eq, bind_ok, AspisX1.aspis_core.field.P,
    hltU 0 (by decide), hltU 1 (by decide), hltU 2 (by decide), hltU 3 (by decide),
    hltU 4 (by decide), hltU 5 (by decide), hltU 6 (by decide), hltU 7 (by decide),
    ↓reduceIte, decide_true]

theorem x1_encode_digest_canonical_total (d : Array AspisX1.aspis_core.field.M31 8#usize) :
    ∃ out : Array U8 32#usize,
      AspisX1.aspis_statement.atomic_statement.encode_digest_canonical d = ok out := by
  have hsz := usize_32_lt_s24
  have hloop : ∀ (i : Usize) (out : Array U8 32#usize), i.val ≤ 8 →
      ∃ out', AspisX1.aspis_statement.atomic_statement.encode_digest_canonical_loop
        ⟨⟨Array.to_slice d, i.val⟩, i⟩ out = ok out' := by
    intro i out hi
    induction hrem : 8 - i.val generalizing i out with
    | zero =>
      refine ⟨out, ?_⟩
      have hbody : AspisX1.aspis_statement.atomic_statement.encode_digest_canonical_loop.body
          ⟨⟨Array.to_slice d, i.val⟩, i⟩ out = ok (.done out) := by
        unfold AspisX1.aspis_statement.atomic_statement.encode_digest_canonical_loop.body
        have hge : ¬ (i.val < 8) := by omega
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, hge, bind_ok]
      unfold AspisX1.aspis_statement.atomic_statement.encode_digest_canonical_loop
      rw [Aeneas.Std.loop.eq_def]; dsimp only
      rw [hbody, bind_ok]
    | succ rem ih =>
      have hilt : i.val < 8 := by omega
      have hdl : (Array.to_slice d).val.length = 8 := by simp [Array.to_slice, Slice.from_val, d.property]
      obtain ⟨hadd, hi1⟩ := usize_add_ok_s24 i 1#usize (by simp; omega)
      have hi1' : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by simpa using hi1
      have hm : (Usize.wrapping_mul i 4#usize).val = i.val * 4 := by
        rw [Usize.wrapping_mul_val_eq]
        simp only [UScalar.ofNatCore_val_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have hen : (Usize.wrapping_add (Usize.wrapping_mul i 4#usize) 4#usize).val = i.val * 4 + 4 := by
        rw [Usize.wrapping_add_val_eq, hm]
        simp only [UScalar.ofNatCore_val_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have hbody : ∃ out1, AspisX1.aspis_statement.atomic_statement.encode_digest_canonical_loop.body
          ⟨⟨Array.to_slice d, i.val⟩, i⟩ out =
          ok (.cont (⟨⟨Array.to_slice d, (Usize.wrapping_add i 1#usize).val⟩, Usize.wrapping_add i 1#usize⟩, out1)) := by
        unfold AspisX1.aspis_statement.atomic_statement.encode_digest_canonical_loop.body
        have hstep : core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter AspisX1.aspis_core.field.M31)
            ⟨⟨Array.to_slice d, i.val⟩, i⟩ =
            ok (some (i, (Array.to_slice d).val[i.val]'(by omega)),
              ⟨⟨Array.to_slice d, i.val + 1⟩, Usize.wrapping_add i 1#usize⟩) := by
          simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
            core.slice.iter.IteratorSliceIter.next, core.iter.traits.iterator.IteratorSliceIter,
            hdl, hilt, hadd]
        rw [hstep, bind_ok]
        have ho : out.val.length = 32 := out.property
        have hwp : (do
            let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out
              { start := Usize.wrapping_mul i 4#usize,
                «end» := Usize.wrapping_add (Usize.wrapping_mul i 4#usize) 4#usize }
            let s1 := Array.to_slice (core.num.U32.to_le_bytes ((Array.to_slice d).val[i.val]'(by omega)))
            let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
            ok (index_mut_back s2)) ⦃ fun _ => True ⦄ := by
          step*
          all_goals try (simp_all [UScalar.ofNatCore_val_eq, Array.length_eq, hm, hen, ho] <;> scalar_tac)
        obtain ⟨out1, hout1, _⟩ := of_wp_s24 hwp
        obtain ⟨⟨s, back⟩, him, hout1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hout1
        obtain ⟨s2, hcp, hout1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hout1
        have ho1 : back s2 = out1 := Result.ok_injective hout1
        refine ⟨out1, ?_⟩
        let it1 : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter AspisX1.aspis_core.field.M31) :=
          ⟨⟨Array.to_slice d, i.val + 1⟩, Usize.wrapping_add i 1#usize⟩
        change (do
            let i0 ← lift (Usize.wrapping_mul i 4#usize)
            let i1 ← lift (Usize.wrapping_mul i 4#usize)
            let i2 ← lift (Usize.wrapping_add i1 4#usize)
            let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out { start := i0, «end» := i2 }
            let a ← AspisX1.aspis_core.field.M31.to_le_bytes ((Array.to_slice d).val[i.val]'(by omega))
            let s1 ← lift (Array.to_slice a)
            let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
            ok (ControlFlow.cont (it1, index_mut_back s2))) = _
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
        rw [him, bind_ok]
        simp only [AspisX1.aspis_core.field.M31.to_le_bytes, Aeneas.Std.lift, bind_tc_eq, bind_ok]
        rw [hcp, bind_ok, ho1, hi1']
      obtain ⟨out1, hbeq⟩ := hbody
      obtain ⟨out', hout'⟩ := ih (Usize.wrapping_add i 1#usize) out1 (by omega) (by omega)
      refine ⟨out', ?_⟩
      unfold AspisX1.aspis_statement.atomic_statement.encode_digest_canonical_loop
      rw [Aeneas.Std.loop.eq_def]
      dsimp only
      rw [hbeq, bind_ok]; exact hout'
  obtain ⟨out, hout⟩ := hloop 0#usize (Array.repeat 32#usize 0#u8) (by decide)
  refine ⟨out, ?_⟩
  unfold AspisX1.aspis_statement.atomic_statement.encode_digest_canonical
  have hiter : core.slice.Slice.iter (Array.to_slice d) = ok ⟨Array.to_slice d, 0⟩ := rfl
  have henum : core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter AspisX1.aspis_core.field.M31)
      ⟨Array.to_slice d, 0⟩ = ok ⟨⟨Array.to_slice d, 0⟩, 0#usize⟩ := rfl
  simp only [Aeneas.Std.lift, bind_ok, hiter, henum]
  exact hout

/-! ## 2. Afterstate Encoding (`AspisX1` and `ProverAspis`) -/

theorem x1_validate_verified_afterstate_ok
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (hpos : 0 < a.next_pair_index.val) (hle : a.next_pair_index.val ≤ 1048576)
    (hroot : ∀ x ∈ a.next_root.val, AspisRefine.CanonM31 x)
    (hfr : ∀ i : Fin 20, ∀ x ∈ (a.next_frontier.val[i.val]'(by rw [a.next_frontier.property]; exact i.isLt)).val, AspisRefine.CanonM31 x) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = ok (.Ok ()) := by
  unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
  have hne0 : a.next_pair_index ≠ 0#u64 := fun h => by
    have := congrArg UScalar.val h; change a.next_pair_index.val = 0 at this; omega
  rw [ite_eq_right hne0, x1_pair_capacity_eq, bind_ok]
  have hnotgt : ¬ (a.next_pair_index > 1048576#u64) := by
    simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq]; omega
  rw [ite_eq_right hnotgt, x1_digest_is_canonical_of_canon a.next_root hroot, bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hfl : a.next_frontier.val.length = 20 := a.next_frontier.property
  have hslen : (Slice.len (Array.to_slice a.next_frontier)).val = 20 := by
    rw [Slice.len_val, Array.length_to_slice]; rfl
  have hloop : ∀ (lvl : Usize), lvl.val ≤ 20 →
      AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop a.next_frontier lvl = ok (.Ok ()) := by
    intro lvl hl
    induction hrem : 20 - lvl.val generalizing lvl with
    | zero =>
      have hbody : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body a.next_frontier lvl =
          ok (.done (.Ok ())) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body
        simp only [Aeneas.Std.lift, bind_ok]
        have hge : ¬ (lvl < Slice.len (Array.to_slice a.next_frontier)) := by
          rw [UScalar.lt_equiv, hslen]; omega
        rw [ite_eq_right hge]
      unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop
      rw [Aeneas.Std.loop.eq_def, hbody, bind_ok]
    | succ rem ih =>
      have hlt : lvl.val < 20 := by omega
      have hlt' : lvl < Slice.len (Array.to_slice a.next_frontier) := by
        rw [UScalar.lt_equiv, hslen]; omega
      have hidx : Array.index_usize a.next_frontier lvl = ok (a.next_frontier.val[lvl.val]'(by omega)) := by
        simp [Array.index_usize, hfl, hlt]
      have hcan := x1_digest_is_canonical_of_canon _ (hfr ⟨lvl.val, hlt⟩)
      have hi1 : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 := by
        simpa using (usize_add_ok_s24 lvl 1#usize (by simp; omega)).2
      have hbody : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body a.next_frontier lvl =
          ok (.cont (Usize.wrapping_add lvl 1#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body
        simp only [Aeneas.Std.lift, bind_ok]
        rw [ite_eq_left hlt', hidx, bind_ok, hcan, bind_ok]
        simp only [↓reduceIte]
      unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop
      rw [Aeneas.Std.loop.eq_def, hbody, bind_ok]
      exact ih (Usize.wrapping_add lvl 1#usize) (by omega) (by omega)
  exact hloop 0#usize (by decide)

-- expensive: simp on the loop output over the 8-element frontier array hits the recursion limit
set_option maxRecDepth 4096 in
theorem x1_encode_afterstate_ok_of_canon
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (hpos : 0 < a.next_pair_index.val) (hle : a.next_pair_index.val ≤ 1048576)
    (hroot : ∀ x ∈ a.next_root.val, AspisRefine.CanonM31 x)
    (hfr : ∀ i : Fin 20, ∀ x ∈ (a.next_frontier.val[i.val]'(by rw [a.next_frontier.property]; exact i.isLt)).val, AspisRefine.CanonM31 x) :
    ∃ pre : Array U8 688#usize,
      AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 a =
        ok (.Ok pre) := by
  have hval := x1_validate_verified_afterstate_ok a hpos hle hroot hfr
  have hsz := usize_32_lt_s24
  have hloop : ∀ (i : Usize) (out : Array U8 688#usize), i.val ≤ 20 →
      ∃ out', AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
        ⟨⟨Array.to_slice a.next_frontier, i.val⟩, i⟩ out = ok out' := by
    intro i out hi
    induction hrem : 20 - i.val generalizing i out with
    | zero =>
      refine ⟨out, ?_⟩
      have hbody : AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body
          ⟨⟨Array.to_slice a.next_frontier, i.val⟩, i⟩ out = ok (.done out) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body
        have hge : ¬ (i.val < 20) := by omega
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, hge, bind_ok]
      unfold AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
      rw [Aeneas.Std.loop.eq_def]; dsimp only
      rw [hbody, bind_ok]
    | succ rem ih =>
      have hilt : i.val < 20 := by omega
      have hfl : (Array.to_slice a.next_frontier).val.length = 20 := by
        simp [Array.to_slice, Slice.from_val, a.next_frontier.property]
      obtain ⟨hadd, hi1⟩ := usize_add_ok_s24 i 1#usize (by simp; omega)
      have hi1' : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by simpa using hi1
      have hm : (Usize.wrapping_mul 32#usize i).val = 32 * i.val := by
        rw [Usize.wrapping_mul_val_eq]; simp only [UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hst : (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)).val = 48 + 32 * i.val := by
        rw [Usize.wrapping_add_val_eq, hm]; simp only [UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hen : (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val = 80 + 32 * i.val := by
        rw [Usize.wrapping_add_val_eq, hst]; simp only [UScalar.ofNatCore_val_eq]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨enc, henc⟩ := x1_encode_digest_canonical_total ((Array.to_slice a.next_frontier).val[i.val]'(by omega))
      have hbody : ∃ out1, AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body
          ⟨⟨Array.to_slice a.next_frontier, i.val⟩, i⟩ out =
          ok (.cont (⟨⟨Array.to_slice a.next_frontier, (Usize.wrapping_add i 1#usize).val⟩, Usize.wrapping_add i 1#usize⟩, out1)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body
        have hstep : core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter (Array AspisX1.aspis_core.field.M31 8#usize))
            ⟨⟨Array.to_slice a.next_frontier, i.val⟩, i⟩ =
            ok (some (i, (Array.to_slice a.next_frontier).val[i.val]'(by omega)),
              ⟨⟨Array.to_slice a.next_frontier, i.val + 1⟩, Usize.wrapping_add i 1#usize⟩) := by
          simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
            core.slice.iter.IteratorSliceIter.next, core.iter.traits.iterator.IteratorSliceIter,
            hfl, hilt, hadd]
        rw [hstep, bind_ok]
        have hwp : (do
            let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out
              { start := Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i),
                «end» := Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize }
            let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice enc)
            ok (index_mut_back s2)) ⦃ fun _ => True ⦄ := by
          step*
          all_goals try (simp_all [UScalar.ofNatCore_val_eq, Array.length_eq, hst, hen] <;> scalar_tac)
        obtain ⟨out1, hout1, _⟩ := of_wp_s24 hwp
        obtain ⟨⟨s, back⟩, him, hout1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hout1
        obtain ⟨s2, hcp, hout1⟩ := CpLink.VerifyBridge.res_bind_eq_ok hout1
        have ho1 : back s2 = out1 := Result.ok_injective hout1
        refine ⟨out1, ?_⟩
        let it1 : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array AspisX1.aspis_core.field.M31 8#usize)) :=
          ⟨⟨Array.to_slice a.next_frontier, i.val + 1⟩, Usize.wrapping_add i 1#usize⟩
        change (do
            let i1 ← lift (Usize.wrapping_mul 32#usize i)
            let offset ← lift (Usize.wrapping_add 48#usize i1)
            let i2 ← lift (Usize.wrapping_add offset 32#usize)
            let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out { start := offset, «end» := i2 }
            let a1 ← AspisX1.aspis_statement.atomic_statement.encode_digest_canonical ((Array.to_slice a.next_frontier).val[i.val]'(by omega))
            let s1 ← lift (Array.to_slice a1)
            let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
            ok (ControlFlow.cont (it1, index_mut_back s2))) = _
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
        rw [him, bind_ok, henc, bind_ok]
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
        rw [hcp, bind_ok, ho1, hi1']
      obtain ⟨out1, hbeq⟩ := hbody
      obtain ⟨out', hout'⟩ := ih (Usize.wrapping_add i 1#usize) out1 (by omega) (by omega)
      refine ⟨out', ?_⟩
      unfold AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
      rw [Aeneas.Std.loop.eq_def]
      dsimp only
      rw [hbeq, bind_ok]; exact hout'
  obtain ⟨encR, hencR⟩ := x1_encode_digest_canonical_total a.next_root
  have hwp : AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 a
      ⦃ fun r => ∃ pre, r = .Ok pre ⦄ := by
    unfold AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
    simp only [hval, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hencR, Aeneas.Std.lift]
    step*
    all_goals try (simp_all [UScalar.ofNatCore_val_eq, Array.length_eq] <;> scalar_tac)
    obtain ⟨outF, houtF⟩ := hloop 0#usize _ (by decide)
    simp only [UScalar.ofNatCore_val_eq] at houtF
    have hiter : core.slice.Slice.iter (Array.to_slice a.next_frontier) = ok ⟨Array.to_slice a.next_frontier, 0⟩ := rfl
    have henum : core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter (Array AspisX1.aspis_core.field.M31 8#usize))
        ⟨Array.to_slice a.next_frontier, 0⟩ = ok ⟨⟨Array.to_slice a.next_frontier, 0⟩, 0#usize⟩ := rfl
    rw [hiter, bind_ok, henum, bind_ok, houtF, bind_ok]
    simp
  obtain ⟨_, heq, pre, rfl⟩ := of_wp_s24 hwp
  exact ⟨pre, heq⟩

theorem pa_encode_afterstate_ok_of_canon
    (a : ProverAspis.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (hpos : 0 < a.next_pair_index.val) (hle : a.next_pair_index.val ≤ 1048576)
    (hroot : ∀ x ∈ a.next_root.val, AspisRefine.CanonM31 x)
    (hfr : ∀ i : Fin 20, ∀ x ∈ (a.next_frontier.val[i.val]'(by rw [a.next_frontier.property]; exact i.isLt)).val, AspisRefine.CanonM31 x) :
    ∃ pre : Array U8 688#usize,
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 a =
        ok (.Ok pre) := by
  obtain ⟨pre, hpre⟩ := x1_encode_afterstate_ok_of_canon (CpLink.VerifyBridge.trAfterstate a) hpos hle hroot hfr
  refine ⟨pre, ?_⟩
  have hdig : ∀ d, ProverAspis.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical d =
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical d := fun d => by
    unfold ProverAspis.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      ProverAspis.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop
    congr 1; funext j
    unfold ProverAspis.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body
    simp only [ProverAspis.aspis_core.field.P, AspisX1.aspis_core.field.P]
  have hval_pa : ProverAspis.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = ok (.Ok ()) := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
    have hne0 : a.next_pair_index ≠ 0#u64 := fun h => by
      have := congrArg UScalar.val h; change a.next_pair_index.val = 0 at this; omega
    rw [ite_eq_right hne0, pa_pair_capacity_eq, bind_ok]
    have hnotgt : ¬ (a.next_pair_index > 1048576#u64) := by
      simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq]; omega
    rw [ite_eq_right hnotgt, hdig, x1_digest_is_canonical_of_canon a.next_root hroot, bind_ok]
    simp only [↓reduceIte]
    have hfl : a.next_frontier.val.length = 20 := a.next_frontier.property
    have hslen : (Slice.len (Array.to_slice a.next_frontier)).val = 20 := by
      rw [Slice.len_val, Array.length_to_slice]; rfl
    have hloop : ∀ (lvl : Usize), lvl.val ≤ 20 →
        ProverAspis.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop a.next_frontier lvl = ok (.Ok ()) := by
      intro lvl hl
      induction hrem : 20 - lvl.val generalizing lvl with
      | zero =>
        have hbody : ProverAspis.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body a.next_frontier lvl =
            ok (.done (.Ok ())) := by
          unfold ProverAspis.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body
          simp only [Aeneas.Std.lift, bind_ok]
          have hge : ¬ (lvl < Slice.len (Array.to_slice a.next_frontier)) := by
            rw [UScalar.lt_equiv, hslen]; omega
          rw [ite_eq_right hge]
        unfold ProverAspis.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop
        rw [Aeneas.Std.loop.eq_def, hbody, bind_ok]
      | succ rem ih =>
        have hlt : lvl.val < 20 := by omega
        have hlt' : lvl < Slice.len (Array.to_slice a.next_frontier) := by
          rw [UScalar.lt_equiv, hslen]; omega
        have hidx : Array.index_usize a.next_frontier lvl = ok (a.next_frontier.val[lvl.val]'(by omega)) := by
          simp [Array.index_usize, hfl, hlt]
        have hcan := x1_digest_is_canonical_of_canon _ (hfr ⟨lvl.val, hlt⟩)
        have hi1 : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 := by
          simpa using (usize_add_ok_s24 lvl 1#usize (by simp; omega)).2
        have hbody : ProverAspis.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body a.next_frontier lvl =
            ok (.cont (Usize.wrapping_add lvl 1#usize)) := by
          unfold ProverAspis.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body
          simp only [Aeneas.Std.lift, bind_ok]
          rw [ite_eq_left hlt', hidx, bind_ok, hdig, hcan, bind_ok]
          simp only [↓reduceIte]
        unfold ProverAspis.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop
        rw [Aeneas.Std.loop.eq_def, hbody, bind_ok]
        exact ih (Usize.wrapping_add lvl 1#usize) (by omega) (by omega)
    exact hloop 0#usize (by decide)
  have henc_eq : ∀ d, ProverAspis.aspis_statement.atomic_statement.encode_digest_canonical d =
      AspisX1.aspis_statement.atomic_statement.encode_digest_canonical d := fun d => by
    unfold ProverAspis.aspis_statement.atomic_statement.encode_digest_canonical
      AspisX1.aspis_statement.atomic_statement.encode_digest_canonical
      ProverAspis.aspis_statement.atomic_statement.encode_digest_canonical_loop
      AspisX1.aspis_statement.atomic_statement.encode_digest_canonical_loop
    rfl
  have hloop_eq : ∀ iter out,
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop iter out =
      AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop iter out := fun iter out => by
    unfold ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
      AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
    rfl
  have hmag : ProverAspis.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC =
      AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC
      AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC
    apply Aeneas.Std.Array.ext; rfl
  have hv1 : ProverAspis.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION =
      AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION
      AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION
    rfl
  have hv2 : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION =
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION
    rfl
  have hv3 : ProverAspis.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION =
      AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION := by
    unfold ProverAspis.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION
      AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION
    rfl
  have hpre_rw : (do
      let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (Array.repeat 688#usize 0#u8) { «end» := 4#usize }
      let s1 ← lift ProverAspis.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC.to_slice
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let output2 ← (index_mut_back s2).update 4#usize ProverAspis.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION
      let output3 ← output2.update 5#usize ProverAspis.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION
      let output4 ← output3.update 6#usize ProverAspis.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION
      let output5 ← output4.update 7#usize 1#u8
      let (s3, index_mut_back1) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) output5 { start := 8#usize, «end» := 16#usize }
      let a_1 ← lift (core.num.U64.to_le_bytes a.next_pair_index)
      let s4 ← lift a_1.to_slice
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let (s6, index_mut_back2) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) (index_mut_back1 s5) { start := 16#usize, «end» := 48#usize }
      let a1 ← ProverAspis.aspis_statement.atomic_statement.encode_digest_canonical a.next_root
      let s7 ← lift a1.to_slice
      let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
      let s9 ← lift a.next_frontier.to_slice
      let i ← core.slice.Slice.iter s9
      let iter ← core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter (Array ProverAspis.aspis_core.field.M31 8#usize)) i
      let output8 ← ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
        iter (index_mut_back2 s8)
      ok (@core.result.Result.Ok (Array U8 688#usize) AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifierTransportErrorV1 output8)) =
      ok (.Ok pre) := by
    unfold AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 at hpre
    rw [x1_validate_verified_afterstate_ok (CpLink.VerifyBridge.trAfterstate a) hpos hle hroot hfr] at hpre
    simpa only [CpLink.VerifyBridge.trAfterstate, henc_eq, hloop_eq, hmag, hv1, hv2, hv3,
      bind_ok, core.result.Result.Insts.CoreOpsTry.branch] using hpre
  unfold ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
  rw [hval_pa, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hcongr_p : ∀ {α β γ δ : Type} {m : Result (α × β)}
      {f : α → β → Result γ} {g : α → β → Result δ} {z : γ} {w : δ},
      (do let (x, y) ← m; f x y) = ok z →
      (∀ x y, f x y = ok z → g x y = ok w) →
      (do let (x, y) ← m; g x y) = ok w := by
    intro α β γ δ m f g z w h ih
    obtain ⟨⟨x, y⟩, hm, hf⟩ := CpLink.VerifyBridge.res_bind_eq_ok h
    rw [hm, bind_ok]; exact ih x y hf
  have hcongr_s : ∀ {α γ δ : Type} {m : Result α}
      {f : α → Result γ} {g : α → Result δ} {z : γ} {w : δ},
      (do let x ← m; f x) = ok z →
      (∀ x, f x = ok z → g x = ok w) →
      (do let x ← m; g x) = ok w := by
    intro α γ δ m f g z w h ih
    obtain ⟨x, hm, hf⟩ := CpLink.VerifyBridge.res_bind_eq_ok h
    rw [hm, bind_ok]; exact ih x hf
  repeat (first
    | (apply hcongr_p hpre_rw; intro _ _ hpre_rw)
    | (apply hcongr_s hpre_rw; intro _ hpre_rw))
  exact congrArg (fun z => ok (@core.result.Result.Ok (Array U8 688#usize) _ z))
    (core.result.Result.Ok.inj (Result.ok_injective hpre_rw))

/-! ## 3. `AspisX1` Output Lane, Snapshot, Late Statement, & Payment Public Encoders -/

theorem x1_output_lane_ok_of_canon (nul : Array AspisX1.aspis_core.field.M31 8#usize)
    (hcan : ∀ x ∈ nul.val, AspisRefine.CanonM31 x) :
    ∃ lane : U8,
      AspisX1.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 nul =
        ok (.Ok lane) ∧ lane.val < 8 := by
  have hcan_acc : AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical nul = ok true := by
    have heq : AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical nul =
        AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical nul := by
      unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical
        AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
        AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop
        AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop
      rfl
    rw [heq]; exact x1_digest_is_canonical_of_canon nul hcan
  obtain ⟨enc, henc⟩ := x1_encode_digest_canonical_total nul
  have hfirst : ∃ b : U8, AspisX1.aspis_statement.pool_v1.pair_forest_accounts.first_canonical_byte nul = ok b := by
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.first_canonical_byte
    rw [henc, bind_ok]
    have hl : enc.val.length = 32 := enc.property
    exact ⟨enc.val[0]'(by omega), by simp [Array.index_usize, Array.getElem?_eq_getElem, hl, Result.ofOption]⟩
  obtain ⟨b, hb⟩ := hfirst
  refine ⟨b &&& 7#u8, ?_, ?_⟩
  · unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1
    rw [hcan_acc, bind_ok, ite_eq_left rfl, hb, bind_ok]
    simp only [Aeneas.Std.lift, bind_ok]
  · have hbv : (b &&& 7#u8).val = b.val &&& 7 := by
      change (b &&& 7#u8).bv.toNat = b.bv.toNat &&& (7#u8).bv.toNat
      exact BitVec.toNat_and b.bv (7#u8).bv
    rw [hbv]
    have : b.val &&& 7 ≤ 7 := Nat.and_le_right
    omega

theorem x1_validate_live_snapshot_ok
    (s : AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (hpool : s.pool ≠ Array.repeat 32#usize 0#u8)
    (hdom : s.deployment_domain ≠ Array.repeat 32#usize 0#u8)
    (hseq : s.sequence = s.next_pair_index)
    (hlt : s.next_pair_index.val < 1048576)
    (hroot : ∀ x ∈ s.current_root.val, AspisRefine.CanonM31 x)
    (hfr : ∀ i : Fin 20, ∀ x ∈ (s.frontier.val[i.val]'(by rw [s.frontier.property]; exact i.isLt)).val, AspisRefine.CanonM31 x) :
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 s = ok (.Ok ()) := by
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1
  dsimp only
  rw [array_u8_eq_decide s.pool _, decide_eq_false hpool, bind_ok, ite_eq_right Bool.false_ne_true]
  rw [array_u8_eq_decide s.deployment_domain _, decide_eq_false hdom, bind_ok, ite_eq_right Bool.false_ne_true]
  rw [hseq, ite_eq_right (by simp)]
  rw [x1_pair_capacity_eq, bind_ok]
  have hnge : ¬ (s.next_pair_index ≥ 1048576#u64) := by
    simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq]; omega
  rw [ite_eq_right hnge, x1_digest_is_canonical_of_canon s.current_root hroot, bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hfl : s.frontier.val.length = 20 := s.frontier.property
  have hslen : (Slice.len (Array.to_slice s.frontier)).val = 20 := by
    rw [Slice.len_val, Array.length_to_slice]; rfl
  have hloop : ∀ (lvl : Usize), lvl.val ≤ 20 →
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop s.frontier lvl = ok (.Ok ()) := by
    intro lvl hl
    induction hrem : 20 - lvl.val generalizing lvl with
    | zero =>
      have hbody : AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop.body s.frontier lvl =
          ok (.done (.Ok ())) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop.body
        simp only [Aeneas.Std.lift, bind_ok]
        have hge : ¬ (lvl < Slice.len (Array.to_slice s.frontier)) := by
          rw [UScalar.lt_equiv, hslen]; omega
        rw [ite_eq_right hge]
      unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop
      rw [Aeneas.Std.loop.eq_def, hbody, bind_ok]
    | succ rem ih =>
      have hilt : lvl.val < 20 := by omega
      have hilt' : lvl < Slice.len (Array.to_slice s.frontier) := by
        rw [UScalar.lt_equiv, hslen]; omega
      have hidx : Array.index_usize s.frontier lvl = ok (s.frontier.val[lvl.val]'(by omega)) := by
        simp [Array.index_usize, hfl, hilt]
      have hcan := x1_digest_is_canonical_of_canon _ (hfr ⟨lvl.val, hilt⟩)
      have hi1 : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 := by
        simpa using (usize_add_ok_s24 lvl 1#usize (by simp; omega)).2
      have hbody : AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop.body s.frontier lvl =
          ok (.cont (Usize.wrapping_add lvl 1#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop.body
        simp only [Aeneas.Std.lift, bind_ok]
        rw [ite_eq_left hilt', hidx, bind_ok, hcan, bind_ok]
        simp only [↓reduceIte]
      unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop
      rw [Aeneas.Std.loop.eq_def, hbody, bind_ok]
      exact ih (Usize.wrapping_add lvl 1#usize) (by omega) (by omega)
  exact hloop 0#usize (by decide)

@[step] private theorem x1_format_binding_spec :
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_FORMAT_BINDING ⦃ fun _ => True ⦄ := by
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_FORMAT_BINDING
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_NOTE_DEPTH
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_SECOND_SENTINEL_LANE
  step*
  all_goals (simp only [AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH]; scalar_tac)

@[step] private theorem x1_encode_live_snapshot_loop_spec
    (fr : Array (Array AspisX1.aspis_core.field.M31 8#usize) 20#usize)
    (buf : Slice U8) (hbl : buf.val.length = 800) :
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop
      ⟨⟨Array.to_slice fr, 0⟩, 0#usize⟩ buf ⦃ fun buf' => buf'.val.length = 800 ⦄ := by
  have hsz := usize_32_lt_s24
  have hloop : ∀ (i : Usize) (b : Slice U8), i.val ≤ 20 → b.val.length = 800 →
      ∃ b', b'.val.length = 800 ∧
        AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop
          ⟨⟨Array.to_slice fr, i.val⟩, i⟩ b = ok b' := by
    intro i b hi hbl0
    induction hrem : 20 - i.val generalizing i b with
    | zero =>
      refine ⟨b, hbl0, ?_⟩
      have hbody : AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop.body
          ⟨⟨Array.to_slice fr, i.val⟩, i⟩ b = ok (.done b) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop.body
        have hge : ¬ (i.val < 20) := by omega
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, hge, bind_ok]
      unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop
      rw [Aeneas.Std.loop.eq_def]; dsimp only
      rw [hbody, bind_ok]
    | succ rem ih =>
      have hilt : i.val < 20 := by omega
      have hfl : (Array.to_slice fr).val.length = 20 := by
        simp [Array.to_slice, Slice.from_val, fr.property]
      obtain ⟨hadd, hi1⟩ := usize_add_ok_s24 i 1#usize (by simp; omega)
      have hi1' : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by simpa using hi1
      have hm : (Usize.wrapping_mul 32#usize i).val = 32 * i.val := by
        rw [Usize.wrapping_mul_val_eq]; simp only [UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hst : (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)).val = 160 + 32 * i.val := by
        rw [Usize.wrapping_add_val_eq, hm]; simp only [UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hen : (Usize.wrapping_add (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val = 192 + 32 * i.val := by
        rw [Usize.wrapping_add_val_eq, hst]; simp only [UScalar.ofNatCore_val_eq]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨enc, henc⟩ := x1_encode_digest_canonical_total ((Array.to_slice fr).val[i.val]'(by omega))
      have hbody : ∃ b1, b1.val.length = 800 ∧
          AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop.body
            ⟨⟨Array.to_slice fr, i.val⟩, i⟩ b =
            ok (.cont (⟨⟨Array.to_slice fr, (Usize.wrapping_add i 1#usize).val⟩, Usize.wrapping_add i 1#usize⟩, b1)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop.body
        have hstep : core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter (Array AspisX1.aspis_core.field.M31 8#usize))
            ⟨⟨Array.to_slice fr, i.val⟩, i⟩ =
            ok (some (i, (Array.to_slice fr).val[i.val]'(by omega)),
              ⟨⟨Array.to_slice fr, i.val + 1⟩, Usize.wrapping_add i 1#usize⟩) := by
          simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
            core.slice.iter.IteratorSliceIter.next, hilt, hadd]
        rw [hstep, bind_ok]
        have hwp : (do
            let (sl, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) b
              { start := Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i),
                «end» := Usize.wrapping_add (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)) 32#usize }
            let sl2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 sl (Array.to_slice enc)
            ok (back sl2)) ⦃ fun b1 => b1.val.length = 800 ⦄ := by
          step*
          all_goals try (simp_all [UScalar.ofNatCore_val_eq, Array.length_eq, Slice.setSlice!_val,
            List.length_setSlice!, hst, hen, hbl0] <;> scalar_tac)
        obtain ⟨b1, hb1_eq, hb1l⟩ := of_wp_s24 hwp
        obtain ⟨⟨sl, back⟩, him, hb1_eq⟩ := CpLink.VerifyBridge.res_bind_eq_ok hb1_eq
        obtain ⟨sl2, hcp, hb1_eq⟩ := CpLink.VerifyBridge.res_bind_eq_ok hb1_eq
        have hb1 : back sl2 = b1 := Result.ok_injective hb1_eq
        refine ⟨b1, hb1l, ?_⟩
        let it1 : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array AspisX1.aspis_core.field.M31 8#usize)) :=
          ⟨⟨Array.to_slice fr, i.val + 1⟩, Usize.wrapping_add i 1#usize⟩
        change (do
            let i1 ← lift (Usize.wrapping_mul 32#usize i)
            let offset ← lift (Usize.wrapping_add 160#usize i1)
            let i2 ← lift (Usize.wrapping_add offset 32#usize)
            let (sl, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) b
              { start := offset, «end» := i2 }
            let a ← AspisX1.aspis_statement.atomic_statement.encode_digest_canonical ((Array.to_slice fr).val[i.val]'(by omega))
            let sl1 ← lift (Array.to_slice a)
            let sl2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 sl sl1
            ok (ControlFlow.cont (it1, back sl2))) = _
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
        rw [him, bind_ok, henc, bind_ok]
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
        rw [hcp, bind_ok, hb1, hi1']
      obtain ⟨b1, hb1l, hbeq⟩ := hbody
      obtain ⟨b', hb'l, hout'⟩ := ih (Usize.wrapping_add i 1#usize) b1 (by omega) hb1l (by omega)
      refine ⟨b', hb'l, ?_⟩
      unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop
      rw [Aeneas.Std.loop.eq_def]
      dsimp only
      rw [hbeq, bind_ok]; exact hout'
  obtain ⟨buf', hbl', hlp⟩ := hloop 0#usize buf (by decide) hbl
  simp only [UScalar.ofNatCore_val_eq] at hlp
  rw [hlp]; simpa only [spec_ok] using hbl'

@[step] theorem x1_encode_live_snapshot_spec
    (s : AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (out : Slice U8) (hout : out.val.length = 800)
    (hval : AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 s = ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1 s out
      ⦃ fun res => res.1 = .Ok () ∧ res.2.val.length = 800 ⦄ := by
  obtain ⟨encR, hencR⟩ := x1_encode_digest_canonical_total s.current_root
  have hlen : Slice.len out = 800#usize := UScalar.eq_of_val_eq (by simpa [Slice.len] using hout)
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1
  simp only [hlen, AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hval, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, hencR, Aeneas.Std.lift,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  step*
  all_goals simp_all only [Slice.length, Array.length_eq, Array.length_to_slice,
    Slice.setSlice!_val, Slice.set_val_eq, List.length_setSlice!, List.length_set]
  all_goals scalar_tac

theorem x1_encode_live_snapshot_ok
    (s : AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (out : Slice U8) (hout : out.val.length = 800)
    (hval : AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 s = ok (.Ok ())) :
    ∃ out', out'.val.length = 800 ∧
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1 s out =
        ok (.Ok (), out') := by
  obtain ⟨⟨r, out'⟩, heq, hr, hl⟩ := of_wp_s24 (x1_encode_live_snapshot_spec s out hout hval)
  dsimp only at hr; subst hr
  exact ⟨out', hl, heq⟩

theorem x1_late_bytes_eq :
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES = ok 1520#usize := by
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES
    AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
    AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES
  have h1 := (usize_add_ok_s24 32#usize 800#usize (by decide)).1
  have h1v := (usize_add_ok_s24 32#usize 800#usize (by decide)).2
  have h832 : Usize.wrapping_add 32#usize 800#usize = 832#usize := UScalar.eq_of_val_eq (by simpa using h1v)
  rw [h832] at h1
  have h0 := (usize_add_ok_s24 8#usize 680#usize (by decide)).1
  have h0v := (usize_add_ok_s24 8#usize 680#usize (by decide)).2
  have h688 : Usize.wrapping_add 8#usize 680#usize = 688#usize := UScalar.eq_of_val_eq (by simpa using h0v)
  rw [h688] at h0
  have h2 := (usize_add_ok_s24 832#usize 688#usize (by decide)).1
  have h2v := (usize_add_ok_s24 832#usize 688#usize (by decide)).2
  have h1520 : Usize.wrapping_add 832#usize 688#usize = 1520#usize := UScalar.eq_of_val_eq (by simpa using h2v)
  rw [h1520] at h2
  rw [h1, bind_ok, h0, bind_ok, h2]

theorem x1_encode_late_statement_ok
    (t : AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
    (out : Slice U8) (hout : out.val.length = 1520)
    (hnext : t.candidate_afterstate.next_pair_index.val = t.live_snapshot.next_pair_index.val + 1)
    (hlt : t.live_snapshot.next_pair_index.val < 1048576)
    (hsnap : AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 t.live_snapshot = ok (.Ok ()))
    (hafter : ∃ pre, AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 t.candidate_afterstate = ok (.Ok pre)) :
    ∃ out', AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 t out =
      ok (.Ok (), out') := by
  obtain ⟨pre, hpre⟩ := hafter
  have hchk : U64.checked_add t.live_snapshot.next_pair_index 1#u64 = some t.candidate_afterstate.next_pair_index := by
    obtain ⟨v, hv, hvv⟩ := of_wp_s24 (U64.add_spec (x := t.live_snapshot.next_pair_index) (y := 1#u64) (by scalar_tac))
    change Option.ofResult (t.live_snapshot.next_pair_index + 1#u64) = _
    rw [hv]; change some v = some t.candidate_afterstate.next_pair_index
    congr 1; apply UScalar.eq_of_val_eq
    have h1 : (1#u64 : U64).val = 1 := rfl
    omega
  have hwp : AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 t out
      ⦃ fun res => res.1 = .Ok () ⦄ := by
    unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1
    have hlen_ne : (Slice.len out != 1520#usize) = false := by
      have : Slice.len out = 1520#usize := UScalar.eq_of_val_eq (by simpa [Slice.len] using hout)
      simp [this]
    have hafter_b : AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES = ok 688#usize := by
      unfold AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
        AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES
      have h0 := (usize_add_ok_s24 8#usize 680#usize (by decide)).1
      have h0v := (usize_add_ok_s24 8#usize 680#usize (by decide)).2
      have h688 : Usize.wrapping_add 8#usize 680#usize = 688#usize := UScalar.eq_of_val_eq (by simpa using h0v)
      rw [h688] at h0; exact h0
    have h32_800 : Usize.wrapping_add 32#usize 800#usize = 832#usize :=
      UScalar.eq_of_val_eq (by simpa using (usize_add_ok_s24 32#usize 800#usize (by decide)).2)
    have h832_688 : Usize.wrapping_add 832#usize 688#usize = 1520#usize :=
      UScalar.eq_of_val_eq (by simpa using (usize_add_ok_s24 832#usize 688#usize (by decide)).2)
    simp only [x1_late_bytes_eq, hafter_b, bind_ok, hlen_ne, Bool.false_eq_true, ↓reduceIte,
      hchk, hpre,
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES,
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES,
      h32_800, Aeneas.Std.lift]
    step*
    all_goals simp_all only [Slice.length, Array.length_eq, Array.length_to_slice,
      Slice.setSlice!_val, Slice.set_val_eq, List.length_setSlice!, List.length_set,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    all_goals try scalar_tac
    all_goals (
      step*
      all_goals simp_all only [Slice.length, Array.length_eq, Array.length_to_slice,
        Slice.setSlice!_val, Slice.set_val_eq, List.length_setSlice!, List.length_set,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      all_goals scalar_tac)
  obtain ⟨⟨r, out'⟩, heq, hr⟩ := of_wp_s24 hwp
  dsimp only at hr; subst hr
  exact ⟨out', heq⟩

theorem x1_validate_fee_ok (fee_amount : U32) (fee_payout : Array U8 32#usize)
    (hlt : fee_amount.val < 2 ^ 30)
    (hfee : AspisRefine.Semantic.CanonicalFee fee_amount fee_payout) :
    AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee fee_amount fee_payout = ok (.Ok ()) := by
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee
  have hvl : AspisX1.aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
    unfold AspisX1.aspis_statement.spend.VALUE_LIMIT; rfl
  rw [hvl, bind_ok]
  have hnge : ¬ (fee_amount ≥ 1073741824#u32) := by
    simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq]; omega
  rw [ite_eq_right hnge]
  dsimp only
  rw [array_u8_eq_decide fee_payout _, bind_ok]
  have hiff : (fee_amount = 0#u32) ↔ (fee_payout = Array.repeat 32#usize 0#u8) := by
    constructor
    · intro h0
      have hm := hfee.mp h0
      apply Aeneas.Std.Array.ext
      simpa [Array.to_slice, Slice.from_val] using congrArg Slice.val hm
    · intro hfp0
      exact hfee.mpr (by rw [hfp0])
  by_cases h0 : fee_amount = 0#u32
  · simp [h0, hiff.mp h0]
  · simp [h0, mt hiff.mpr h0]

private theorem x1_validate_common_ok
    (c : AspisX1.aspis_statement.pool_v1.payment_relation.CommonPublicV1)
    (hpool : c.pool ≠ Array.repeat 32#usize 0#u8)
    (hdom : c.deployment_domain ≠ Array.repeat 32#usize 0#u8)
    (hseq : c.anchor_sequence.val ≤ 1048576)
    (hanc : ∀ x ∈ c.anchor_root.val, AspisRefine.CanonM31 x)
    (hnul : ∀ x ∈ c.nullifier.val, AspisRefine.CanonM31 x)
    (hasset : AspisRefine.CanonM31 c.asset_id) :
    AspisX1.aspis_statement.pool_v1.payment_relation.validate_common c = ok (.Ok ()) := by
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_common
  dsimp only
  rw [array_u8_eq_decide c.pool _, decide_eq_false hpool, bind_ok, ite_eq_right Bool.false_ne_true]
  rw [array_u8_eq_decide c.deployment_domain _, decide_eq_false hdom, bind_ok, ite_eq_right Bool.false_ne_true]
  have hcap : AspisX1.aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY = ok 1048576#u64 := by
    unfold AspisX1.aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY
      AspisX1.aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    rfl
  rw [hcap, bind_ok]
  have hngt : ¬ (c.anchor_sequence > 1048576#u64) := by
    simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq]; omega
  rw [ite_eq_right hngt]
  rw [x1_payment_digest_is_canonical_of_canon c.anchor_root hanc, bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [x1_payment_digest_is_canonical_of_canon c.nullifier hnul, bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hnge : ¬ (c.asset_id ≥ AspisX1.aspis_core.field.P) := by
    simp only [AspisX1.aspis_core.field.P, ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq]
    change c.asset_id.val < 2147483647 at hasset; omega
  rw [ite_eq_right hnge]

private theorem x1_encode_common_total (out : Array U8 284#usize) (magic : Array U8 4#usize)
    (kind : AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind)
    (c : AspisX1.aspis_statement.pool_v1.payment_relation.CommonPublicV1) :
    ∃ out', AspisX1.aspis_statement.pool_v1.payment_relation.encode_common out magic kind c = ok out' := by
  obtain ⟨ea, hea⟩ := x1_encode_digest_canonical_total c.anchor_root
  obtain ⟨en, hen⟩ := x1_encode_digest_canonical_total c.nullifier
  have hwp : AspisX1.aspis_statement.pool_v1.payment_relation.encode_common out magic kind c ⦃ fun _ => True ⦄ := by
    unfold AspisX1.aspis_statement.pool_v1.payment_relation.encode_common
    simp only [hea, hen, bind_ok, Aeneas.Std.lift, AspisX1.aspis_core.field.M31.to_le_bytes,
      AspisX1.aspis_statement.pool_v1.payment_relation.POOL_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.DEPLOYMENT_DOMAIN_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_SEQUENCE_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_ROOT_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.NULLIFIER_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.ASSET_ID_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.AMOUNT_OR_RESERVED_OFFSET]
    step*
    all_goals try (simp_all [UScalar.ofNatCore_val_eq, Array.length_eq] <;> scalar_tac)
  obtain ⟨v, hv, _⟩ := of_wp_s24 hwp; exact ⟨v, hv⟩

theorem x1_encode_transfer_public_ok
    (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (hpool : p.pool ≠ Array.repeat 32#usize 0#u8)
    (hdom : p.deployment_domain ≠ Array.repeat 32#usize 0#u8)
    (hseq : p.anchor_sequence.val ≤ 1048576)
    (hanc : ∀ x ∈ p.anchor_root.val, AspisRefine.CanonM31 x)
    (hnul : ∀ x ∈ p.nullifier.val, AspisRefine.CanonM31 x)
    (hasset : AspisRefine.CanonM31 p.asset_id)
    (hrec : ∀ x ∈ p.recipient_commitment.val, AspisRefine.CanonM31 x)
    (hchg : ∀ x ∈ p.change_commitment.val, AspisRefine.CanonM31 x)
    (hflt : p.fee_amount.val < 2 ^ 30)
    (hfee : AspisRefine.Semantic.CanonicalFee p.fee_amount p.fee_payout_token_account) :
    ∃ out, AspisX1.aspis_statement.pool_v1.payment_relation.encode_pool_v1_private_transfer_public_v1 p = ok (.Ok out) := by
  have hval : AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1 p = ok (.Ok ()) := by
    unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1
      AspisX1.aspis_statement.pool_v1.payment_relation.transfer_common
    rw [bind_ok, x1_validate_common_ok _ hpool hdom hseq hanc hnul hasset, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [x1_payment_digest_is_canonical_of_canon p.recipient_commitment hrec, bind_ok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [x1_payment_digest_is_canonical_of_canon p.change_commitment hchg, bind_ok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [x1_validate_fee_ok p.fee_amount p.fee_payout_token_account hflt hfee, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ec, hec⟩ := x1_encode_common_total (Array.repeat 284#usize 0#u8)
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PRIVATE_TRANSFER_STATEMENT_MAGIC
    .PrivateTransfer ⟨p.pool, p.deployment_domain, p.anchor_sequence, p.anchor_root, p.nullifier, p.asset_id⟩
  obtain ⟨er, her⟩ := x1_encode_digest_canonical_total p.recipient_commitment
  obtain ⟨ech, hech⟩ := x1_encode_digest_canonical_total p.change_commitment
  have hwp : AspisX1.aspis_statement.pool_v1.payment_relation.encode_pool_v1_private_transfer_public_v1 p
      ⦃ fun r => ∃ out, r = .Ok out ⦄ := by
    unfold AspisX1.aspis_statement.pool_v1.payment_relation.encode_pool_v1_private_transfer_public_v1
      AspisX1.aspis_statement.pool_v1.payment_relation.transfer_common
    simp only [hval, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hec, her, hech, Aeneas.Std.lift,
      AspisX1.aspis_statement.pool_v1.payment_relation.FIRST_OUTPUT_OR_DESTINATION_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.SECOND_OUTPUT_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.FEE_AMOUNT_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.FEE_PAYOUT_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.DELIVERY_DIGEST_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES]
    step*
    all_goals try (simp_all [to_slice_len_eq, Slice.length, Array.length_eq]; scalar_tac)
    all_goals exact ⟨_, rfl⟩
  obtain ⟨_, heq, out, rfl⟩ := of_wp_s24 hwp; exact ⟨out, heq⟩

theorem x1_encode_withdrawal_public_ok
    (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hpool : p.pool ≠ Array.repeat 32#usize 0#u8)
    (hdom : p.deployment_domain ≠ Array.repeat 32#usize 0#u8)
    (hseq : p.anchor_sequence.val ≤ 1048576)
    (hanc : ∀ x ∈ p.anchor_root.val, AspisRefine.CanonM31 x)
    (hnul : ∀ x ∈ p.nullifier.val, AspisRefine.CanonM31 x)
    (hasset : AspisRefine.CanonM31 p.asset_id)
    (hamt0 : 0 < p.amount.val) (hamtlt : p.amount.val < 2 ^ 30)
    (hdest : p.destination_token_account ≠ Array.repeat 32#usize 0#u8)
    (hchg : ∀ x ∈ p.change_commitment.val, AspisRefine.CanonM31 x)
    (hflt : p.fee_amount.val < 2 ^ 30)
    (hfee : AspisRefine.Semantic.CanonicalFee p.fee_amount p.fee_payout_token_account) :
    ∃ out, AspisX1.aspis_statement.pool_v1.payment_relation.encode_pool_v1_withdrawal_public_v1 p = ok (.Ok out) := by
  have hval : AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 p = ok (.Ok ()) := by
    unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1
      AspisX1.aspis_statement.pool_v1.payment_relation.withdrawal_common
    rw [bind_ok, x1_validate_common_ok _ hpool hdom hseq hanc hnul hasset, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hne0 : p.amount ≠ 0#u32 := fun h => by have := congrArg UScalar.val h; change p.amount.val = 0 at this; omega
    have hvl : AspisX1.aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
      unfold AspisX1.aspis_statement.spend.VALUE_LIMIT; rfl
    have hnge : ¬ (p.amount ≥ 1073741824#u32) := by
      simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq]; omega
    rw [ite_eq_right hne0, hvl, bind_ok, ite_eq_right hnge]
    rw [array_u8_eq_decide p.destination_token_account _, decide_eq_false hdest, bind_ok, ite_eq_right Bool.false_ne_true]
    rw [x1_payment_digest_is_canonical_of_canon p.change_commitment hchg, bind_ok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [x1_validate_fee_ok p.fee_amount p.fee_payout_token_account hflt hfee, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ec, hec⟩ := x1_encode_common_total (Array.repeat 284#usize 0#u8)
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_WITHDRAWAL_STATEMENT_MAGIC
    .Withdrawal ⟨p.pool, p.deployment_domain, p.anchor_sequence, p.anchor_root, p.nullifier, p.asset_id⟩
  obtain ⟨ech, hech⟩ := x1_encode_digest_canonical_total p.change_commitment
  have hwp : AspisX1.aspis_statement.pool_v1.payment_relation.encode_pool_v1_withdrawal_public_v1 p
      ⦃ fun r => ∃ out, r = .Ok out ⦄ := by
    unfold AspisX1.aspis_statement.pool_v1.payment_relation.encode_pool_v1_withdrawal_public_v1
      AspisX1.aspis_statement.pool_v1.payment_relation.withdrawal_common
    simp only [hval, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hec, hech, Aeneas.Std.lift,
      AspisX1.aspis_statement.pool_v1.payment_relation.AMOUNT_OR_RESERVED_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.FIRST_OUTPUT_OR_DESTINATION_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.SECOND_OUTPUT_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.FEE_AMOUNT_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.FEE_PAYOUT_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.DELIVERY_DIGEST_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES]
    step*
    all_goals try (simp_all [to_slice_len_eq, Slice.length, Array.length_eq]; scalar_tac)
    all_goals exact ⟨_, rfl⟩
  obtain ⟨_, heq, out, rfl⟩ := of_wp_s24 hwp; exact ⟨out, heq⟩

end CpAlign
end
