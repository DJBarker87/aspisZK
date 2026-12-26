import ProverBase
import P6.Poseidon

namespace V2.ProverRefine3
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.ProverRefine2
noncomputable section
set_option maxRecDepth 4096

private theorem usize_lt_pow (n : ℕ) (hn : n ≤ 100000) : n < 2 ^ UScalarTy.Usize.numBits := by
  cases System.Platform.numBits_eq with
  | inl h => rw [UScalarTy.numBits, h]; omega
  | inr h => rw [UScalarTy.numBits, h]; omega

private theorem rbind_ok {α β : Type} (x : α) (f : α → Aeneas.Std.Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

private theorem rbind_lift {α β : Type} (x : α) (f : α → Aeneas.Std.Result β) :
    (lift x >>= f) = f x := bind_lift x f


private theorem listN_fromList_toList {α : Type} (xs : List α) :
    (Data.ListN.ListN.fromList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

private theorem usize_shr_val (x : Usize) (k : U32) (hk : k.val < 32) :
    (Usize.wrapping_shr x k).val = x.val >>> k.val := by
  have hmod : k.val % UScalarTy.Usize.numBits = k.val := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; omega
    | inr h => rw [UScalarTy.numBits, h]; omega
  change (x.bv >>> (k.val % UScalarTy.Usize.numBits)).toNat = x.val >>> k.val
  rw [hmod, BitVec.toNat_ushiftRight]; rfl

private theorem usize_shl_val (x : Usize) (k : U32) (hk : k.val < 32) (hbd : x.val <<< k.val < 100000) :
    (Usize.wrapping_shl x k).val = x.val <<< k.val := by
  have hmod : k.val % UScalarTy.Usize.numBits = k.val := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; omega
    | inr h => rw [UScalarTy.numBits, h]; omega
  have hpow : 100000 < 2 ^ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> simp_all
  change (x.bv <<< (k.val % UScalarTy.Usize.numBits)).toNat = x.val <<< k.val
  rw [hmod, BitVec.toNat_shiftLeft]
  have hxv : x.bv.toNat = x.val := rfl
  rw [hxv, Nat.mod_eq_of_lt (show x.val <<< k.val < 2 ^ System.Platform.numBits by omega)]

private theorem array_index_get {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

private theorem array_update_set {T : Type} {n : Usize} (a : Array T n) (i : Usize) (v : T)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = Result.ok a' ∧ a'.val = a.val.set i.val v := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Aeneas.Std.Array.set a i v, ?_, by simp⟩
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hlen]

private theorem usize_and_val (x y : Usize) : (x &&& y).val = x.val &&& y.val :=
  BitVec.toNat_and x.bv y.bv

private theorem usize_or_val (x y : Usize) : (x ||| y).val = x.val ||| y.val :=
  BitVec.toNat_or x.bv y.bv


def zeroBlk : Block := Array.repeat 32#usize 0#u8

private theorem range_next_lt (s e : Usize) (h : s.val < e.val) (he : e.val ≤ 2048) :
    ∃ s1 : Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
        Result.ok (some s, { start := s1, «end» := e }) ∧
      s1.val = s.val + 1 := by
  let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow (s.val + 1) (by omega))
  refine ⟨s1, ?_, rfl⟩
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt, bind_ok]
  simp only [↓reduceIte]
  rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : s.val < UScalar.max .Usize := by
      have h1 : (2048 : ℕ) < UScalar.max .Usize := by
        cases System.Platform.numBits_eq <;> simp_all [UScalar.max, UScalarTy.numBits]
      omega
    simp [hltmax, s1]
  rw [hfc, bind_ok]

private theorem range_next_ge (s e : Usize) (h : ¬ s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      Result.ok (none, { start := s, «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  rw [hlt, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-! ### Part 1: A4 in-body per-attempt nonce store and domain-separated leaf salts -/

/-- The canonical `StateOnlyHidingContext` constructed inside `prove_f5w24_attempt`. -/
def attemptContext (stmt_digest mask_nonce : Block) :
    aspis_core.state_only_hiding.StateOnlyHidingContext :=
  { statement_digest := stmt_digest
    mask_nonce := mask_nonce
    mask_layout_fingerprint :=
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
    layout_factor_fingerprint :=
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }

theorem fibre_count_eq : aspis_core.r0.FIBRE_COUNT = Result.ok 2097152#usize := by
  unfold aspis_core.r0.FIBRE_COUNT
  have hlt : (21#i32).toNat < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have hlt_pow : 2097152 < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; decide
    | inr h => rw [UScalarTy.numBits, h]; decide
  unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarIScalarResult UScalar.shiftLeft_IScalar UScalar.shiftLeft
  simp only [show (21#i32).val ≥ 0 by decide, ↓reduceIte, hlt, Result.ok.injEq]
  apply UScalar.val_eq_imp
  change ((1#usize).bv.shiftLeft (21#i32).toNat).toNat = (2097152#usize).val
  have hsh : ((1#usize).bv.shiftLeft (21#i32).toNat).toNat = ((1#usize).bv.toNat <<< (21#i32).toNat) % 2 ^ UScalarTy.Usize.numBits :=
    BitVec.toNat_shiftLeft
  rw [hsh, Nat.shiftLeft_eq]
  have h1 : (1#usize).bv.toNat = 1 := rfl
  have h21 : (2097152#usize).val = 2097152 := rfl
  have h21i : (21#i32).toNat = 21 := by decide
  rw [h1, h21i, one_mul, h21, Nat.mod_eq_of_lt hlt_pow]

theorem subtree_leaves_eq_256 : f5w24_prover.SUBTREE_LEAVES = Result.ok 256#usize := by
  unfold f5w24_prover.SUBTREE_LEAVES f5w24_prover.SUBTREE_BITS
  simp only [bind_lift]
  have hcast : (UScalar.cast .U32 8#usize).val = 8 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
  have hlt : (UScalar.cast .U32 8#usize).val < UScalarTy.Usize.numBits := by
    rw [hcast]; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  change (UScalar.shiftLeft 1#usize (UScalar.cast .U32 8#usize)) = Result.ok 256#usize
  unfold UScalar.shiftLeft
  simp only [hlt, ↓reduceIte, Result.ok.injEq]
  apply UScalar.val_eq_imp
  change ((1#usize).bv <<< (UScalar.cast .U32 8#usize).val).toNat = (256#usize).val
  rw [hcast, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h1 : (1#usize).bv.toNat = 1 := rfl
  have h256 : (256#usize).val = 256 := rfl
  have hlt_pow : 256 < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; decide
    | inr h => rw [UScalarTy.numBits, h]; decide
  rw [h1, one_mul, h256, Nat.mod_eq_of_lt hlt_pow]

def tauRowNat (j : ℕ) : ℕ :=
  ((j % 4) * 64) + (((j / 4) % 4) * 256) + (((j / 16) % 4) * 16) +
  (((j / 64) % 4) * 1) + (((j / 256) % 4) * 4)

theorem tauRowNat_lt (j : ℕ) (_hj : j < 1024) : tauRowNat j < 1024 := by
  unfold tauRowNat; omega

theorem tauRowNat_eq_swapDigits (j : Fin 1024) :
    tauRowNat j.val = (Payment.swapDigits j).val := by
  revert j; decide +kernel

private def tauValAt (k : ℕ) : ℕ :=
  match k with | 0 => 3 | 1 => 4 | 2 => 2 | 3 => 0 | _ => 1

private theorem tau_val_at (k : Fin 5) :
    (transport.TAU.val[k.val]'(by rw [transport.TAU.property]; exact k.isLt)).val = tauValAt k.val := by
  revert k; unfold transport.TAU tauValAt; decide

private theorem variant_row_s2_step (j : Usize) (hj : j.val < 1024) :
    transport.Variant.row transport.Variant.S2 j =
      Result.ok (UScalar.ofNatCore (tauRowNat j.val)
        (usize_lt_pow (tauRowNat j.val) (by have := tauRowNat_lt j.val hj; omega))) := by
  have hlt_pow := usize_lt_pow 100000 (by decide)
  have hneq_d : transport.Variant.Insts.CoreCmpPartialEqVariant.eq transport.Variant.S2 transport.Variant.D =
      Result.ok false := by
    unfold transport.Variant.Insts.CoreCmpPartialEqVariant.eq transport.Variant.read_discriminant
    simp
  have htau_len : transport.TAU.val.length = 5 := transport.TAU.property
  have hstep (d : Usize) (hd : d.val < 5) (out : Usize) (_hout : out.val < 1024) :
      ∃ out1 : Usize,
        transport.Variant.row_loop.body j { start := d, «end» := 5#usize } out =
          Result.ok (ControlFlow.cont ({ start := UScalar.ofNatCore (d.val + 1) (by omega), «end» := 5#usize }, out1)) ∧
        out1.val = out.val ||| (((j.val >>> (2 * d.val)) &&& 3) <<< (2 * tauValAt d.val)) := by
    obtain ⟨d1, hnext, hd1⟩ := range_next_lt d 5#usize hd (by decide)
    have hd1_eq : d1 = UScalar.ofNatCore (d.val + 1) (by omega) := UScalar.val_eq_imp _ _ hd1
    rw [hd1_eq] at hnext
    have hi_val : (Usize.wrapping_mul 2#usize d).val = 2 * d.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (by change 2 * d.val < _; omega)
    have hi1_val : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d)).val = 2 * d.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hi_val]; change 2 * d.val < 2 ^ 32; omega)]; exact hi_val
    have hi2_val : (Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))).val = j.val >>> (2 * d.val) := by
      rw [usize_shr_val j _ (by rw [hi1_val]; omega), hi1_val]
    have hi3_val : ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize).val =
        (j.val >>> (2 * d.val)) &&& 3 := by
      rw [usize_and_val, hi2_val]; rfl
    have hidx : Array.index_usize transport.TAU d = Result.ok (transport.TAU.val[d.val]'(by rw [htau_len]; exact hd)) :=
      array_index_get transport.TAU d hd
    let td := transport.TAU.val[d.val]'(by rw [htau_len]; exact hd)
    have htd_eq : td.val = tauValAt d.val := tau_val_at ⟨d.val, hd⟩
    have htd_lt : td.val < 5 := by
      rw [htd_eq]; unfold tauValAt
      have hdv : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 := by omega
      rcases hdv with h | h | h | h | h <;> simp [h]
    have hi5_val : (Usize.wrapping_mul 2#usize td).val = 2 * td.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (by change 2 * td.val < _; omega)
    have hi6_val : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize td)).val = 2 * td.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hi5_val]; change 2 * td.val < 2 ^ 32; omega)]; exact hi5_val
    have hbd : ((j.val >>> (2 * d.val)) &&& 3) ≤ 3 := by
      have := Nat.and_two_pow_sub_one_eq_mod (j.val >>> (2 * d.val)) 2
      change (j.val >>> (2 * d.val)) &&& 3 = (j.val >>> (2 * d.val)) % 4 at this; omega
    have hsh : ((j.val >>> (2 * d.val)) &&& 3) <<< (2 * td.val) < 1024 := by
      rw [Nat.shiftLeft_eq]
      have hp : 2 ^ (2 * td.val) ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * td.val ≤ 8)
      nlinarith
    have hi7_val : (Usize.wrapping_shl ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize)
        (UScalar.cast .U32 (Usize.wrapping_mul 2#usize td))).val =
        ((j.val >>> (2 * d.val)) &&& 3) <<< (2 * td.val) := by
      have hsh_lt : ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize).val <<<
          (UScalar.cast .U32 (Usize.wrapping_mul 2#usize td)).val < 100000 := by
        rw [hi3_val, hi6_val]; omega
      rw [usize_shl_val _ _ (by rw [hi6_val]; omega) hsh_lt, hi3_val, hi6_val]
    refine ⟨out ||| Usize.wrapping_shl ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize)
        (UScalar.cast .U32 (Usize.wrapping_mul 2#usize td)), ?_, ?_⟩
    · unfold transport.Variant.row_loop.body
      rw [hnext, bind_ok]
      change (do
        let i ← lift (Usize.wrapping_mul 2#usize d)
        let i1 ← lift (UScalar.cast .U32 i)
        let i2 ← lift (Usize.wrapping_shr j i1)
        let i3 ← lift (i2 &&& 3#usize)
        let i4 ← Array.index_usize transport.TAU d
        let i5 ← lift (Usize.wrapping_mul 2#usize i4)
        let i6 ← lift (UScalar.cast .U32 i5)
        let i7 ← lift (Usize.wrapping_shl i3 i6)
        let out' ← lift (out ||| i7)
        Result.ok (ControlFlow.cont (({ start := UScalar.ofNatCore (d.val + 1) (by omega), «end» := 5#usize } : core.ops.range.Range Usize), out'))) = _
      rw [rbind_lift, rbind_lift, rbind_lift, rbind_lift, hidx, rbind_ok, rbind_lift, rbind_lift, rbind_lift, rbind_lift]
    · rw [usize_or_val, hi7_val, htd_eq]
  obtain ⟨o1, hs0, ho1⟩ := hstep 0#usize (by decide) 0#usize (by decide)
  change o1.val = 0 ||| ((j.val >>> 0 &&& 3) <<< 6) at ho1
  have ho1_lt : o1.val < 2 ^ 10 := by
    rw [ho1, Nat.zero_or, Nat.shiftRight_zero, Nat.shiftLeft_eq]
    have : j.val &&& 3 ≤ 3 := by
      change j.val &&& (2 ^ 2 - 1) ≤ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    omega
  obtain ⟨o2, hs1, ho2⟩ := hstep 1#usize (by decide) o1 ho1_lt
  change o2.val = o1.val ||| ((j.val >>> 2 &&& 3) <<< 8) at ho2
  have ho2_lt : o2.val < 2 ^ 10 := by
    rw [ho2]
    have h2 : ((j.val >>> 2 &&& 3) <<< 8) < 2 ^ 10 := by
      rw [Nat.shiftLeft_eq]
      have : (j.val >>> 2) &&& 3 ≤ 3 := by
        change (j.val >>> 2) &&& (2 ^ 2 - 1) ≤ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      omega
    exact Nat.or_lt_two_pow ho1_lt h2
  obtain ⟨o3, hs2, ho3⟩ := hstep 2#usize (by decide) o2 ho2_lt
  change o3.val = o2.val ||| ((j.val >>> 4 &&& 3) <<< 4) at ho3
  have ho3_lt : o3.val < 2 ^ 10 := by
    rw [ho3]
    have h3 : ((j.val >>> 4 &&& 3) <<< 4) < 2 ^ 10 := by
      rw [Nat.shiftLeft_eq]
      have : (j.val >>> 4) &&& 3 ≤ 3 := by
        change (j.val >>> 4) &&& (2 ^ 2 - 1) ≤ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      omega
    exact Nat.or_lt_two_pow ho2_lt h3
  obtain ⟨o4, hs3, ho4⟩ := hstep 3#usize (by decide) o3 ho3_lt
  change o4.val = o3.val ||| ((j.val >>> 6 &&& 3) <<< 0) at ho4
  have ho4_lt : o4.val < 2 ^ 10 := by
    rw [ho4]
    have h4 : ((j.val >>> 6 &&& 3) <<< 0) < 2 ^ 10 := by
      rw [Nat.shiftLeft_eq]
      have : (j.val >>> 6) &&& 3 ≤ 3 := by
        change (j.val >>> 6) &&& (2 ^ 2 - 1) ≤ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      omega
    exact Nat.or_lt_two_pow ho3_lt h4
  obtain ⟨o5, hs4, ho5⟩ := hstep 4#usize (by decide) o4 ho4_lt
  change o5.val = o4.val ||| ((j.val >>> 8 &&& 3) <<< 2) at ho5
  have hdone : transport.Variant.row_loop.body j { start := 5#usize, «end» := 5#usize } o5 =
      Result.ok (ControlFlow.done o5) := by
    unfold transport.Variant.row_loop.body; rw [range_next_ge 5#usize 5#usize (by decide), bind_ok]; rfl
  have hrun5 : transport.Variant.row_loop { start := 5#usize, «end» := 5#usize } j o5 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hdone, bind_ok]
  have hrun4 : transport.Variant.row_loop { start := 4#usize, «end» := 5#usize } j o4 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs4, bind_ok]; exact hrun5
  have hrun3 : transport.Variant.row_loop { start := 3#usize, «end» := 5#usize } j o3 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs3, bind_ok]; exact hrun4
  have hrun2 : transport.Variant.row_loop { start := 2#usize, «end» := 5#usize } j o2 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs2, bind_ok]; exact hrun3
  have hrun1 : transport.Variant.row_loop { start := 1#usize, «end» := 5#usize } j o1 = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs1, bind_ok]; exact hrun2
  have hloop_eq : transport.Variant.row_loop { start := 0#usize, «end» := 5#usize } j 0#usize = Result.ok o5 := by
    unfold transport.Variant.row_loop; rw [loop]; dsimp only; rw [hs0, bind_ok]; exact hrun1
  have ho5_eq : o5.val = tauRowNat j.val := by
    rw [ho5, ho4, ho3, ho2, ho1]
    have hfn : ∀ n : Fin 1024,
        ((((0 ||| ((n.val >>> 0 &&& 3) <<< 6)) ||| ((n.val >>> 2 &&& 3) <<< 8)) |||
          ((n.val >>> 4 &&& 3) <<< 4)) ||| ((n.val >>> 6 &&& 3) <<< 0)) |||
          ((n.val >>> 8 &&& 3) <<< 2) = tauRowNat n.val := by decide +kernel
    exact hfn ⟨j.val, hj⟩
  unfold transport.Variant.row
  rw [hneq_d, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, hloop_eq, Result.ok.injEq]
  exact UScalar.val_eq_imp _ _ ho5_eq

theorem variant_row_s2_refines (j : Fin 1024) :
    transport.Variant.row transport.Variant.S2
      (UScalar.ofNatCore j.val (usize_lt_pow j.val (by have := j.isLt; omega))) =
      Result.ok (UScalar.ofNatCore (Payment.swapDigits j).val
        (usize_lt_pow (Payment.swapDigits j).val (by have := (Payment.swapDigits j).isLt; omega))) := by
  have hj_u : (UScalar.ofNatCore j.val (usize_lt_pow j.val (by have := j.isLt; omega)) : Usize).val < 1024 := j.isLt
  rw [variant_row_s2_step _ hj_u, Result.ok.injEq]
  exact UScalar.val_eq_imp _ _ (tauRowNat_eq_swapDigits j)


end
end V2.ProverRefine3
