import CompilerRowCarryLate30
import AspisHonestWalletW11
import R1AppendPath
import G37Poseidon
import G37PublicWire

/-! G37 Part 4: Append-loop and late-append projection from `late_append` to:
- `snapshot.next_pair_index.val < 2^20` (piece iii)
- `WalletW11.NonCarry pub` (piece iv)
- `AppendPath.pathPrefix` root and carry-frontier equalities (`SpendRelation.AppendBinding`)
- `CanonTransitionBytes` for `G37PublicWire`.
32-bit unconditional (discharges `I1.PlatformWord64` with `platformWord_holds`). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AspisRefine.G37
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.incremental_merkle
open AspisV8R15.ExactTowerBase
open R0P AspisR1 AspisRefine.Semantic AspisRefine.WalletW11

/-! ### Bitwise lemmas connecting `I2.bit30`, `I2.Stop30`, `digestCarry`, and `n + 1` -/

theorem shift_and_one_eq_bit30 (n j : Nat) : (n >>> j) &&& 1 = I2.bit30 n j := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  rfl

theorem digestTrailingOnes_spec (m n : Nat) :
    let t := digestTrailingOnes m n
    t ≤ m ∧ (∀ j < t, I2.bit30 n j = 1) ∧ (t < m → I2.bit30 n t = 0) := by
  induction m generalizing n with
  | zero =>
    exact ⟨le_refl _, fun j hj => by simp [digestTrailingOnes] at hj, fun h => by simp [digestTrailingOnes] at h⟩
  | succ m ih =>
    unfold digestTrailingOnes
    by_cases h0 : (n &&& 1) = 0
    · simp only [h0, ↓reduceIte]
      refine ⟨Nat.zero_le _, fun j hj => by omega, fun _ => ?_⟩
      simpa [I2.bit30, Nat.and_one_is_mod] using h0
    · simp only [h0, ↓reduceIte]
      have hbit0 : n % 2 = 1 := by have := Nat.and_one_is_mod n; omega
      obtain ⟨hle, hall, hstop⟩ := ih (n >>> 1)
      refine ⟨by omega, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simpa [I2.bit30] using hbit0
        | succ j' =>
          have h1 := hall j' (by omega)
          unfold I2.bit30 at h1 ⊢
          rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul] at h1
          simpa [pow_succ', Nat.mul_comm] using h1
      · intro hlt
        have h1 := hstop (by omega)
        unfold I2.bit30 at h1 ⊢
        rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul] at h1
        rw [Nat.shiftRight_eq_div_pow, pow_one, pow_add, pow_one]
        simpa [Nat.mul_comm] using h1

theorem stop30_eq_digestCarry (n t : Nat) (h : I2.Stop30 n 0 t) :
    t = digestCarry n := by
  obtain ⟨hle, hall, hstop⟩ := digestTrailingOnes_spec 20 n
  have hS : I2.Stop30 n 0 (digestCarry n) := by
    refine ⟨Nat.zero_le _, hle, fun j _ hj => hall j hj, ?_⟩
    by_cases h20 : digestCarry n = 20
    · exact Or.inl h20
    · exact Or.inr (hstop (by unfold digestCarry at h20; omega))
  exact I2.stop_unique30 h hS

private theorem mod_pow_eq_sub_one (n t : Nat) (hall : ∀ j < t, I2.bit30 n j = 1) :
    n % 2 ^ t = 2 ^ t - 1 := by
  induction t with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hk1 := ih (fun j hj => hall j (by omega))
    have hbk := hall k (by omega)
    unfold I2.bit30 at hbk
    have hmod2 : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := Nat.mod_mul
    rw [pow_succ, hmod2, hbk, hk1]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem bit30_succ_at_carry (n : Nat) (h : digestCarry n < 20) :
    I2.bit30 (n + 1) (digestCarry n) = 1 := by
  obtain ⟨_, hall, hstop⟩ := digestTrailingOnes_spec 20 n
  have hmod := mod_pow_eq_sub_one n (digestCarry n) hall
  have hdiv : (n + 1) / 2 ^ digestCarry n = n / 2 ^ digestCarry n + 1 := by
    have h1 : n = 2 ^ digestCarry n * (n / 2 ^ digestCarry n) + (2 ^ digestCarry n - 1) := by
      rw [← hmod]; exact (Nat.div_add_mod n (2 ^ digestCarry n)).symm
    have hp : 1 ≤ 2 ^ digestCarry n := Nat.one_le_two_pow
    have h2 : n + 1 = 2 ^ digestCarry n * (n / 2 ^ digestCarry n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h2, Nat.mul_div_right _ (Nat.two_pow_pos _)]
  have ht0 : I2.bit30 n (digestCarry n) = 0 := hstop h
  unfold I2.bit30 at ht0 ⊢
  rw [hdiv]
  omega

theorem bit30_succ_above_carry (n l : Nat) (hlt : digestCarry n < l) (hl20 : l < 20) :
    I2.bit30 (n + 1) l = I2.bit30 n l := by
  obtain ⟨_, _, hstop⟩ := digestTrailingOnes_spec 20 n
  have ht0 : I2.bit30 n (digestCarry n) = 0 := hstop (by unfold digestCarry at hlt; omega)
  unfold I2.bit30 at ht0 ⊢
  have hdivl : (n + 1) / 2 ^ l = n / 2 ^ l := by
    have h1 : n % 2 ^ l + 1 < 2 ^ l := by
      by_contra hge
      have hmod_lt := Nat.mod_lt n (Nat.two_pow_pos l)
      have heq : n % 2 ^ l = 2 ^ l - 1 := by omega
      set t := digestCarry n
      have h2 : 2 ^ l = 2 ^ t * 2 ^ (l - t) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h3 : n = 2 ^ l * (n / 2 ^ l) + (2 ^ l - 1) := by
        rw [← heq]; exact (Nat.div_add_mod n (2 ^ l)).symm
      have hp1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have hp2 : 2 ≤ 2 ^ (l - t) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (l - t) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : n = 2 ^ t * (2 ^ (l - t) * (n / 2 ^ l) + (2 ^ (l - t) - 1)) + (2 ^ t - 1) := by
        have hsub : 2 ^ t * (2 ^ (l - t) - 1) + (2 ^ t - 1) = 2 ^ t * 2 ^ (l - t) - 1 := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : 2 ^ t ≤ 2 ^ t * 2 ^ (l - t) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hdist : 2 ^ t * (2 ^ (l - t) * (n / 2 ^ l) + (2 ^ (l - t) - 1)) =
            2 ^ t * 2 ^ (l - t) * (n / 2 ^ l) + 2 ^ t * (2 ^ (l - t) - 1) := by
          rw [Nat.mul_add, ← Nat.mul_assoc]
        calc n = 2 ^ l * (n / 2 ^ l) + (2 ^ l - 1) := h3
          _ = 2 ^ t * 2 ^ (l - t) * (n / 2 ^ l) + (2 ^ t * 2 ^ (l - t) - 1) := by rw [h2]
          _ = 2 ^ t * 2 ^ (l - t) * (n / 2 ^ l) + (2 ^ t * (2 ^ (l - t) - 1) + (2 ^ t - 1)) := by rw [← hsub]
          _ = 2 ^ t * (2 ^ (l - t) * (n / 2 ^ l) + (2 ^ (l - t) - 1)) + (2 ^ t - 1) := by rw [hdist, Nat.add_assoc]
      have h4 : n / 2 ^ t = 2 ^ (l - t) * (n / 2 ^ l) + (2 ^ (l - t) - 1) := by
        conv_lhs => rw [hmul]
        rw [Nat.mul_add_div (Nat.two_pow_pos t),
          Nat.div_eq_of_lt (show 2 ^ t - 1 < 2 ^ t by omega), Nat.add_zero]
      have heven : 2 ∣ 2 ^ (l - t) := dvd_pow_self 2 (by omega)
      obtain ⟨k, hk⟩ := heven
      rw [h4, hk, Nat.mul_assoc] at ht0
      have hk1 : 1 ≤ k := by omega
      have hodd : (2 * (k * (n / 2 ^ l)) + (2 * k - 1)) % 2 = 1 := by
        have : 2 * (k * (n / 2 ^ l)) + (2 * k - 1) = 2 * (k * (n / 2 ^ l) + k - 1) + 1 := by
          have : 1 ≤ k * (n / 2 ^ l) + k := by omega
          omega
        rw [this]; omega
      omega
    have hsplit : n + 1 = 2 ^ l * (n / 2 ^ l) + (n % 2 ^ l + 1) := by
      have := Nat.div_add_mod n (2 ^ l); omega
    rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos l), Nat.div_eq_of_lt h1, Nat.add_zero]
  rw [hdivl]

/-! ### `PartialEqArray.eq` for `M31` (`U32`) digests -/

theorem array8_eq_m31_iff (a b : Array aspis_core.field.M31 8#usize) (res : Bool)
    (h : core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = ok res) :
    res = true ↔ a = b := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    a.to_slice b.to_slice (by
      intro x y
      simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, core.cmp.PartialEq.ne.default])
  have heq : core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      core.slice.cmp.PartialEqSlice.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Array.to_slice, Slice.length]
  rw [← heq] at hs
  have hiff : res = true ↔ a.to_slice = b.to_slice := by simpa [h] using hs
  rw [hiff]
  constructor
  · intro hts
    apply Aeneas.Std.Array.ext
    simpa [Array.to_slice] using congrArg Slice.val hts
  · intro hab; subst hab; rfl

/-! ### `validate_with_empty_roots` facts -/

private theorem validate_loop_facts (idx : U64)
    (fr : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (lvl : Usize) (hlvl : lvl.val ≤ 20)
    (h : IncrementalMerkleTreeV1.validate_with_empty_roots_loop idx fr empty true lvl = ok true) :
    ∀ j, lvl.val ≤ j → j < 20 → I2.bit30 idx.val j = 0 → fr[j]! = empty[j]! := by
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots_loop at h
  rw [loop.eq_1] at h
  dsimp only at h
  obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body at hbody
  simp only [I2.POOL_DEPTH_val30] at hbody
  by_cases hlt : lvl < 20#usize
  · have hl20 : lvl.val < 20 := by simpa using hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at hbody
    obtain ⟨c1, hc1, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hcf : cf = .cont (c1, Usize.wrapping_add lvl 1#usize) := (Result.ok_injective hbody).symm
    subst hcf
    dsimp only at h
    have hcast := I2.usize_cast_u32_30 platformWord_holds lvl (by omega)
    have hbv : (U64.wrapping_shr idx (UScalar.cast .U32 lvl) &&& 1#u64).val = I2.bit30 idx.val lvl.val := by
      rw [I2.u64_bit_val30 _ _ (by rw [hcast]; omega), hcast]
    have hinc : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 := by
      exact I2.usize_succ30 platformWord_holds lvl (by omega)
    cases c1
    · rw [loop.eq_1] at h
      dsimp only at h
      obtain ⟨cf', hbody', h'⟩ := I1.bind_returns _ _ _ h
      unfold IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body at hbody'
      simp only [I2.POOL_DEPTH_val30] at hbody'
      split at hbody'
      · split at hbody'
        · cases (by assumption : false = true)
        · have hcf' : cf' = .done false := (Result.ok_injective hbody').symm
          subst hcf'; dsimp only at h'; cases Result.ok_injective h'
      · have hcf' : cf' = .done false := (Result.ok_injective hbody').symm
        subst hcf'; dsimp only at h'; cases Result.ok_injective h'
    · have hrec_call : IncrementalMerkleTreeV1.validate_with_empty_roots_loop idx fr empty true
          (Usize.wrapping_add lvl 1#usize) = ok true := h
      have ih := validate_loop_facts idx fr empty (Usize.wrapping_add lvl 1#usize) (by omega) hrec_call
      intro j hj1 hj2 hbit0
      by_cases hjl : j = lvl.val
      · subst hjl
        have hne0 : ¬ ((U64.wrapping_shr idx (UScalar.cast .U32 lvl) &&& 1#u64) != 0#u64) = true := by
          simp only [bne_iff_ne, ne_eq, not_not]
          apply UScalar.eq_of_val_eq
          rw [hbv, hbit0]; rfl
        rw [if_neg hne0] at hc1
        have ha1 : Array.index_usize fr lvl = ok (fr[lvl.val]!) := by
          unfold Array.index_usize; simp [fr.property, hl20, Array.getElem!_Nat_eq]
        have ha2 : Array.index_usize empty lvl = ok (empty[lvl.val]!) := by
          unfold Array.index_usize; simp [empty.property, show lvl.val < 21 by omega, Array.getElem!_Nat_eq]
        rw [ha1, bind_ok, ha2, bind_ok] at hc1
        exact (array8_eq_m31_iff _ _ true hc1).mp rfl
      · exact ih j (by omega) hj2 hbit0
  · have hl20 : lvl.val = 20 := by
      have : ¬ lvl.val < 20 := by simpa using hlt
      omega
    intro j hj1 hj2 _
    omega
termination_by 20 - lvl.val
decreasing_by all_goals (try simp only [hinc]); omega

theorem pool_leaf_capacity_val : POOL_V1_LEAF_CAPACITY = ok 1048576#u64 := by
  unfold POOL_V1_LEAF_CAPACITY
  rw [I2.POOL_DEPTH_val30]
  change UScalar.shiftLeft 1#u64 (20#usize).val = ok 1048576#u64
  unfold UScalar.shiftLeft
  have h20 : (20#usize).val < UScalarTy.U64.numBits := by decide
  simp only [h20, ↓reduceIte]
  rfl

theorem validate_with_empty_roots_facts (tree : IncrementalMerkleTreeV1)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (h : IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = ok (.Ok ())) :
    tree.next_leaf_index.val ≤ 2 ^ 20 ∧
    ∀ j < 20, I2.bit30 tree.next_leaf_index.val j = 0 → tree.frontier[j]! = empty[j]! := by
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots at h
  rw [pool_leaf_capacity_val, bind_ok] at h
  split at h
  · cases Result.ok_injective h
  · rename_i hle
    obtain ⟨canonical, hcan, h⟩ := I1.bind_returns _ _ _ h
    cases canonical
    · cases Result.ok_injective h
    · refine ⟨?_, fun j hj hbit => validate_loop_facts _ _ _ 0#usize (by decide) hcan j (by simp) hj hbit⟩
      change ¬ tree.next_leaf_index.val > 1048576 at hle
      omega

/-! ### `append_one_core_v1_loop` full frontier + carry invariant -/

private abbrev Digest8 := Array aspis_core.field.M31 8#usize
private abbrev Frontier20 := Array Digest8 20#usize
private abbrev Empty21 := Array Digest8 21#usize

private theorem append_loop_full_inv
    (idx : U64) (empty : Empty21) (fr0 : Frontier20)
    (pub : R0P.Public M31Exact) (leaf : R0P.Digest M31Exact)
    (hpub_idx : pub.nextPairIndex = idx.val)
    (hpub_fr : ∀ lvl : Fin 20, pub.snapshotFrontier lvl = absDigestPA (fr0[lvl.val]!))
    (hempty : ∀ j (hj : j < 20), absDigestPA (empty[j]!) = AppendNode.frozenEmpty ⟨j, by omega⟩)
    (lvl : Usize) (hlvl : lvl.val ≤ 20)
    (fr fr' : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (car car' : Array aspis_core.field.M31 8#usize) (l' : Usize)
    (hfr_lo : ∀ j < lvl.val, fr[j]! = empty[j]!)
    (hfr_hi : ∀ j, lvl.val ≤ j → j < 20 → fr[j]! = fr0[j]!)
    (hbits : ∀ j < lvl.val, I2.bit30 idx.val j = 1)
    (hcar_canon : ∀ k < 8, (car[k]!).val < I2.pM25)
    (hcar_abs : absDigestPA car = AppendPath.pathPrefix pub leaf lvl.val)
    (h : append_one_core_v1_loop idx empty fr car lvl = ok (fr', car', l')) :
    I2.Stop30 idx.val 0 l'.val ∧
    (∀ j < l'.val, fr'[j]! = empty[j]!) ∧
    (∀ j, l'.val ≤ j → j < 20 → fr'[j]! = fr0[j]!) ∧
    (∀ k < 8, (car'[k]!).val < I2.pM25) ∧
    absDigestPA car' = AppendPath.pathPrefix pub leaf l'.val := by
  unfold append_one_core_v1_loop at h
  rw [loop.eq_1] at h
  dsimp only at h
  obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
  unfold append_one_core_v1_loop.body at hbody
  simp only [I2.POOL_DEPTH_val30] at hbody
  by_cases hlt : lvl < 20#usize
  · have hl20 : lvl.val < 20 := by simpa using hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at hbody
    have hcast := I2.usize_cast_u32_30 platformWord_holds lvl (by omega)
    have hbv : (U64.wrapping_shr idx (UScalar.cast .U32 lvl) &&& 1#u64).val = I2.bit30 idx.val lvl.val := by
      rw [I2.u64_bit_val30 _ _ (by rw [hcast]; omega), hcast]
    by_cases hb1 : I2.bit30 idx.val lvl.val = 1
    · have hcond : (U64.wrapping_shr idx (UScalar.cast .U32 lvl) &&& 1#u64) = 1#u64 := by
        apply UScalar.eq_of_val_eq; rw [hbv, hb1]; rfl
      rw [if_pos hcond] at hbody
      have ha : Array.index_usize fr lvl = ok (fr[lvl.val]!) := by
        unfold Array.index_usize; simp [fr.property, hl20, Array.getElem!_Nat_eq]
      rw [ha, bind_ok] at hbody
      obtain ⟨car1, hpar, hbody⟩ := I1.bind_returns _ _ _ hbody
      have ha1 : Array.index_usize empty lvl = ok (empty[lvl.val]!) := by
        unfold Array.index_usize; simp [empty.property, show lvl.val < 21 by omega, Array.getElem!_Nat_eq]
      rw [ha1, bind_ok] at hbody
      obtain ⟨fr1, hupd, hbody⟩ := I1.bind_returns _ _ _ hbody
      have hcf : cf = .cont (fr1, car1, Usize.wrapping_add lvl 1#usize) := (Result.ok_injective hbody).symm
      subst hcf
      dsimp only at h
      have hinc : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 :=
        I2.usize_succ30 platformWord_holds lvl (by omega)
      have hcar1_canon : ∀ k < 8, (car1[k]!).val < I2.pM25 := by
        obtain ⟨D, hD, hvals⟩ := I2.tree_parent_ok29 platformWord_holds (fr[lvl.val]!) car (hcar_canon 7 (by omega))
        have heq : car1 = D := Result.ok_injective (hpar.symm.trans hD)
        subst heq
        exact fun k hk => (hvals k hk).2
      have hcar1_abs : absDigestPA car1 = AppendPath.pathPrefix pub leaf (lvl.val + 1) := by
        rw [tree_parent_eq_nodeCompress _ _ _ (hcar_canon 7 (by omega)) hpar,
          hfr_hi lvl.val (le_refl _) hl20, hcar_abs]
        have hnz : ¬ digestBitZero pub ⟨lvl.val, hl20⟩ := by
          unfold digestBitZero
          rw [hpub_idx, shift_and_one_eq_bit30, hb1]
          omega
        simp only [AppendPath.pathPrefix, hl20, ↓reduceDIte, AppendPath.step, if_neg hnz, hpub_fr]
      have hfr1_eq : ∀ j < 20, fr1[j]! = if j = lvl.val then empty[lvl.val]! else fr[j]! := by
        intro j hj
        unfold Array.update at hupd
        split at hupd
        · simp at hupd
        · have hfr1v : fr1.val = fr.val.set lvl.val (empty[lvl.val]!) := by
            have := Result.ok_injective hupd
            rw [← this]; simp
          simp only [Array.getElem!_Nat_eq, hfr1v]
          by_cases hjl : j = lvl.val
          · subst hjl; simp [fr.property, hl20]
          · rw [if_neg hjl]
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjl)]
      have ih := append_loop_full_inv idx empty fr0 pub leaf hpub_idx hpub_fr hempty
        (Usize.wrapping_add lvl 1#usize) (by omega) fr1 fr' car1 car' l'
        (fun j hj => by
          rw [hfr1_eq j (by omega)]
          by_cases hjl : j = lvl.val
          · subst hjl; simp
          · simp only [hjl, ↓reduceIte]; exact hfr_lo j (by omega))
        (fun j hj1 hj2 => by
          rw [hfr1_eq j hj2, if_neg (by omega)]
          exact hfr_hi j (by omega) hj2)
        (fun j hj => by
          by_cases hjl : j = lvl.val
          · subst hjl; exact hb1
          · exact hbits j (by omega))
        hcar1_canon (by rw [hinc]; exact hcar1_abs) h
      exact ih
    · have hb0 : I2.bit30 idx.val lvl.val = 0 := by
        unfold I2.bit30 at hb1 ⊢; omega
      have hcond : ¬ (U64.wrapping_shr idx (UScalar.cast .U32 lvl) &&& 1#u64) = 1#u64 := by
        intro heq
        have := congrArg UScalar.val heq
        rw [hbv, hb0] at this; exact absurd this (by decide)
      rw [if_neg hcond] at hbody
      have hcf : cf = .done (fr, car, lvl) := (Result.ok_injective hbody).symm
      subst hcf
      dsimp only at h
      have heq := Result.ok_injective h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨⟨Nat.zero_le _, hlvl, fun j _ hj => hbits j hj, Or.inr hb0⟩,
        hfr_lo, hfr_hi, hcar_canon, hcar_abs⟩
  · have hl20 : lvl.val = 20 := by
      have : 20 ≤ lvl.val := by simpa using hlt
      omega
    simp only [hlt, ↓reduceIte] at hbody
    have hcf : cf = .done (fr, car, lvl) := (Result.ok_injective hbody).symm
    subst hcf
    dsimp only at h
    have heq := Result.ok_injective h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨⟨Nat.zero_le _, hlvl, fun j _ hj => hbits j hj, Or.inl hl20⟩,
      hfr_lo, hfr_hi, hcar_canon, hcar_abs⟩
termination_by 20 - lvl.val
decreasing_by all_goals (try simp only [hinc]); omega

/-! ### `reconstruct_nonfull_root_from_level_loop` invariant -/

private theorem reconstruct_loop_facts
    (idx : U64) (hidx_lt : idx.val < 2 ^ 20) (hc_lt : digestCarry idx.val < 20)
    (fr1 : Frontier20) (empty : Empty21)
    (pub : R0P.Public M31Exact) (leaf : R0P.Digest M31Exact)
    (hpub_idx : pub.nextPairIndex = idx.val)
    (hpub_fr : ∀ lvl : Fin 20, pub.snapshotFrontier lvl = absDigestPA (fr1[lvl.val]!) ∨ lvl.val ≤ digestCarry idx.val)
    (hfr_carry : ∀ hc : digestCarry idx.val < 20,
      absDigestPA (fr1[digestCarry idx.val]!) = AppendPath.pathPrefix pub leaf (digestCarry idx.val))
    (hempty_canon : ∀ j < 20, ∀ k < 8, ((empty[j]!)[k]!).val < I2.pM25)
    (hempty_abs : ∀ j (hj : j < 20), absDigestPA (empty[j]!) = AppendNode.frozenEmpty ⟨j, by omega⟩)
    (lvl : Usize) (hlvl_lo : digestCarry idx.val ≤ lvl.val) (hlvl_hi : lvl.val ≤ 20)
    (node node' : Array aspis_core.field.M31 8#usize)
    (hnode_canon : ∀ k < 8, (node[k]!).val < I2.pM25)
    (hnode_abs : lvl.val = digestCarry idx.val → absDigestPA node = AppendNode.frozenEmpty ⟨lvl.val, by omega⟩)
    (hnode_pref : digestCarry idx.val < lvl.val → absDigestPA node = AppendPath.pathPrefix pub leaf lvl.val)
    (h : IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
      { start := lvl, «end» := 20#usize } (U64.wrapping_add idx 1#u64) fr1 empty node = ok node') :
    (∀ k < 8, (node'[k]!).val < I2.pM25) ∧
    absDigestPA node' = AppendPath.pathPrefix pub leaf 20 := by
  unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop at h
  rw [loop.eq_1] at h
  dsimp only at h
  obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
  unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body at hbody
  have hsucc_val : (U64.wrapping_add idx 1#u64).val = idx.val + 1 := by
    rw [U64.wrapping_add_val_eq]
    have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [UScalar.size_def]
    have h1 : (1#u64).val = 1 := rfl
    rw [h1, hsz]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hlt : lvl < 20#usize
  · have hl20 : lvl.val < 20 := by simpa using hlt
    have hinc : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 :=
      I2.usize_succ30 platformWord_holds lvl (by omega)
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
        { start := lvl, «end» := 20#usize } =
        ok (some lvl, { start := Usize.wrapping_add lvl 1#usize, «end» := 20#usize }) := by
      obtain ⟨o, iter1, hn⟩ := I2.range_next_ex29 platformWord_holds 20 (by omega)
        { start := lvl, «end» := 20#usize } (by rfl) (by simp; omega)
      cases o with
      | none =>
        have hge := I2.range_none29 platformWord_holds 20 (by omega)
          { start := lvl, «end» := 20#usize } iter1 (by rfl) (by simp; omega) hn
        simp at hge; omega
      | some idx' =>
        obtain ⟨hl', hst', hend', _⟩ := I2.range_some29 platformWord_holds 20 (by omega)
          { start := lvl, «end» := 20#usize } iter1 idx' (by rfl) (by simp; omega) hn
        have hidx_eq : idx' = lvl := hl'
        have hiter1 : iter1 = { start := Usize.wrapping_add lvl 1#usize, «end» := 20#usize } := by
          cases iter1 with
          | mk s e =>
            simp only [core.ops.range.Range.mk.injEq] at hst' hend' ⊢
            exact ⟨UScalar.eq_of_val_eq (by omega), hend'⟩
        rw [hn, hidx_eq, hiter1]
    rw [hnext, bind_ok] at hbody
    obtain ⟨i1, hi1, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨i2, hi2, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨i3, hi3, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hi1' : i1 = UScalar.cast .U32 lvl := (Result.ok_injective hi1).symm
    have hi2' : i2 = U64.wrapping_shr (U64.wrapping_add idx 1#u64) i1 := (Result.ok_injective hi2).symm
    have hi3' : i3 = (i2 &&& 1#u64) := (Result.ok_injective hi3).symm
    subst hi1' hi2' hi3'
    have hcast := I2.usize_cast_u32_30 platformWord_holds lvl (by omega)
    have hbv : (U64.wrapping_shr (U64.wrapping_add idx 1#u64) (UScalar.cast .U32 lvl) &&& 1#u64).val =
        I2.bit30 (idx.val + 1) lvl.val := by
      rw [I2.u64_bit_val30 _ _ (by rw [hcast]; omega), hcast, hsucc_val]
    by_cases hb0 : I2.bit30 (idx.val + 1) lvl.val = 0
    · have hcond : (U64.wrapping_shr (U64.wrapping_add idx 1#u64) (UScalar.cast .U32 lvl) &&& 1#u64) = 0#u64 := by
        apply UScalar.eq_of_val_eq; rw [hbv, hb0]; rfl
      rw [if_pos hcond] at hbody
      have ha1 : Array.index_usize empty lvl = ok (empty[lvl.val]!) := by
        unfold Array.index_usize; simp [empty.property, show lvl.val < 21 by omega, Array.getElem!_Nat_eq]
      rw [ha1, bind_ok] at hbody
      obtain ⟨node1, hpar, hbody⟩ := I1.bind_returns _ _ _ hbody
      have hcf : cf = .cont ({ start := Usize.wrapping_add lvl 1#usize, «end» := 20#usize }, node1) :=
        (Result.ok_injective hbody).symm
      subst hcf
      dsimp only at h
      have hgt_carry : digestCarry idx.val < lvl.val := by
        by_contra hle
        have heq : lvl.val = digestCarry idx.val := by omega
        have h1 := bit30_succ_at_carry idx.val (by omega)
        rw [← heq, hb0] at h1; omega
      have hbit_orig : I2.bit30 idx.val lvl.val = 0 := by
        rw [← bit30_succ_above_carry idx.val lvl.val hgt_carry hl20, hb0]
      have hn1_canon : ∀ k < 8, (node1[k]!).val < I2.pM25 := by
        obtain ⟨D, hD, hvals⟩ := I2.tree_parent_ok29 platformWord_holds node (empty[lvl.val]!)
          (hempty_canon lvl.val hl20 7 (by omega))
        have heq : node1 = D := Result.ok_injective (hpar.symm.trans hD)
        subst heq; exact fun k hk => (hvals k hk).2
      have hn1_abs : absDigestPA node1 = AppendPath.pathPrefix pub leaf (lvl.val + 1) := by
        rw [tree_parent_eq_nodeCompress _ _ _ (hempty_canon lvl.val hl20 7 (by omega)) hpar,
          hnode_pref hgt_carry, hempty_abs lvl.val hl20]
        conv_rhs => unfold AppendPath.pathPrefix AppendPath.step
        simp only [hl20, ↓reduceDIte]
        have hz : digestBitZero pub ⟨lvl.val, hl20⟩ := by
          unfold digestBitZero; dsimp only; rw [hpub_idx, shift_and_one_eq_bit30, hbit_orig]
        rw [if_pos hz]
        have hfe : (AppendNode.frozenEmpty ⟨lvl.val, by omega⟩ : R0P.Digest M31Exact) =
            AppendNode.frozenEmpty (Fin.castSucc ⟨lvl.val, hl20⟩) :=
          congrArg AppendNode.frozenEmpty (Fin.ext rfl)
        rw [hfe]
      exact reconstruct_loop_facts idx hidx_lt hc_lt fr1 empty pub leaf hpub_idx hpub_fr hfr_carry
        hempty_canon hempty_abs (Usize.wrapping_add lvl 1#usize) (by rw [hinc]; omega) (by rw [hinc]; omega) node1 node'
        hn1_canon (fun heq => by rw [hinc] at heq; omega) (fun _ => by rw [hinc]; exact hn1_abs) h
    · have hb1 : I2.bit30 (idx.val + 1) lvl.val = 1 := by
        unfold I2.bit30 at hb0 ⊢; omega
      have hcond : ¬ (U64.wrapping_shr (U64.wrapping_add idx 1#u64) (UScalar.cast .U32 lvl) &&& 1#u64) = 0#u64 := by
        intro heq; have := congrArg UScalar.val heq; rw [hbv, hb1] at this; exact absurd this (by decide)
      rw [if_neg hcond] at hbody
      have ha1 : Array.index_usize fr1 lvl = ok (fr1[lvl.val]!) := by
        unfold Array.index_usize; simp [fr1.property, hl20, Array.getElem!_Nat_eq]
      rw [ha1, bind_ok] at hbody
      obtain ⟨node1, hpar, hbody⟩ := I1.bind_returns _ _ _ hbody
      have hcf : cf = .cont ({ start := Usize.wrapping_add lvl 1#usize, «end» := 20#usize }, node1) :=
        (Result.ok_injective hbody).symm
      subst hcf
      dsimp only at h
      have hn1_canon : ∀ k < 8, (node1[k]!).val < I2.pM25 := by
        obtain ⟨D, hD, hvals⟩ := I2.tree_parent_ok29 platformWord_holds (fr1[lvl.val]!) node
          (hnode_canon 7 (by omega))
        have heq : node1 = D := Result.ok_injective (hpar.symm.trans hD)
        subst heq; exact fun k hk => (hvals k hk).2
      have hn1_abs : absDigestPA node1 = AppendPath.pathPrefix pub leaf (lvl.val + 1) := by
        rw [tree_parent_eq_nodeCompress _ _ _ (hnode_canon 7 (by omega)) hpar]
        conv_rhs => unfold AppendPath.pathPrefix AppendPath.step
        simp only [hl20, ↓reduceDIte]
        by_cases heq_carry : lvl.val = digestCarry idx.val
        · have hz : digestBitZero pub ⟨lvl.val, hl20⟩ := by
            unfold digestBitZero; dsimp only
            rw [hpub_idx, shift_and_one_eq_bit30, heq_carry]
            exact (digestTrailingOnes_spec 20 idx.val).2.2 (by simpa [digestCarry] using hc_lt)
          rw [if_pos hz, hnode_abs heq_carry]
          have hfc := hfr_carry (by omega)
          rw [← heq_carry] at hfc
          rw [hfc]
          have hfe : (AppendNode.frozenEmpty ⟨lvl.val, by omega⟩ : R0P.Digest M31Exact) =
              AppendNode.frozenEmpty (Fin.castSucc ⟨lvl.val, hl20⟩) :=
            congrArg AppendNode.frozenEmpty (Fin.ext rfl)
          rw [hfe]
        · have hgt_carry : digestCarry idx.val < lvl.val := by omega
          have hbit_orig : I2.bit30 idx.val lvl.val = 1 := by
            rw [← bit30_succ_above_carry idx.val lvl.val hgt_carry hl20, hb1]
          have hnz : ¬ digestBitZero pub ⟨lvl.val, hl20⟩ := by
            unfold digestBitZero; dsimp only; rw [hpub_idx, shift_and_one_eq_bit30, hbit_orig]; omega
          rw [if_neg hnz, hnode_pref hgt_carry]
          rcases hpub_fr ⟨lvl.val, hl20⟩ with hfr_eq | hle_c
          · rw [hfr_eq]
          · dsimp only at hle_c; omega
      exact reconstruct_loop_facts idx hidx_lt hc_lt fr1 empty pub leaf hpub_idx hpub_fr hfr_carry
        hempty_canon hempty_abs (Usize.wrapping_add lvl 1#usize) (by rw [hinc]; omega) (by rw [hinc]; omega) node1 node'
        hn1_canon (fun heq => by rw [hinc] at heq; omega) (fun _ => by rw [hinc]; exact hn1_abs) h
  · have hl20 : lvl.val = 20 := by
      have : 20 ≤ lvl.val := by simpa using hlt
      omega
    obtain ⟨o, iter1, hn⟩ := I2.range_next_ex29 platformWord_holds 20 (by omega)
      { start := lvl, «end» := 20#usize } (by rfl) (by simp; omega)
    cases o with
    | some idx' =>
      obtain ⟨_, _, _, hlt'⟩ := I2.range_some29 platformWord_holds 20 (by omega)
        { start := lvl, «end» := 20#usize } iter1 idx' (by rfl) (by simp; omega) hn
      simp at hlt'; omega
    | none =>
      rw [hn, bind_ok] at hbody
      change ok (ControlFlow.done node) = ok cf at hbody
      have hcf : cf = .done node := (Result.ok_injective hbody).symm
      subst hcf
      dsimp only at h
      have hnd : node = node' := Result.ok_injective h
      subst hnd
      have hgt : digestCarry idx.val < lvl.val := by omega
      exact ⟨hnode_canon, by rw [← hl20]; exact hnode_pref hgt⟩
termination_by 20 - lvl.val
decreasing_by all_goals (try simp only [hinc]); omega

/-! ### Top-level `late_append` theorem -/

theorem late_append_facts
    (records : aspis_statement.pool_v1.pair_forest_copy_builder.CopyRecords)
    (snapshot : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (op : Array aspis_core.field.M31 8#usize)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (hfr_canon : ∀ i : Fin 20, ∀ x ∈ (snapshot.frontier[i.val]!).val, CanonM31 x)
    (hop_canon : ∀ k < 8, (op[k]!).val < I2.pM25)
    (h : late_append records snapshot op = ok (.Ok afterstate)) :
    snapshot.next_pair_index.val < 2 ^ 20 ∧
    CanonTransitionBytes (trLatePublic ⟨snapshot, afterstate⟩) ∧
    ∀ pub : R0P.Public M31Exact,
      pub.nextPairIndex = snapshot.next_pair_index.val →
      (∀ lvl : Fin 20, pub.snapshotFrontier lvl = absDigestPA (snapshot.frontier[lvl.val]!)) →
      pub.nextRoot = absDigestPA afterstate.next_root →
      (∀ lvl : Fin 20, pub.nextFrontier lvl = absDigestPA (afterstate.next_frontier[lvl.val]!)) →
      WalletW11.NonCarry pub ∧
      pub.nextRoot = AppendPath.pathPrefix pub (absDigestPA op) 20 ∧
      ∀ hc : digestCarry pub.nextPairIndex < 20,
        pub.nextFrontier ⟨digestCarry pub.nextPairIndex, hc⟩ =
          AppendPath.pathPrefix pub (absDigestPA op) (digestCarry pub.nextPairIndex) := by
  unfold late_append at h
  split at h; · cases Result.ok_injective h
  obtain ⟨empty, hempty, h⟩ := I1.bind_returns _ _ _ h
  have hempty_lit := I2.pair_empty_roots_literal29 platformWord_holds empty hempty
  have hempty_canon : ∀ j < 20, ∀ k < 8, ((empty[j]!)[k]!).val < I2.pM25 := by
    intro j hj k hk
    rw [hempty_lit j hj]
    exact I2.empty_table_canon29 j hj k hk
  have hempty_abs : ∀ j (hj : j < 20), absDigestPA (empty[j]!) = AppendNode.frozenEmpty ⟨j, by omega⟩ := by
    intro j hj
    rw [hempty_lit j hj]
    exact empty_table_eq_frozenEmpty ⟨j, hj⟩
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
  -- Extract from_parts_with_empty_roots
  unfold core.result.Result.map_err at hr1
  rcases r with val0 | e0
  swap
  · obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1; cases Result.ok_injective hr1
  have hval_eq : val0 = val := core.result.Result.Ok.inj (Result.ok_injective hr1)
  subst hval_eq
  unfold IncrementalMerkleTreeV1.from_parts_with_empty_roots at hr
  obtain ⟨rfp, hrfp, hr⟩ := I1.bind_returns _ _ _ hr
  rcases rfp with vim | ef
  swap; · cases Result.ok_injective hr
  unfold ValidatedIncrementalMerkleTreeV1.into_inner at hr
  simp only [bind_ok] at hr
  have hval_def : vim.inner = val0 := core.result.Result.Ok.inj (Result.ok_injective hr)
  unfold ValidatedIncrementalMerkleTreeV1.from_parts at hrfp
  obtain ⟨rv, hrv, hrfp⟩ := I1.bind_returns _ _ _ hrfp
  rcases rv with ⟨⟩ | ev
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrfp
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrfp
  have hvim : ValidatedIncrementalMerkleTreeV1.mk
      (IncrementalMerkleTreeV1.mk snapshot.next_pair_index snapshot.current_root snapshot.frontier) empty = vim :=
    core.result.Result.Ok.inj (Result.ok_injective hrfp)
  have hval_fields : val0 = IncrementalMerkleTreeV1.mk snapshot.next_pair_index snapshot.current_root snapshot.frontier := by
    rw [← hval_def, ← hvim]
  subst hval_fields
  obtain ⟨hidx_le, hsnap_zero⟩ := validate_with_empty_roots_facts _ empty hrv
  -- Extract append_one_with_empty_roots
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
  swap
  · obtain ⟨_, _, hr3⟩ := I1.bind_returns _ _ _ hr3; cases Result.ok_injective hr3
  have hval1_eq : val1' = val1 := core.result.Result.Ok.inj (Result.ok_injective hr3)
  subst hval1_eq
  rcases val1' with ⟨next, recpt⟩
  dsimp only at h
  obtain ⟨a_rec, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b_ne, _, h⟩ := I1.bind_returns _ _ _ h
  cases b_ne; swap; · cases Result.ok_injective h
  have hafter : afterstate = { next_pair_index := next.next_leaf_index, next_root := next.root, next_frontier := next.frontier } :=
    (core.result.Result.Ok.inj (Result.ok_injective h)).symm
  subst hafter
  -- Unfold append_one_with_empty_roots -> append_one_core_v1
  unfold IncrementalMerkleTreeV1.append_one_with_empty_roots at hr2
  obtain ⟨rfp2, hrfp2, hr2⟩ := I1.bind_returns _ _ _ hr2
  rcases rfp2 with vim2 | ef2
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr2
  unfold ValidatedIncrementalMerkleTreeV1.from_parts at hrfp2
  obtain ⟨rv2, _, hrfp2⟩ := I1.bind_returns _ _ _ hrfp2
  rcases rv2 with ⟨⟩ | ev2
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrfp2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrfp2
  have hvim2 : { inner := { next_leaf_index := snapshot.next_pair_index, root := snapshot.current_root, frontier := snapshot.frontier }, empty := empty } = vim2 :=
    core.result.Result.Ok.inj (Result.ok_injective hrfp2)
  subst hvim2
  obtain ⟨ra, hra, hr2⟩ := I1.bind_returns _ _ _ hr2
  rcases ra with ⟨vim3, rec3⟩ | ea
  swap
  · simp [core.result.Result.map, core.result.Result.Insts.CoreOpsTry.branch] at hr2
  unfold core.result.Result.map at hr2
  obtain ⟨⟨next', recpt'⟩, hcl, hr2⟩ := I1.bind_returns _ _ _ hr2
  have hnext_eq : next' = next := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hr2))).1
  subst hnext_eq
  simp only [IncrementalMerkleTreeV1.append_one_with_empty_roots.closure.Insts.CoreOpsFunctionFnOnceTuplePairValidatedIncrementalMerkleTreeV1AppendOneV1PairIncrementalMerkleTreeV1AppendOneV1.call_once,
    ValidatedIncrementalMerkleTreeV1.into_inner, bind_ok] at hcl
  have hvim3 : vim3.inner = next' := (Prod.mk.inj (Result.ok_injective hcl)).1
  unfold ValidatedIncrementalMerkleTreeV1.append_one at hra
  obtain ⟨rcore, hcore, hra⟩ := I1.bind_returns _ _ _ hra
  rcases rcore with ⟨inner3, rec3'⟩ | ecore
  swap; · cases Result.ok_injective hra
  have hinner3 : inner3 = next' := by
    have := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hra))).1
    rw [← hvim3, ← this]
  subst hinner3
  -- Now unfold append_one_core_v1
  unfold append_one_core_v1 at hcore
  rw [pool_leaf_capacity_val, bind_ok] at hcore
  split at hcore; · cases Result.ok_injective hcore
  rename_i hne_full
  have hidx_lt : snapshot.next_pair_index.val < 2 ^ 20 := by
    have hne' : snapshot.next_pair_index.val ≠ 1048576 := by
      intro heq; apply hne_full; exact UScalar.eq_of_val_eq heq
    have hle' : snapshot.next_pair_index.val ≤ 1048576 := hidx_le
    omega
  obtain ⟨⟨fr', car', l'⟩, hloop, hcore⟩ := I1.bind_returns _ _ _ hcore
  obtain ⟨next_leaf_index, hnext_idx, hcore⟩ := I1.bind_returns _ _ _ hcore
  have hnext_idx' : next_leaf_index = U64.wrapping_add snapshot.next_pair_index 1#u64 :=
    (Result.ok_injective hnext_idx).symm
  subst hnext_idx'
  rw [I2.POOL_DEPTH_val30] at hcore
  -- Instantiate append_loop_full_inv with a dummy pub (to get Stop30, frontier, canon)
  let dummyPub : R0P.Public M31Exact := {
    variant := .privateTransfer, anchor := fun _ => 0, nullifier := fun _ => 0,
    assetId := 0, recipient := none, change := fun _ => 0, withdrawalAmount := none,
    nextPairIndex := snapshot.next_pair_index.val,
    snapshotFrontier := fun lvl => absDigestPA (snapshot.frontier[lvl.val]!),
    nextRoot := fun _ => 0, nextFrontier := fun _ _ => 0,
    pool := [], deploymentDomain := [], destination := none,
    fee_amount := ⟨0, by decide⟩, fee_payout_token_account := fun _ => 0,
    delivery_digest := fun _ => 0, anchor_sequence := 0 }
  obtain ⟨hstop, hfr_lo, hfr_hi, hcar_canon, _⟩ :=
    append_loop_full_inv snapshot.next_pair_index empty snapshot.frontier dummyPub (absDigestPA op)
      rfl (fun _ => rfl) hempty_abs 0#usize (by decide) snapshot.frontier fr' op car' l'
      (fun j hj => by simp at hj) (fun j _ _ => rfl) (fun j hj => by simp at hj) hop_canon rfl hloop
  have hl'_eq : l'.val = digestCarry snapshot.next_pair_index.val :=
    stop30_eq_digestCarry snapshot.next_pair_index.val l'.val hstop
  -- Helper: canonicality of any digest in snapshot.frontier
  have hfr_canon_k : ∀ j < 20, ∀ k < 8, ((snapshot.frontier[j]!)[k]!).val < I2.pM25 := by
    intro j hj k hk
    let d := snapshot.frontier[j]!
    have hmem : d[k]! ∈ d.val := by
      have h8 : d.val.length = 8 := by simpa using d.property
      simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (show k < d.val.length by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    exact hfr_canon ⟨j, hj⟩ _ hmem
  -- Helper: CanonM31 from < pM25
  have hcanon_of_lt : ∀ d : Array aspis_core.field.M31 8#usize,
      (∀ k < 8, (d[k]!).val < I2.pM25) → ∀ x ∈ d.val, CanonM31 x := by
    intro d hd x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have h8 : d.val.length = 8 := by simpa using d.property
    have hdk := hd k (by omega)
    simpa [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, CanonM31, I2.pM25, AspisV8R15.ExactTowerBase.P] using hdk
  -- Split on l' = 20 vs l' < 20
  by_cases h20 : l' = 20#usize
  · rw [if_pos h20] at hcore
    obtain ⟨_, _, hcore⟩ := I1.bind_returns _ _ _ hcore
    have hnext_def : IncrementalMerkleTreeV1.mk (U64.wrapping_add snapshot.next_pair_index 1#u64)
        car' fr' = inner3 :=
      (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hcore))).1
    subst hnext_def
    have hl20 : digestCarry snapshot.next_pair_index.val = 20 := by
      rw [← hl'_eq, h20]; rfl
    refine ⟨hidx_lt, ?_, ?_⟩
    · refine ⟨fun i x hx => hfr_canon i x (by simpa [trLatePublic, trLiveSnapshot, arrayAt, Array.getElem!_Nat_eq] using hx),
        hcanon_of_lt car' hcar_canon, ?_⟩
      intro i x hx
      have hi20 : i.val < 20 := i.isLt
      have hfi : fr'[i.val]! = empty[i.val]! := hfr_lo i.val (by rw [hl'_eq, hl20]; exact hi20)
      have hmem : x ∈ (fr'[i.val]!).val := by
        have hlen : fr'.val.length = 20 := by simpa using fr'.property
        simpa [trLatePublic, trAfterstate, arrayAt, Array.getElem!_Nat_eq,
          List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < fr'.val.length by omega)] using hx
      rw [hfi] at hmem
      exact hcanon_of_lt _ (hempty_canon i.val hi20) x hmem
    · intro pub hpi hpf hnr hnf
      obtain ⟨_, _, _, _, hcar_pub⟩ :=
        append_loop_full_inv snapshot.next_pair_index empty snapshot.frontier pub (absDigestPA op)
          hpi hpf hempty_abs 0#usize (by decide) snapshot.frontier fr' op car' l'
          (fun j hj => by simp at hj) (fun j _ _ => rfl) (fun j hj => by simp at hj) hop_canon rfl hloop
      refine ⟨?_, ?_, fun hc => by rw [hpi, hl20] at hc; omega⟩
      · intro level hne
        have hl20' : level.val < 20 := level.isLt
        rw [hnf level, hfr_lo level.val (by rw [hl'_eq, hl20]; exact hl20'), hempty_abs level.val hl20',
          if_pos (Or.inl (by rw [hpi, hl20]; exact hl20'))]
        exact congrArg AppendNode.frozenEmpty (Fin.ext rfl)
      · rw [hnr, hcar_pub, hl'_eq, hl20]
  · rw [if_neg h20] at hcore
    have hl_lt20 : l'.val < 20 := by
      have hle20 := hstop.2.1
      have hne' : l'.val ≠ 20 := fun heq => h20 (UScalar.eq_of_val_eq heq)
      omega
    obtain ⟨fr1, hupd, hcore⟩ := I1.bind_returns _ _ _ hcore
    obtain ⟨rrec, hrec, hcore⟩ := I1.bind_returns _ _ _ hcore
    rcases rrec with root1 | erec
    swap; · cases Result.ok_injective hcore
    obtain ⟨_, _, hcore⟩ := I1.bind_returns _ _ _ hcore
    have hnext_def : IncrementalMerkleTreeV1.mk (U64.wrapping_add snapshot.next_pair_index 1#u64)
        root1 fr1 = inner3 :=
      (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hcore))).1
    subst hnext_def
    have hfr1_eq : ∀ j < 20, fr1[j]! = if j = l'.val then car' else fr'[j]! := by
      intro j hj
      unfold Array.update at hupd
      split at hupd
      · simp at hupd
      · have hfr1v : fr1.val = fr'.val.set l'.val car' := by
          have := Result.ok_injective hupd
          rw [← this]; simp
        simp only [Array.getElem!_Nat_eq, hfr1v]
        by_cases hjl : j = l'.val
        · subst hjl; simp [fr'.property, hl_lt20]
        · rw [if_neg hjl]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjl)]
    -- Unfold reconstruct_nonfull_root_from_level
    unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level at hrec
    rw [pool_leaf_capacity_val, bind_ok] at hrec
    split at hrec; · cases Result.ok_injective hrec
    simp only [I2.POOL_DEPTH_val30] at hrec
    split at hrec; · cases Result.ok_injective hrec
    have ha_e : Array.index_usize empty l' = ok (empty[l'.val]!) := by
      unfold Array.index_usize; simp [empty.property, show l'.val < 21 by omega, Array.getElem!_Nat_eq]
    rw [ha_e, bind_ok] at hrec
    obtain ⟨node1, hrecloop, hrec⟩ := I1.bind_returns _ _ _ hrec
    have hroot1 : node1 = root1 := core.result.Result.Ok.inj (Result.ok_injective hrec)
    subst hroot1
    have hroot1_canon : ∀ k < 8, (node1[k]!).val < I2.pM25 := by
      -- Obtain via reconstruct_loop_facts with dummyPub
      have hre := reconstruct_loop_facts snapshot.next_pair_index hidx_lt (by omega) fr1 empty dummyPub (absDigestPA op)
        rfl
        (fun lvl => by
          by_cases hgt : digestCarry snapshot.next_pair_index.val < lvl.val
          · left; rw [hfr1_eq lvl.val lvl.isLt, if_neg (by omega), hfr_hi lvl.val (by omega) lvl.isLt]
          · right; omega)
        (fun hc => by
          rw [hfr1_eq (digestCarry snapshot.next_pair_index.val) hc, if_pos hl'_eq.symm]
          obtain ⟨_, _, _, _, hcp⟩ :=
            append_loop_full_inv snapshot.next_pair_index empty snapshot.frontier dummyPub (absDigestPA op)
              rfl (fun _ => rfl) hempty_abs 0#usize (by decide) snapshot.frontier fr' op car' l'
              (fun j hj => by simp at hj) (fun j _ _ => rfl) (fun j hj => by simp at hj) hop_canon rfl hloop
          rw [hcp, hl'_eq])
        hempty_canon hempty_abs l' (by omega) (by omega) (empty[l'.val]!) node1
        (hempty_canon l'.val hl_lt20) (fun _ => hempty_abs l'.val hl_lt20) (fun h => by omega) hrecloop
      exact hre.1
    refine ⟨hidx_lt, ?_, ?_⟩
    · refine ⟨fun i x hx => hfr_canon i x (by simpa [trLatePublic, trLiveSnapshot, arrayAt, Array.getElem!_Nat_eq] using hx),
        hcanon_of_lt node1 hroot1_canon, ?_⟩
      intro i x hx
      have hi20 : i.val < 20 := i.isLt
      have hmem : x ∈ (fr1[i.val]!).val := by
        have hlen : fr1.val.length = 20 := by simpa using fr1.property
        simpa [trLatePublic, trAfterstate, arrayAt, Array.getElem!_Nat_eq,
          List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < fr1.val.length by omega)] using hx
      rw [hfr1_eq i.val hi20] at hmem
      by_cases hil : i.val = l'.val
      · rw [if_pos hil] at hmem; exact hcanon_of_lt car' hcar_canon x hmem
      · rw [if_neg hil] at hmem
        by_cases hlt_l : i.val < l'.val
        · rw [hfr_lo i.val hlt_l] at hmem; exact hcanon_of_lt _ (hempty_canon i.val hi20) x hmem
        · rw [hfr_hi i.val (by omega) hi20] at hmem; exact hcanon_of_lt _ (hfr_canon_k i.val hi20) x hmem
    · intro pub hpi hpf hnr hnf
      obtain ⟨_, _, _, _, hcar_pub⟩ :=
        append_loop_full_inv snapshot.next_pair_index empty snapshot.frontier pub (absDigestPA op)
          hpi hpf hempty_abs 0#usize (by decide) snapshot.frontier fr' op car' l'
          (fun j hj => by simp at hj) (fun j _ _ => rfl) (fun j hj => by simp at hj) hop_canon rfl hloop
      have hre := reconstruct_loop_facts snapshot.next_pair_index hidx_lt (by omega) fr1 empty pub (absDigestPA op)
        hpi
        (fun lvl => by
          by_cases hgt : digestCarry snapshot.next_pair_index.val < lvl.val
          · left; rw [hfr1_eq lvl.val lvl.isLt, if_neg (by omega), hfr_hi lvl.val (by omega) lvl.isLt, hpf lvl]
          · right; omega)
        (fun hc => by
          rw [hfr1_eq (digestCarry snapshot.next_pair_index.val) hc, if_pos hl'_eq.symm, hcar_pub, hl'_eq])
        hempty_canon hempty_abs l' (by omega) (by omega) (empty[l'.val]!) node1
        (hempty_canon l'.val hl_lt20) (fun _ => hempty_abs l'.val hl_lt20) (fun h => by omega) hrecloop
      refine ⟨?_, ?_, ?_⟩
      · intro level hne
        have hl20' : level.val < 20 := level.isLt
        rw [hnf level, hfr1_eq level.val hl20', if_neg (by rw [hl'_eq, ← hpi]; exact hne)]
        by_cases hlt_c : level.val < digestCarry pub.nextPairIndex
        · rw [if_pos (Or.inl hlt_c), hfr_lo level.val (by rw [hl'_eq, ← hpi]; exact hlt_c),
            hempty_abs level.val hl20']
          exact congrArg AppendNode.frozenEmpty (Fin.ext rfl)
        · rw [hfr_hi level.val (by rw [hl'_eq, ← hpi]; omega) hl20']
          by_cases hbz : digestBitZero pub level
          · rw [if_pos (Or.inr hbz)]
            have hbit0 : I2.bit30 snapshot.next_pair_index.val level.val = 0 := by
              unfold digestBitZero at hbz
              rw [hpi, shift_and_one_eq_bit30] at hbz
              exact hbz
            rw [hsnap_zero level.val hl20' hbit0, hempty_abs level.val hl20']
            exact congrArg AppendNode.frozenEmpty (Fin.ext rfl)
          · rw [if_neg (fun h => by rcases h with h | h <;> contradiction), hpf level]
      · rw [hnr, hre.2]
      · intro hc
        rw [hnf ⟨digestCarry pub.nextPairIndex, hc⟩]
        dsimp only
        rw [hfr1_eq (digestCarry pub.nextPairIndex) hc, if_pos (by rw [hpi, hl'_eq]), hcar_pub, hl'_eq, hpi]

#print axioms late_append_facts

end AspisRefine.G37
