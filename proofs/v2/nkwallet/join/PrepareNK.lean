import nkwallet.join.ClientParityNK
import Prepare

namespace V2.ClientProof.Forest.NK
open Aeneas Aeneas.Std Result AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.f5w24_prover.client_wallet
open V2.Funds5P.InitState (array_index_usize_eq)
open V2.ClientProof.Interval (number inc more ended)
open V2.ClientProof.Forest
open V2.NKWallet.ClientParityNK
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

private theorem collectNK (t : Tree) (roots : Roots) (h : computed t roots)
    (n : Nat) (i : Usize) (acc : Roots) (rem : i.val + n = 8)
    (prev : ∀ j < i.val, acc.val[j]? = roots.val[j]?) :
    AspisV2Client.f5w24_prover.client_wallet.prepare_24_loop ⟨i, 8#usize⟩ t acc = .ok roots := by
  induction n generalizing i acc with
  | zero =>
    have stop := UScalar.val_eq_imp i 8#usize (show i.val = 8 by omega)
    have eq : acc = roots := by
      apply (Array.eq_iff _ _).mpr
      apply List.ext_getElem?
      intro j
      by_cases lt : j < i.val
      · exact prev _ lt
      rw [List.getElem?_eq_none (by rw [acc.property]; change 8 ≤ j; omega),
          List.getElem?_eq_none (by rw [roots.property]; change 8 ≤ j; omega)]
    subst i acc
    unfold AspisV2Client.f5w24_prover.client_wallet.prepare_24_loop
    rw [loop.eq_1]
    simp only [AspisV2Client.f5w24_prover.client_wallet.prepare_24_loop.body, ended, uncurry, bind_ok]
  | succ n ih =>
    have lt : i.val < 8 := by omega
    obtain ⟨v, r, path, idx, read, hr⟩ := h i.val lt
    have write : ∃ w : Roots, Array.update acc i r = .ok w ∧ w.val = acc.val.set i.val r := by
      simp [Array.update, acc.property, lt, Array.from_val]
    obtain ⟨w, hw, data⟩ := write
    have next := number i 8#usize lt
    unfold AspisV2Client.f5w24_prover.client_wallet.prepare_24_loop
    rw [loop.eq_1]
    simp only [AspisV2Client.f5w24_prover.client_wallet.prepare_24_loop.body, more i 8#usize lt,
      uncurry, bind_ok, array_index_usize_eq t i v idx, read, hw]
    apply ih (inc i) w (by omega)
    intro j hj
    rw [data, List.getElem?_set]
    by_cases e : i.val = j
    · subst j
      rw [hr]
      simp [lt, acc.property]
    · simpa [e, Ne.symm e] using prev j (by omega)

theorem prepareNK (t : Tree) (roots : Roots) (ck : PairForestCheckpoint24) (seq : U64)
    (i j : Usize) (second : Bool) (auth_secret nk : Words) (val : U32) (salt : Words)
    (pool domain : Array U8 32#usize) (live : PairForestLaneState24)
    (allRoots : computed t roots) (global : Words)
    (root : AspisV2Client.aspis_statement.poseidon24.pair_forest_global_root_24 roots = .ok global)
    (v : Lane) (hv : t.val[i.val]? = some v)
    (leaf : PairLeafWitness24) (hl : v.val[j.val]? = some leaf)
    (r : Words) (mem : Array Words 20#usize) (upper : Array Words 3#usize)
    (path : AspisV2Client.f5w24_prover.client_wallet.root_and_path_24 v.deref j = .ok (r, mem))
    (siblings : AspisV2Client.f5w24_prover.client_wallet.super_root_siblings_24 roots i = .ok upper) :
    AspisV2ClientPin8.f5w24_prover.client_wallet.prepare_24
      t ck seq i j second auth_secret nk val salt pool domain live =
      if ck.global_root = global ∧ ck.sequence = seq then
        .ok (.Ok ({
            auth_secret := auth_secret,
            nullifier_key := nk,
            value := val,
            salt := salt,
            pair_leaf := leaf,
            selected_second := second,
            membership_siblings := mem,
            membership_index := UScalar.cast .U32 j,
            input_lane := UScalar.cast .U8 i,
            super_root_siblings := upper
          },
          ⟨pool, domain, live.tree.next_leaf_index, live.tree.next_leaf_index,
            live.tree.root, live.tree.frontier⟩))
      else .ok (.Err ()) := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PairLeafWitness24) v j =
      .ok leaf := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hl]
  have init := collectNK t roots allRoots 8 0#usize
    (Array.repeat 8#usize (Array.repeat 10#usize AspisV2Client.aspis_core.field.M31.ZERO)) rfl (by simp)
  have hpeq :
      AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 =
      AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 := by
    unfold AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
      AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
    rfl
  unfold AspisV2ClientPin8.f5w24_prover.client_wallet.prepare_24
  simp only [
    eq_aspis_core_field_M31_ZERO,
    eq_f5w24_prover_client_wallet_prepare_24_loop,
    eq_aspis_statement_poseidon24_pair_forest_global_root_24,
    hpeq,
    eq_f5w24_prover_client_wallet_root_and_path_24,
    eq_f5w24_prover_client_wallet_super_root_siblings_24,
    init, bind_ok, root, compareRoots, array_index_usize_eq t i v hv, path,
    uncurry, siblings, read, lift]
  by_cases a : ck.global_root = global <;> by_cases b : ck.sequence = seq <;> simp [a, b]

#print axioms prepareNK
end V2.ClientProof.Forest.NK
