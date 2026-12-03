import AspisBlitzRustNV4Defs

/-! Part 2b (JOB nv4a): `r1_pool_adapter.owned.require_distinct_seven` on 7 accounts
whose keys satisfy pairwise distinctness (`Pubkey::eq`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1 AspisRefine AspisRefine.Semantic
attribute [local instance] Classical.propDecidable

theorem nv_require_distinct_seven
    (a0 a1 a2 a3 a4 a5 a6 : r1_pool_adapter.owned.OwnedAccount)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (hk0 : a0.key = keys 0) (hk1 : a1.key = keys 1) (hk2 : a2.key = keys 2)
    (hk3 : a3.key = keys 3) (hk4 : a4.key = keys 4) (hk5 : a5.key = keys 5) (hk6 : a6.key = keys 6)
    (hdist : ∀ i j : Fin 7,
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq (keys i) (keys j) =
        .ok (decide (i = j))) :
    r1_pool_adapter.owned.require_distinct_seven
      (Array.make 7#usize [a0, a1, a2, a3, a4, a5, a6]) = .ok (.Ok ()) := by
  let arr := Array.make 7#usize [a0, a1, a2, a3, a4, a5, a6]
  have hne : ∀ i j : Fin 7, i ≠ j →
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq (keys i) (keys j) = .ok false := by
    intro i j hij; rw [hdist i j]; simp [hij]
  have hne_s : ∀ i j : Fin 7, i ≠ j →
      core.cmp.impls.PartialEqShared.eq solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
        (keys i) (keys j) = .ok false := by
    intro i j hij; exact hne i j hij
  have hi0 : Array.index_usize arr 0#usize = .ok a0 := by
    rw [array_index_at arr 0#usize (by scalar_tac)]; simp [arr, Semantic.arrayAt, Array.make]
  have hi1 : Array.index_usize arr 1#usize = .ok a1 := by
    rw [array_index_at arr 1#usize (by scalar_tac)]; simp [arr, Semantic.arrayAt, Array.make]
  have hi2 : Array.index_usize arr 2#usize = .ok a2 := by
    rw [array_index_at arr 2#usize (by scalar_tac)]; simp [arr, Semantic.arrayAt, Array.make]
  have hi3 : Array.index_usize arr 3#usize = .ok a3 := by
    rw [array_index_at arr 3#usize (by scalar_tac)]; simp [arr, Semantic.arrayAt, Array.make]
  have hi4 : Array.index_usize arr 4#usize = .ok a4 := by
    rw [array_index_at arr 4#usize (by scalar_tac)]; simp [arr, Semantic.arrayAt, Array.make]
  have hi5 : Array.index_usize arr 5#usize = .ok a5 := by
    rw [array_index_at arr 5#usize (by scalar_tac)]; simp [arr, Semantic.arrayAt, Array.make]
  have hi6 : Array.index_usize arr 6#usize = .ok a6 := by
    rw [array_index_at arr 6#usize (by scalar_tac)]; simp [arr, Semantic.arrayAt, Array.make]
  change r1_pool_adapter.owned.require_distinct_seven arr = .ok (.Ok ())
  unfold r1_pool_adapter.owned.require_distinct_seven
  simp only [hi0, hi1, hi2, hi3, hi4, hi5, hi6,
    r1_pool_adapter.owned.OwnedAccount.impl.key,
    hk0, hk1, hk2, hk3, hk4, hk5, hk6,
    hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide),
    hne 0 3 (by decide), hne 1 3 (by decide), hne 2 3 (by decide),
    hne 0 4 (by decide), hne 1 4 (by decide), hne 2 4 (by decide), hne 3 4 (by decide),
    hne 0 5 (by decide), hne 1 5 (by decide), hne 2 5 (by decide), hne 3 5 (by decide), hne 4 5 (by decide),
    hne 0 6 (by decide), hne 1 6 (by decide), hne 2 6 (by decide), hne 3 6 (by decide), hne 4 6 (by decide), hne 5 6 (by decide),
    hne_s 0 1 (by decide), hne_s 0 2 (by decide), hne_s 1 2 (by decide),
    hne_s 0 3 (by decide), hne_s 1 3 (by decide), hne_s 2 3 (by decide),
    hne_s 0 4 (by decide), hne_s 1 4 (by decide), hne_s 2 4 (by decide), hne_s 3 4 (by decide),
    hne_s 0 5 (by decide), hne_s 1 5 (by decide), hne_s 2 5 (by decide), hne_s 3 5 (by decide), hne_s 4 5 (by decide),
    hne_s 0 6 (by decide), hne_s 1 6 (by decide), hne_s 2 6 (by decide), hne_s 3 6 (by decide), hne_s 4 6 (by decide), hne_s 5 6 (by decide),
    bind_tc_eq, bind_ok, Bool.false_eq_true, ite_false, ↓reduceIte]

#check @nv_require_distinct_seven
#print axioms nv_require_distinct_seven
end AspisBlitzRustNV
end
