import keysproof.KeyTreePrf

/-!
# KEYSPROOF: numerical bound of the key tree and the viewing-key statement

* `epsTree_op`: at the operating point of the privacy headline (attacker budget `2^96`, reduction overhead
  at most `2^40` per hop, `2^21 + 1` children of `PRK_s`: at most `2^20` receiving addresses, at most `2^20`
  change keys, and the tag key) the ratio of work to advantage of `tree_indist` exceeds `2^157`.  This is a calculation in
  `ℝ` from the bound `epsPrf` (proved by `norm_num`); the overhead `2^40` and the child count are the
  assumptions of the operating point, not outputs of a proof.
* `view_keys_reveal_no_spend_seed`: a procedure that holds the full viewing key (X-Wing seed, change key,
  tag key, and the owner images of the spend seeds) and tries to produce a key with the owner image of a
  spend seed succeeds with probability at most its probability against independent uniform seeds, plus
  `epsTree`.
-/

set_option linter.deprecated false

noncomputable section
namespace V2.KeysProof
open PMF V2.ZK

theorem epsPrf_op : epsPrf (2 ^ 96 + 2 ^ 40) (2 ^ 21 + 1) < 1 / 2 ^ 65 * (1 + 1 / 2 ^ 50) := by
  unfold epsPrf
  norm_num

/-- Seven hops, every one at most `epsPrf (2^96 + 2^40) (2^21 + 1)`: work over advantage exceeds `2^157`. -/
theorem epsTree_op (c : Fin 7 → ℕ) (hc : ∀ i, c i ≤ 2 ^ 40) :
    2 ^ 157 * epsTree (2 ^ 96) c (2 ^ 21 + 1) < 2 ^ 96 := by
  suffices h : epsTree (2 ^ 96) c (2 ^ 21 + 1) < 1 / 2 ^ 62 by
    have : (2:ℝ) ^ 157 * (1 / 2 ^ 62) = 2 ^ 95 := by norm_num
    have h2 : (2:ℝ) ^ 95 < 2 ^ 96 := by norm_num
    have h3 : (2:ℝ) ^ 157 * epsTree (2 ^ 96) c (2 ^ 21 + 1) < 2 ^ 157 * (1 / 2 ^ 62) :=
      mul_lt_mul_of_pos_left h (by positivity)
    rw [this] at h3
    exact h3.trans h2
  have hm : ∀ i n, n ≤ 2 ^ 21 + 1 → epsPrf (2 ^ 96 + c i) n ≤ epsPrf (2 ^ 96 + 2 ^ 40) (2 ^ 21 + 1) :=
    fun i n hn => epsPrf_mono (by have := hc i; omega) hn
  have h := epsPrf_op
  unfold epsTree
  have e0 := hm 0 1 (by norm_num)
  have e1 := hm 1 1 (by norm_num)
  have e2 := hm 2 2 (by norm_num)
  have e3 := hm 3 (2 ^ 21 + 1) le_rfl
  have e4 := hm 4 1 (by norm_num)
  have e5 := hm 5 1 (by norm_num)
  have e6 := hm 6 2 (by norm_num)
  have key : epsPrf (2 ^ 96 + c 0) 1 + epsPrf (2 ^ 96 + c 1) 1 + epsPrf (2 ^ 96 + c 2) 2 +
      epsPrf (2 ^ 96 + c 3) (2 ^ 21 + 1) +
      (epsPrf (2 ^ 96 + c 4) 1 + epsPrf (2 ^ 96 + c 5) 1 + epsPrf (2 ^ 96 + c 6) 2) ≤
      7 * epsPrf (2 ^ 96 + 2 ^ 40) (2 ^ 21 + 1) := by
    linarith
  refine lt_of_le_of_lt key ?_
  have h7 : 7 * epsPrf (2 ^ 96 + 2 ^ 40) (2 ^ 21 + 1) < 7 * (1 / 2 ^ 65 * (1 + 1 / 2 ^ 50)) := by
    linarith
  refine lt_trans h7 ?_
  norm_num

section View
variable (H : Bytes → Bytes → B32) {α : Type} [Fintype α] [DecidableEq α] {Key Owner : Type}
  [DecidableEq Owner] (dk : B32 → Key) (own : Key → Owner)

/-- Test of a holder of the full viewing key: the adversary `A` is given the X-Wing seed and
change-envelope key (`v`), the tag key (`tk`) and the owner images of all address seeds, and returns a key;
it wins if that key has the owner image of the seed `i0`.  (An incoming-viewing-key holder is the special
case that ignores `tk`.) -/
def invTest (A : (Bool → B32) → B32 → (α → Owner) → PMF Key) (i0 : α) :
    Out (α ⊕ Unit) → PMF Bool :=
  fun sv => (A sv.2 (sv.1 (Sum.inr ())) (fun a => own (dk (sv.1 (Sum.inl a))))).map
    (fun g => decide (own g = own (dk (sv.1 (Sum.inl i0)))))

/-- Against independent uniform seeds the game is: owner-image inversion for a uniform seed, with the
viewing material independent of the seeds. -/
theorem ideal_inv_eq (A : (Bool → B32) → B32 → (α → Owner) → PMF Key) (i0 : α) :
    (idealLaw (ι := α ⊕ Unit)).bind (invTest dk own A i0) =
      (uniformOfFintype (α ⊕ Unit → B32)).bind fun s =>
        (uniformOfFintype (Bool → B32)).bind fun v => invTest dk own A i0 (s, v) := by
  unfold idealLaw
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map]
  rfl

variable {W : Cls} {t : ℕ} {c : Fin 7 → ℕ} {l : α ⊕ Unit → Bytes}

/-- **The viewing keys reveal no spending seed.**  If the adversary's test fits the budget `t`, its
success against the real key tree (uniform master) is at most its success against independent uniform
seeds, `ideal_inv_eq`, plus the HKDF advantage `epsTree`. -/
theorem view_keys_reveal_no_spend_seed (hk : HkdfPrf W H) (linj : Function.Injective l)
    (cl : TreeClosure H l W t c) (A : (Bool → B32) → B32 → (α → Owner) → PMF Key) (i0 : α)
    (hA : invTest dk own A i0 ∈ W t (Out (α ⊕ Unit))) :
    yes ((realLaw H l).bind (invTest dk own A i0)) ≤
      yes ((idealLaw (ι := α ⊕ Unit)).bind (invTest dk own A i0)) +
        epsTree t c (Fintype.card (α ⊕ Unit)) := by
  have h := tree_indist H l hk linj cl _ hA
  exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp h).1

end View

#print axioms epsTree_op
#print axioms view_keys_reveal_no_spend_seed

end V2.KeysProof
