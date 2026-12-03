import AspisRRSaltInventory

/-! RR-SALT round 1, item 3 (obligation 15): what can be proved about the map from the real
per-attempt salt derivation to the model's derivation address.

The real salt of leaf `idx` of the tree `tag` in attempt `k` is
`SHA-256(dom ++ attempt_binding ++ mask_nonce ++ [tag] ++ le32 idx ++ leaf_salt_seed)`: six
fields of fixed width 37, 32, 32, 1, 4, 32 (138 bytes in all, the width the model's private-tag
frame `Round84.privateTotal 6` already has). The model's `deriveN tape a i` is
`privateTag 6 ++ salt-position bytes ++ seed ++ pool binding ++ padding`: it carries the
position and the seed and nothing else.

Proved here:
* `realInput_inj`, `le32_inj`, `realInput_length`: the real derivation input is injective in all
  six fields, so distinct (attempt binding, mask nonce, tree tag, leaf index, seed) give distinct
  oracle inputs, and its width is 138.
* `deriveN_same_seed`, `addressN_not_injective_shared`: the model's address does not depend on the
  call index. Two model calls with equal seeds have equal derivation addresses, so the
  `FreshSaltInventory` address-injectivity of `fresh_salt_inventoryN` is false for such a seed
  vector. The real wallet draws ONE seed per attempt and derives THREE salt families from it (tree
  tags 0x71, 0xf1 and 0x72 at the pinned wallet); sending each (attempt, tree) family to its own
  model call is therefore not an instance of the model's theory.
* `attempts_seed_collision`: the seed-collision term for `A` attempts is `C(A,2)/2^256`
  (`seeds_not_injective` at `A`); `choose_eight`: `C(8 n, 2) = 4 n (8 n - 1)`.
Nothing here is a bound on the real experiment's events. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- The real hash input of one leaf salt, as the pinned prover concatenates it. -/
def realInput {α : Type} (dom bind nonce tag idx seed : List α) : List α :=
  dom ++ bind ++ nonce ++ tag ++ idx ++ seed

theorem realInput_length {α : Type} (dom bind nonce tag idx seed : List α)
    (hd : dom.length = 37) (hb : bind.length = 32) (hn : nonce.length = 32)
    (ht : tag.length = 1) (hi : idx.length = 4) (hs : seed.length = 32) :
    (realInput dom bind nonce tag idx seed).length = 138 := by
  simp only [realInput, List.length_append, hd, hb, hn, ht, hi, hs]

/-- The real input is injective in all six fields, for fixed field widths. -/
theorem realInput_inj {α : Type} {d b n t i s d' b' n' t' i' s' : List α}
    (hd : d.length = d'.length) (hb : b.length = b'.length) (hn : n.length = n'.length)
    (ht : t.length = t'.length) (hi : i.length = i'.length)
    (h : realInput d b n t i s = realInput d' b' n' t' i' s') :
    d = d' ∧ b = b' ∧ n = n' ∧ t = t' ∧ i = i' ∧ s = s' := by
  unfold realInput at h
  have l1 : (d ++ b ++ n ++ t ++ i).length = (d' ++ b' ++ n' ++ t' ++ i').length := by
    simp only [List.length_append, hd, hb, hn, ht, hi]
  obtain ⟨h1, hs⟩ := List.append_inj h l1
  have l2 : (d ++ b ++ n ++ t).length = (d' ++ b' ++ n' ++ t').length := by
    simp only [List.length_append, hd, hb, hn, ht]
  obtain ⟨h2, hi'⟩ := List.append_inj h1 l2
  have l3 : (d ++ b ++ n).length = (d' ++ b' ++ n').length := by
    simp only [List.length_append, hd, hb, hn]
  obtain ⟨h3, ht'⟩ := List.append_inj h2 l3
  have l4 : (d ++ b).length = (d' ++ b').length := by
    simp only [List.length_append, hd, hb]
  obtain ⟨h4, hn'⟩ := List.append_inj h3 l4
  obtain ⟨hd', hb'⟩ := List.append_inj h4 hd
  exact ⟨hd', hb', hn', ht', hi', hs⟩

/-- Little-endian four-byte encoding of a leaf index. -/
def le32 (i : Nat) : List Nat := [i % 256, i / 256 % 256, i / 65536 % 256, i / 16777216 % 256]

theorem le32_length (i : Nat) : (le32 i).length = 4 := rfl

theorem le32_inj (i j : Nat) (hi : i < 4294967296) (hj : j < 4294967296)
    (h : le32 i = le32 j) : i = j := by
  simp only [le32, List.cons.injEq, and_true] at h
  omega

/-- The model's frame width for the private leaf-salt tag is the real input width. -/
theorem model_width : Round84.privateTotal 6 = 138 := rfl

/-- The model's derivation address does not depend on the call index. -/
theorem deriveN_same_seed (s : State) (a b i : Nat) :
    deriveN (fun _ => s) a i = deriveN (fun _ => s) b i := by
  have h : Round157.salt (baseN a) i = Round157.salt (baseN b) i := rfl
  unfold deriveN
  rw [h]

/-- Two model calls with one seed share every derivation address: the address map of
`fresh_salt_inventoryN` is not injective on such a seed vector, so that theorem (and the model's
`GoodTape` hypothesis) does not cover several salt families derived from one seed. -/
theorem addressN_not_injective_shared (s : State) :
    ¬ Function.Injective (addressN (n := 2) (fun _ => s)) := by
  intro inj
  have e : addressN (n := 2) (fun _ => s) (finProdFinEquiv ((0 : Fin 2), (0 : Fin 262144))) =
      addressN (n := 2) (fun _ => s) (finProdFinEquiv ((1 : Fin 2), (0 : Fin 262144))) := by
    rw [addressN_apply, addressN_apply]
    have e0 := extTape_at (fun _ : Fin 2 => s) 0
    have e1 := extTape_at (fun _ : Fin 2 => s) 1
    unfold deriveN
    rw [e0, e1]
    rfl
  have := inj e
  have h2 := congrArg Prod.fst (finProdFinEquiv.injective this)
  exact absurd h2 (by decide)

/-- The seed-collision term for `A` attempt seeds drawn independently and uniformly. -/
theorem attempts_seed_collision (A : Nat) :
    mean (fun t : Fin A → State => if Function.Injective t then (0 : ℚ) else 1) ≤
      (A.choose 2 : ℚ) / (2 : ℚ)^256 :=
  seeds_not_injective A

theorem choose_eight (n : Nat) : (8 * n).choose 2 = 4 * n * (8 * n - 1) := by
  rw [Nat.choose_two_right]
  rcases n with _ | n
  · simp
  · have h : 8 * (n + 1) - 1 = 8 * n + 7 := by omega
    rw [h]
    have : 8 * (n + 1) * (8 * n + 7) = 2 * (4 * (n + 1) * (8 * n + 7)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

#print axioms realInput_inj
#print axioms le32_inj
#print axioms deriveN_same_seed
#print axioms addressN_not_injective_shared
#print axioms attempts_seed_collision
#print axioms choose_eight
end AspisRR.RoundSalt
end
