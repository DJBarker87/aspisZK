import AspisRRSaltTransport
import AspisRR123SaltInputs
import AspisRR123SeedGuessBound
import AspisRR196_Seeds

/-! RR-SALT round 2, item 1 (obligation 15): a real-shaped fixture for the per-attempt salt
derivation of the pinned wallet, with attempt and family as coordinates of the oracle address.

The honest client of one call draws up to `A = 8` attempts. Attempt `k` of call `m` has its own
public attempt binding, its own public mask nonce and its own secret 32-byte seed, which is
uniform on the non-zero seeds (the wallet redraws a zero seed). The salt of leaf `i` of the tree
family `f` (tags 0x71, 0xf1, 0x72) is the oracle answer at the real 138-byte input
`dom ++ binding ++ nonce ++ [tag] ++ le32 i ++ seed` (`Round121.saltFrame`, which is
`realInput` of round 1, `saltFrame_eq_realInput`). The coordinate of an address is therefore
`(call, attempt, family, index)`: a `Coord n`.

Proved here:
* `realAddr_injective`: the address map is injective on all coordinates when the `8 n` attempt
  seeds are pairwise distinct (from `Round123.salt_fields`, the field-by-field form of
  `realInput_inj`); `realAddr_family_injective`: the three families of ONE attempt (one shared
  seed) have pairwise distinct addresses; this is the fact the model's address lacks
  (`addressN_not_injective_shared`).
* `nz_seeds_not_injective`: for `N` seeds drawn independently and uniformly from the non-zero
  seeds, the mass of the tapes with a repeated seed is at most `C(N,2) / (2^256 - 1)`; with
  `N = 8 n` this is `4 n (8 n - 1) / (2^256 - 1)` (`nz_attempt_seeds_not_injective`).
* `seed_suffix_real`, `touch_real_imp_seed_guess`: every real salt address, of every family,
  ends in its attempt's seed; a query that equals a real address of attempt `(m,k)` therefore
  guesses that attempt's seed. `nz_seed_guess`: one query guesses a fixed non-zero seed with
  mass at most `1/(2^256 - 1)`; `adaptive_seed_guess`: for a view `V` that does not depend on
  coordinate `j`, a query list chosen from the view guesses seed `j` with mass at most
  `|list| / (2^256 - 1)` (round 193's product law, the view-invariance a hypothesis).
Nothing here is a bound on an event of the real run; the real run is not defined in this file. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt2
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-! ### The fixture -/

/-- The three tree families of one attempt, tags 0x71, 0xf1, 0x72 (pinned wallet,
`merkle.rs:15-16` and `prover.rs:456`). -/
def famTag : Fin 3 → Fin 256 := fun f => if f = 0 then 113 else if f = 1 then 241 else 114

theorem famTag_injective : Function.Injective famTag := by decide

/-- A coordinate: call, attempt (at most eight per call), family, leaf index (`1 << 18`). -/
abbrev Coord (n : Nat) : Type := Fin n × Fin 8 × Fin 3 × Fin 262144

/-- Public per-attempt data and the secret seeds of `n` calls with eight possible attempts. -/
structure Draws (n : Nat) where
  binding : Fin n → Fin 8 → State
  nonce : Fin n → Fin 8 → State
  seed : Fin n → Fin 8 → State

def idx32 (i : Fin 262144) : Fin (2^32) := ⟨i.val, by have := i.isLt; omega⟩

/-- The real oracle input whose answer is the salt at the coordinate `c`. -/
def realAddr {n : Nat} (d : Draws n) (c : Coord n) : Bytes :=
  Round121.saltFrame (d.binding c.1 c.2.1) (d.nonce c.1 c.2.1) (famTag c.2.2.1)
    (idx32 c.2.2.2) (d.seed c.1 c.2.1)

/-- The seed of the attempt `(m,k)`, as a function of the flattened attempt index. -/
def attemptSeed {n : Nat} (d : Draws n) : Fin n × Fin 8 → State := fun p => d.seed p.1 p.2

/-- The real input is round 1's six-field concatenation. -/
theorem saltFrame_eq_realInput (b nn : State) (tag : Fin 256) (i : Fin (2^32)) (s : State) :
    Round121.saltFrame b nn tag i s =
      AspisRR.RoundSalt.realInput (Round121.ascii "aspis:state-only:private-leaf-salt:v1")
        (bytes b) (bytes nn) [tag] (Round121.le32 i) (bytes s) := rfl

theorem idx32_injective : Function.Injective idx32 := by
  intro i j h
  apply Fin.ext
  have h2 : (idx32 i).val = (idx32 j).val := congrArg Fin.val h
  exact h2

/-- With pairwise distinct attempt seeds, the real address map is injective in the call,
attempt, family and index: attempt and family are coordinates, not collapsed. -/
theorem realAddr_injective {n : Nat} (d : Draws n) (hs : Function.Injective (attemptSeed d)) :
    Function.Injective (realAddr d) := by
  rintro ⟨m, k, f, i⟩ ⟨m', k', f', i'⟩ h
  obtain ⟨_, _, ht, hi, hseed⟩ := AspisRR.Round123.salt_fields _ _ _ _ _ _ _ _ _ _ h
  have hp : (m, k) = (m', k') := hs hseed
  have hm : m = m' := congrArg Prod.fst hp
  have hk : k = k' := congrArg Prod.snd hp
  have hf : f = f' := famTag_injective ht
  have hi' : i = i' := idx32_injective hi
  subst hm hk hf hi'
  rfl

/-- The three families (and all indices) of one attempt, which share ONE seed, have distinct
addresses, for every seed whatsoever. The model's address (round 196) does not separate them. -/
theorem realAddr_family_injective {n : Nat} (d : Draws n) (m : Fin n) (k : Fin 8) :
    Function.Injective (fun p : Fin 3 × Fin 262144 => realAddr d (m, k, p.1, p.2)) := by
  rintro ⟨f, i⟩ ⟨f', i'⟩ h
  obtain ⟨_, _, ht, hi, _⟩ := AspisRR.Round123.salt_fields _ _ _ _ _ _ _ _ _ _ h
  have hf : f = f' := famTag_injective ht
  have hi' : i = i' := idx32_injective hi
  subst hf hi'
  rfl

/-- Every real address of an attempt, of every family, ends in that attempt's seed. -/
theorem seed_suffix_real {n : Nat} (d : Draws n) (c : Coord n) :
    AspisRR.Round123.seedSuffix (realAddr d c) = bytes (d.seed c.1 c.2.1) :=
  AspisRR.Round123.salt_suffix _ _ _ _ _

/-- A query equal to a real salt address of attempt `(m,k)` guesses that attempt's seed. -/
theorem touch_real_imp_seed_guess {n : Nat} (d : Draws n) (q : Bytes) (c : Coord n)
    (h : q = realAddr d c) :
    AspisRR.Round123.seedSuffix q = bytes (d.seed c.1 c.2.1) := by
  rw [h]; exact seed_suffix_real d c

/-! ### Non-zero seeds -/

/-- The all-zero seed, rejected by the wallet's seed draw. -/
def zeroSeed : State := fun _ => 0

/-- The seeds the wallet can draw: non-zero, hence `2^256 - 1` values. -/
abbrev NZ : Type := {s : State // s ≠ zeroSeed}

instance : Fintype NZ := Subtype.fintype _

instance : Nonempty NZ := ⟨⟨fun _ => 1, fun h => by
  have := congrFun h 0
  simp [zeroSeed] at this⟩⟩

theorem card_State : Fintype.card State = 2^256 := by
  simp [State, AspisV8R19.DuplexFrames.Byte]

theorem card_NZ_filter : Fintype.card NZ = (Finset.univ.filter (fun x : State => x ≠ zeroSeed)).card :=
  Fintype.card_subtype _

theorem card_filter_succ :
    (Finset.univ.filter (fun x : State => x ≠ zeroSeed)).card + 1 = Fintype.card State := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hp : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨zeroSeed⟩
  omega

theorem card_NZ_rat : (Fintype.card NZ : ℚ) = (2 : ℚ)^256 - 1 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) card_filter_succ
  rw [card_State, ← card_NZ_filter] at h
  push_cast at h
  linarith

theorem card_NZ_pos : (0 : ℚ) < (2 : ℚ)^256 - 1 := by
  have : (1 : ℚ) < 2^256 := one_lt_pow₀ (by norm_num) (by norm_num)
  linarith

/-- One fixed value is drawn with mass `1/(2^256 - 1)`. -/
theorem nz_pair (v : NZ) :
    mean (fun s : NZ => if v = s then (1 : ℚ) else 0) = 1 / ((2 : ℚ)^256 - 1) := by
  unfold mean
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ v), card_NZ_rat]

/-- One fixed query guesses a uniform non-zero seed with mass at most `1/(2^256 - 1)`. -/
theorem nz_seed_guess (q : Bytes) :
    mean (fun s : NZ => if bytes s.1 = q then (1 : ℚ) else 0) ≤ 1 / ((2 : ℚ)^256 - 1) := by
  by_cases hit : ∃ s : NZ, bytes s.1 = q
  · obtain ⟨v, hv⟩ := hit
    have iff : ∀ s : NZ, bytes s.1 = q ↔ v = s := fun s => by
      constructor
      · intro h
        exact Subtype.ext (ReadScope.bytes_injective (hv.trans h.symm))
      · intro h; rw [← h]; exact hv
    simp_rw [iff]
    exact le_of_eq (nz_pair v)
  · have no : ∀ s : NZ, ¬ bytes s.1 = q := fun s h => hit ⟨s, h⟩
    simp only [if_neg (no _), mean_const]
    exact le_of_lt (by have := card_NZ_pos; positivity)

/-- Two fixed coordinates of `N` independent non-zero seeds collide with mass at most
`1/(2^256 - 1)`. -/
theorem nz_pair_collision {N : Nat} (a b : Fin N) (hab : a ≠ b) :
    mean (fun t : Fin N → NZ => if t a = t b then (1 : ℚ) else 0) ≤ 1 / ((2 : ℚ)^256 - 1) := by
  have split := AspisRR.Round196.mean_split_coord (A := NZ) b (fun t : Fin N → NZ => t a)
    (fun t s => Function.update_of_ne hab s t)
    (fun v s => if v = s then (1 : ℚ) else 0)
  refine le_trans (le_of_eq split) ?_
  have inner : ∀ t : Fin N → NZ,
      mean (fun s : NZ => if t a = s then (1 : ℚ) else 0) ≤ 1 / ((2 : ℚ)^256 - 1) :=
    fun t => le_of_eq (nz_pair (t a))
  calc _ ≤ mean (fun _ : Fin N → NZ => 1 / ((2 : ℚ)^256 - 1)) := FS.mean_mono inner
    _ = _ := mean_const _

/-- Seed collision: `N` independent uniform non-zero seeds are pairwise distinct except with
mass at most `C(N,2) / (2^256 - 1)`. -/
theorem nz_seeds_not_injective (N : Nat) :
    mean (fun t : Fin N → NZ => if Function.Injective t then (0 : ℚ) else 1) ≤
      (N.choose 2 : ℚ) / ((2 : ℚ)^256 - 1) := by
  let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun u : Fin N × Fin N => u.1 < u.2)
  have pt : ∀ t : Fin N → NZ, (if Function.Injective t then (0 : ℚ) else 1) ≤
      ∑ u ∈ S, (if t u.1 = t u.2 then (1 : ℚ) else 0) := by
    intro t
    by_cases hi : Function.Injective t
    · rw [if_pos hi]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    · rw [if_neg hi]
      unfold Function.Injective at hi
      push_neg at hi
      obtain ⟨x, y, hxy, hne⟩ := hi
      have one : ∀ u : Fin N × Fin N, u ∈ S → t u.1 = t u.2 → (1 : ℚ) ≤
          ∑ v ∈ S, (if t v.1 = t v.2 then (1 : ℚ) else 0) := by
        intro u hu he
        have := Finset.single_le_sum (f := fun v : Fin N × Fin N =>
          (if t v.1 = t v.2 then (1 : ℚ) else 0)) (fun _ _ => by split <;> norm_num) hu
        simpa only [if_pos he] using this
      rcases lt_or_gt_of_ne hne with h | h
      · exact one (x, y) (by simp [S, h]) hxy
      · exact one (y, x) (by simp [S, h]) hxy.symm
  have card : S.card = N.choose 2 := by
    have := Fintype.card_product_filter_lt (α := Fin N)
    simpa [S] using this
  calc mean (fun t : Fin N → NZ => if Function.Injective t then (0 : ℚ) else 1)
      ≤ mean (fun t : Fin N → NZ => ∑ u ∈ S, (if t u.1 = t u.2 then (1 : ℚ) else 0)) :=
        FS.mean_mono pt
    _ = ∑ u ∈ S, mean (fun t : Fin N → NZ => if t u.1 = t u.2 then (1 : ℚ) else 0) := by
        simp only [mean, Finset.sum_div]
        rw [Finset.sum_comm]
    _ ≤ ∑ u ∈ S, 1 / ((2 : ℚ)^256 - 1) :=
        Finset.sum_le_sum (fun u hu => nz_pair_collision u.1 u.2
          (ne_of_lt (Finset.mem_filter.mp hu).2))
    _ = (N.choose 2 : ℚ) / ((2 : ℚ)^256 - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, card]
        ring

/-- The seeds of the attempts of `n` calls with at most eight attempts each: `C(8n,2)` pairs. -/
theorem nz_attempt_seeds_not_injective (n : Nat) :
    mean (fun t : Fin (8 * n) → NZ => if Function.Injective t then (0 : ℚ) else 1) ≤
      (4 * n * (8 * n - 1) : ℕ) / ((2 : ℚ)^256 - 1) := by
  have := nz_seeds_not_injective (8 * n)
  rw [AspisRR.RoundSalt.choose_eight] at this
  exact this

/-- Adaptive seed guess against a view that does not depend on coordinate `j`: whatever list of
queries `qs v` is chosen from the view `v = V t`, it contains the seed suffix of coordinate `j`
with mass at most `|qs v|/(2^256 - 1)`. The invariance of the view is the hypothesis. -/
theorem adaptive_seed_guess {N : Nat} {α : Type} (j : Fin N) (V : (Fin N → NZ) → α)
    (inv : ∀ t s, V (Function.update t j s) = V t) (qs : α → List Bytes) (K : Nat)
    (hK : ∀ v, (qs v).length ≤ K) :
    mean (fun t : Fin N → NZ => if ∃ q ∈ qs (V t), bytes (t j).1 = q then (1 : ℚ) else 0) ≤
      (K : ℚ) / ((2 : ℚ)^256 - 1) := by
  have split := AspisRR.Round196.mean_split_coord (A := NZ) j V inv
    (fun v s => if ∃ q ∈ qs v, bytes s.1 = q then (1 : ℚ) else 0)
  refine le_trans (le_of_eq split) ?_
  have inner : ∀ t : Fin N → NZ,
      mean (fun s : NZ => if ∃ q ∈ qs (V t), bytes s.1 = q then (1 : ℚ) else 0) ≤
        (K : ℚ) / ((2 : ℚ)^256 - 1) := by
    intro t
    have pt : ∀ s : NZ, (if ∃ q ∈ qs (V t), bytes s.1 = q then (1 : ℚ) else 0) ≤
        ∑ q ∈ (qs (V t)).toFinset, (if bytes s.1 = q then (1 : ℚ) else 0) := by
      intro s
      by_cases h : ∃ q ∈ qs (V t), bytes s.1 = q
      · rw [if_pos h]
        obtain ⟨q, hq, he⟩ := h
        have := Finset.single_le_sum (f := fun q : Bytes => (if bytes s.1 = q then (1 : ℚ) else 0))
          (fun _ _ => by split <;> norm_num) (List.mem_toFinset.mpr hq)
        simpa only [if_pos he] using this
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    calc _ ≤ mean (fun s : NZ => ∑ q ∈ (qs (V t)).toFinset,
            (if bytes s.1 = q then (1 : ℚ) else 0)) := FS.mean_mono pt
      _ = ∑ q ∈ (qs (V t)).toFinset, mean (fun s : NZ => if bytes s.1 = q then (1 : ℚ) else 0) := by
          simp only [mean, Finset.sum_div]
          rw [Finset.sum_comm]
      _ ≤ ∑ q ∈ (qs (V t)).toFinset, 1 / ((2 : ℚ)^256 - 1) :=
          Finset.sum_le_sum (fun q _ => nz_seed_guess q)
      _ ≤ (K : ℚ) / ((2 : ℚ)^256 - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have h1 : ((qs (V t)).toFinset.card : ℚ) ≤ K :=
            Nat.cast_le.mpr ((List.toFinset_card_le _).trans (hK _))
          have h2 := card_NZ_pos
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right h1 h2.le
  calc _ ≤ mean (fun _ : Fin N → NZ => (K : ℚ) / ((2 : ℚ)^256 - 1)) := FS.mean_mono inner
    _ = _ := mean_const _

#print axioms saltFrame_eq_realInput
#print axioms realAddr_injective
#print axioms realAddr_family_injective
#print axioms touch_real_imp_seed_guess
#print axioms nz_seeds_not_injective
#print axioms nz_attempt_seeds_not_injective
#print axioms adaptive_seed_guess
end AspisRR.RoundSalt2
end
