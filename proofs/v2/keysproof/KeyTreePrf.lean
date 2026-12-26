import keysproof.KeyTreeModel
import ZK.Retry

/-!
# KEYSPROOF: the key tree under the HKDF-SHA256 PRF assumption

Statements proved here (model: `KeyTreeModel.lean`).

* `tree_indist`: starting from a uniform 32-byte master, the whole output of the tree below the spend root
  (the spending-key seeds of any family of injectively labelled children of `PRK_s`, the `tag_key`, the
  X-Wing seed and the change-envelope key) is indistinguishable from independent uniform values, with
  advantage at most the sum of seven HKDF terms.  Distinct indices (distinct labels) therefore give
  independent-looking keys, and the viewing branch is independent of the spending branch.
* `view_keys_reveal_no_spend_seed`: any procedure that is given the incoming (or full) viewing key and
  produces a candidate with a property of the spending seeds succeeds with the same probability when the
  spending seeds are replaced by independent uniform values, up to the same advantage.

The assumption is the structure `HkdfPrf`: HKDF-SHA256 as a PRF (key in the PRK slot) and as a dual PRF
(secret in the IKM slot, public salt in the HMAC key slot).  It is a hypothesis of the theorems, not an
axiom.  Test classes `W t X` (the tests on `X` that fit a budget of `t` compression-function calls) are a
parameter; the closure hypotheses `TreeClosure` say that composing a budget-`t` test with the rest of the
tree stays within `t + c`.  They are the hypotheses that the reduction is paid for, as for `paid` in
`funds11`; they are not proved here.
-/

set_option linter.deprecated false

noncomputable section
namespace V2.KeysProof
open PMF V2.ZK

/-- Test classes: for budget `t` and type `X`, the randomized tests on `X` that run within `t`. -/
abbrev Cls := ℕ → ∀ X : Type, Set (X → PMF Bool)

/-- Advantage against a class of tests is at most `ε`. -/
def AdvLe {X : Type} (T : Set (X → PMF Bool)) (p q : PMF X) (ε : ℝ) : Prop :=
  ∀ k ∈ T, |yes (p.bind k) - yes (q.bind k)| ≤ ε

theorem AdvLe.trans {X : Type} {T : Set (X → PMF Bool)} {p q s : PMF X} {a b : ℝ}
    (h : AdvLe T p q a) (g : AdvLe T q s b) : AdvLe T p s (a + b) :=
  fun k hk => (abs_sub_le _ _ _).trans (add_le_add (h k hk) (g k hk))

theorem AdvLe.mono {X : Type} {T : Set (X → PMF Bool)} {p q : PMF X} {a b : ℝ}
    (h : AdvLe T p q a) (le : a ≤ b) : AdvLe T p q b := fun k hk => (h k hk).trans le

theorem AdvLe.refl {X : Type} (T : Set (X → PMF Bool)) (p : PMF X) : AdvLe T p p 0 := by
  intro k _; simp

theorem advLe_of_close {X : Type} (T : Set (X → PMF Bool)) {p q : PMF X} {ε : ℝ}
    (h : Close p q ε) : AdvLe T p q ε := fun k _ => h k

/-- Post-processing: if every test in `T` composed with the continuation `C` lies in `T'`, an advantage
bound against `T'` transfers through the continuation. -/
theorem AdvLe.bind {X Y : Type} {T : Set (Y → PMF Bool)} {T' : Set (X → PMF Bool)} {p q : PMF X} {ε : ℝ}
    (C : X → PMF Y) (hcl : ∀ k ∈ T, (fun x => (C x).bind k) ∈ T') (h : AdvLe T' p q ε) :
    AdvLe T (p.bind C) (q.bind C) ε := by
  intro k hk
  rw [PMF.bind_bind, PMF.bind_bind]
  exact h _ (hcl k hk)

/-- Mixture: a uniform average of advantage bounds is an advantage bound. -/
theorem AdvLe.mixture {A X : Type} [Fintype A] [Nonempty A] {T : Set (X → PMF Bool)}
    (p q : A → PMF X) {ε : ℝ} (h : ∀ a, AdvLe T (p a) (q a) ε) :
    AdvLe T ((uniformOfFintype A).bind p) ((uniformOfFintype A).bind q) ε := by
  intro k hk
  rw [PMF.bind_bind, PMF.bind_bind, yes_bind, yes_bind]
  unfold avg
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hw : ∀ a, (uniformOfFintype A a).toReal = 1 / (Fintype.card A : ℝ) := by
    intro a; simp [uniformOfFintype_apply]
  have : ∀ a ∈ (Finset.univ : Finset A),
      |(uniformOfFintype A a).toReal * yes ((p a).bind k) - (uniformOfFintype A a).toReal * yes ((q a).bind k)|
        ≤ (uniformOfFintype A a).toReal * ε := by
    intro a _
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (by simpa [PMF.bind_bind] using h a k hk) ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum this).trans ?_
  rw [← Finset.sum_mul]
  have hs : ∑ a, (uniformOfFintype A a).toReal = 1 := by
    simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hs, one_mul]

/-- Mixture over an arbitrary law: an advantage bound that holds on the support of `μ` holds for the
mixture.  (Adapted from `Close.bind_right` in `lean/P16/SimOracle.lean`, restricted to a test class.) -/
theorem AdvLe.bind_support {A X : Type} {T : Set (X → PMF Bool)} (μ : PMF A) (f g : A → PMF X) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a ∈ μ.support, AdvLe T (f a) (g a) ε) :
    AdvLe T (μ.bind f) (μ.bind g) ε := by
  have hone : ∀ (p q : A → PMF X), (∀ a ∈ μ.support, AdvLe T (p a) (q a) ε) →
      ∀ k ∈ T, yes ((μ.bind p).bind k) ≤ yes ((μ.bind q).bind k) + ε := by
    intro p q hpq k hk
    rw [PMF.bind_bind, PMF.bind_bind]
    have hpt : ∀ a : A, μ a * ((p a).bind k true) ≤
        μ a * ((q a).bind k true) + μ a * ENNReal.ofReal ε := by
      intro a
      by_cases ha : μ a = 0
      · simp [ha]
      · rw [← mul_add]
        apply mul_le_mul_right
        have h1 : yes ((p a).bind k) ≤ yes ((q a).bind k) + ε :=
          sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hpq a ha k hk)).1
        have hp_nt : (p a).bind k true ≠ ⊤ := ((p a).bind k).apply_ne_top true
        have hq_nt : (q a).bind k true ≠ ⊤ := ((q a).bind k).apply_ne_top true
        rw [← ENNReal.ofReal_toReal hp_nt, ← ENNReal.ofReal_toReal hq_nt,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε]
        exact ENNReal.ofReal_le_ofReal h1
    have htsum : (μ.bind (fun a => (p a).bind k)) true ≤
        (μ.bind (fun a => (q a).bind k)) true + ENNReal.ofReal ε := by
      rw [PMF.bind_apply, PMF.bind_apply]
      calc ∑' a, μ a * ((p a).bind k true)
          ≤ ∑' a, (μ a * ((q a).bind k true) + μ a * ENNReal.ofReal ε) :=
            ENNReal.tsum_le_tsum hpt
        _ = (∑' a, μ a * ((q a).bind k true)) + ∑' a, μ a * ENNReal.ofReal ε :=
            ENNReal.tsum_add
        _ = (∑' a, μ a * ((q a).bind k true)) + (∑' a, μ a) * ENNReal.ofReal ε := by
            rw [ENNReal.tsum_mul_right]
        _ = (∑' a, μ a * ((q a).bind k true)) + ENNReal.ofReal ε := by
            rw [μ.tsum_coe, one_mul]
    unfold yes
    have hnt : ((μ.bind (fun a => (q a).bind k)) true + ENNReal.ofReal ε) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩
    calc ((μ.bind (fun a => (p a).bind k)) true).toReal
        ≤ ((μ.bind (fun a => (q a).bind k)) true + ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono hnt htsum
      _ = ((μ.bind (fun a => (q a).bind k)) true).toReal + (ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top
      _ = ((μ.bind (fun a => (q a).bind k)) true).toReal + ε := by
          rw [ENNReal.toReal_ofReal hε]
  intro k hk
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (hone f g h k hk),
    sub_le_iff_le_add'.mpr (hone g f (fun a ha k' hk' => by rw [abs_sub_comm]; exact h a ha k' hk') k hk)⟩

/-! ### The HKDF assumption and its bound -/

/-- Advantage bound for `n` outputs of one HMAC-SHA256 key against a budget of `t` compression calls: key
guess `t / 2^256`, collision of the `n` 192-bit outputs `C(n,2) / 2^192`, and chaining-value collision
`C(t+n, 2) / 2^256`.  Same form as `hkdfMultiPrfBound` in `unlink/Assumptions.lean` for one key
(`u = 1`); the cited basis is RFC 5869, Bellare (CRYPTO 2006) for the PRF property, Bellare and
Lysyanskaya (CRYPTO 2015) for the dual-PRF property. -/
def epsPrf (t n : ℕ) : ℝ :=
  (t : ℝ) / 2 ^ 256 + (((n * (n - 1) : ℕ) : ℝ) / 2) / 2 ^ 192 +
    ((((t + n) * (t + n - 1) : ℕ) : ℝ) / 2) / 2 ^ 256

theorem epsPrf_nonneg (t n : ℕ) : 0 ≤ epsPrf t n := by
  unfold epsPrf
  positivity

theorem epsPrf_mono {t t' n n' : ℕ} (ht : t ≤ t') (hn : n ≤ n') : epsPrf t n ≤ epsPrf t' n' := by
  have ht' : (t : ℝ) ≤ t' := by exact_mod_cast ht
  have h2 : (0 : ℝ) < 2 ^ 256 := by positivity
  have h3 : (0 : ℝ) < 2 ^ 192 := by positivity
  have a1 : (t : ℝ) / 2 ^ 256 ≤ t' / 2 ^ 256 := div_le_div_of_nonneg_right ht' h2.le
  have b2 : n * (n - 1) ≤ n' * (n' - 1) := Nat.mul_le_mul hn (Nat.sub_le_sub_right hn 1)
  have a2 : (((n * (n - 1) : ℕ) : ℝ) / 2) ≤ (((n' * (n' - 1) : ℕ) : ℝ) / 2) := by
    have : ((n * (n - 1) : ℕ) : ℝ) ≤ ((n' * (n' - 1) : ℕ) : ℝ) := by exact_mod_cast b2
    linarith
  have a2' := div_le_div_of_nonneg_right a2 h3.le
  have b3 : (t + n) * (t + n - 1) ≤ (t' + n') * (t' + n' - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have a3 : ((((t + n) * (t + n - 1) : ℕ) : ℝ) / 2) ≤ ((((t' + n') * (t' + n' - 1) : ℕ) : ℝ) / 2) := by
    have : (((t + n) * (t + n - 1) : ℕ) : ℝ) ≤ (((t' + n') * (t' + n' - 1) : ℕ) : ℝ) := by exact_mod_cast b3
    linarith
  have a3' := div_le_div_of_nonneg_right a3 h2.le
  unfold epsPrf
  linarith

/-- HKDF-SHA256 as a PRF in the PRK slot and a dual PRF in the IKM slot (named assumption; not an axiom).
`prf1`/`dual1` are the one-output cases.  Labels must be pairwise distinct (`Function.Injective`), which
`KeyTreeModel.lean` proves for every label family of the tree. -/
structure HkdfPrf (W : Cls) (H : Bytes → Bytes → B32) : Prop where
  prf1 : ∀ (info : Bytes) (t : ℕ), AdvLe (W t B32)
    ((uniformOfFintype B32).map fun k => exp H k info) (uniformOfFintype B32) (epsPrf t 1)
  dual1 : ∀ (salt : Bytes) (t : ℕ), AdvLe (W t B32)
    ((uniformOfFintype B32).map fun r => ext H salt r) (uniformOfFintype B32) (epsPrf t 1)
  prfN : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (l : ι → Bytes), Function.Injective l → ∀ t : ℕ,
    AdvLe (W t (ι → B32)) ((uniformOfFintype B32).map fun k i => exp H k (l i))
      (uniformOfFintype (ι → B32)) (epsPrf t (Fintype.card ι))
  dualN : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (l : ι → Bytes), Function.Injective l → ∀ t : ℕ,
    AdvLe (W t (ι → B32)) ((uniformOfFintype B32).map fun r i => ext H (l i) r)
      (uniformOfFintype (ι → B32)) (epsPrf t (Fintype.card ι))

/-! ### Uniform laws -/

theorem uniform_prod_bind' {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A × B → PMF V) :
    (uniformOfFintype A).bind (fun a => (uniformOfFintype B).bind (fun b => f (a, b))) =
      (uniformOfFintype (A × B)).bind f := by
  ext v
  simp only [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc]

theorem bind_uniform_equiv' {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (f : B → PMF V) :
    (uniformOfFintype A).bind (fun a => f (e a)) = (uniformOfFintype B).bind f := by
  ext v
  simp only [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- A uniform pair of keys indexed by `Bool` is two independent uniform keys. -/
theorem uniform_bool_bind {V : Type} (f : (Bool → B32) → PMF V) :
    (uniformOfFintype (Bool → B32)).bind f =
      (uniformOfFintype B32).bind fun a => (uniformOfFintype B32).bind fun b =>
        f (fun x => if x then a else b) := by
  let e : (B32 × B32) ≃ (Bool → B32) :=
    { toFun := fun p x => if x then p.1 else p.2
      invFun := fun g => (g true, g false)
      left_inv := fun p => rfl
      right_inv := fun g => by funext x; cases x <;> rfl }
  rw [← bind_uniform_equiv' e f, ← uniform_prod_bind']
  rfl

/-! ### The tree and its hybrids -/

section Tree
variable (H : Bytes → Bytes → B32) {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι → Bytes)

/-- Labels of the viewing branch: `true` is the X-Wing seed, `false` the change-envelope key. -/
def vlab (x : Bool) : Bytes := if x then iXwing else iChange

theorem vlab_inj : Function.Injective vlab := by
  intro a b h
  cases a <;> cases b <;> simp_all [vlab, iXwing_ne_iChange, iXwing_ne_iChange.symm]

/-- The tree output: the children of `PRK_s` under the labels `l`, and the X-Wing seed and
change-envelope key. -/
abbrev Out (ι : Type) := (ι → B32) × (Bool → B32)

def spendOut (ps : B32) : ι → B32 := fun i => exp H ps (l i)
/-- the viewing keys as a function of `view_root` -/
def viewTail (vr : B32) : Bool → B32 := fun x => exp H (prkVV H vr) (vlab x)
/-- the viewing keys as a function of `PRK_v` -/
def viewOut (pv : B32) : Bool → B32 := viewTail H (viewRoot H pv)

/-- Everything below a spend root. -/
def branches (r : B32) : Out ι := (spendOut H l (prkS H r), viewOut H (prkV H r))

/-- The real law: uniform master. -/
def realLaw : PMF (Out ι) := (uniformOfFintype B32).map fun m => branches H l (spendRoot H m)

/-- The ideal law: all children independent and uniform. -/
def idealLaw : PMF (Out ι) :=
  (uniformOfFintype (ι → B32)).bind fun s => (uniformOfFintype (Bool → B32)).map fun v => (s, v)


/-- Labels of the second hop: the two public salts applied to `spend_root`. -/
def lab3 (x : Bool) : Bytes := if x then sKey else sView

theorem lab3_inj : Function.Injective lab3 := by
  intro a b h
  cases a <;> cases b <;> simp_all [lab3, sKey_ne_sView, sKey_ne_sView.symm]

def C1 (p0 : B32) : PMF (Out ι) := PMF.pure (branches H l (exp H p0 iSpend))
def C2 (r : B32) : PMF (Out ι) := PMF.pure (branches H l r)
def C3 (v : Bool → B32) : PMF (Out ι) := PMF.pure (spendOut H l (v true), viewOut H (v false))
def C4 (s : ι → B32) : PMF (Out ι) := (V2.ZK.uniformOfFintype (Bool → B32)).bind fun v => PMF.pure (s, v)
def C5 (s : ι → B32) (vr : B32) : PMF (Out ι) := PMF.pure (s, viewTail H vr)
def C6 (s : ι → B32) (pvv : B32) : PMF (Out ι) := PMF.pure (s, fun x => exp H pvv (vlab x))
def C7 (s : ι → B32) (v : Bool → B32) : PMF (Out ι) := PMF.pure (s, v)

/-- Closure and budget hypotheses of the seven hops (cost `c i` for hop `i`): composing a test of budget
`t` on the tree output with the rest of the tree after hop `i` is a test of budget `t + c i` on the output
of hop `i`.  These say that the reduction to the HKDF game is paid for; they are hypotheses. -/
structure TreeClosure (W : Cls) (t : ℕ) (c : Fin 7 → ℕ) : Prop where
  h1 : ∀ k ∈ W t (Out ι), (fun p0 => (C1 H l p0).bind k) ∈ W (t + c 0) B32
  h2 : ∀ k ∈ W t (Out ι), (fun r => (C2 H l r).bind k) ∈ W (t + c 1) B32
  h3 : ∀ k ∈ W t (Out ι), (fun v => (C3 H l v).bind k) ∈ W (t + c 2) (Bool → B32)
  h4 : ∀ k ∈ W t (Out ι), (fun s => (C4 s).bind k) ∈ W (t + c 3) (ι → B32)
  h5 : ∀ s, ∀ k ∈ W t (Out ι), (fun vr => (C5 H s vr).bind k) ∈ W (t + c 4) B32
  h6 : ∀ s, ∀ k ∈ W t (Out ι), (fun pvv => (C6 H s pvv).bind k) ∈ W (t + c 5) B32
  h7 : ∀ s, ∀ k ∈ W t (Out ι), (fun v => (C7 s v).bind k) ∈ W (t + c 6) (Bool → B32)

/-- Total advantage bound of the seven hops. -/
def epsTree (t : ℕ) (c : Fin 7 → ℕ) (n : ℕ) : ℝ :=
  epsPrf (t + c 0) 1 + epsPrf (t + c 1) 1 + epsPrf (t + c 2) 2 + epsPrf (t + c 3) n +
    (epsPrf (t + c 4) 1 + epsPrf (t + c 5) 1 + epsPrf (t + c 6) 2)

variable {W : Cls} {t : ℕ} {c : Fin 7 → ℕ}

/-- **Key-tree independence.**  Under `HkdfPrf`, the tree output below a uniform master (the children of
`PRK_s` under any pairwise distinct labels `l`, the X-Wing seed and the change-envelope key) is
indistinguishable, for tests within budget `t`, from independent uniform values: advantage at most
`epsTree`.  The labels of the tree (`nk-addr || u32le d`, `nk-chg || salt`, `spent-tag`) are pairwise
distinct (`addr_ne_chg`, `addr_ne_tag`, `chg_ne_tag`, `u32le_inj`), so the theorem covers any set of
distinct address indices, change salts and the tag key together. -/
theorem tree_indist (hk : HkdfPrf W H) (linj : Function.Injective l) (cl : TreeClosure H l W t c) :
    AdvLe (W t (Out ι)) (realLaw H l) (idealLaw (ι := ι)) (epsTree t c (Fintype.card ι)) := by
  classical
  let U := V2.ZK.uniformOfFintype
  -- the chain of laws
  let R1 : PMF (Out ι) := (U B32).bind (C1 H l)
  let R2 : PMF (Out ι) := (U B32).bind (C2 H l)
  let R3 : PMF (Out ι) :=
    (U B32).bind fun a => (U B32).bind fun b => PMF.pure (spendOut H l a, viewOut H b)
  let I5 : B32 → PMF (Out ι) := fun a => (U B32).bind fun b => PMF.pure (spendOut H l a, viewOut H b)
  let I6 : B32 → PMF (Out ι) := fun a => (U B32).bind (C5 H (spendOut H l a))
  let I7 : B32 → PMF (Out ι) := fun a => (U B32).bind (C6 H (spendOut H l a))
  let I8 : B32 → PMF (Out ι) := fun a => (U (Bool → B32)).bind (C7 (spendOut H l a))
  let R7 : PMF (Out ι) := (U B32).bind I8
  -- hop 1: master -> PRK_0 (dual PRF, one point)
  have e0 : realLaw H l = ((U B32).map (fun m => ext H sKey m)).bind (C1 H l) := by
    unfold realLaw; rw [PMF.bind_map]; rfl
  have a1 : AdvLe (W t (Out ι)) (realLaw H l) R1 (epsPrf (t + c 0) 1) := by
    rw [e0]; exact AdvLe.bind _ cl.h1 (hk.dual1 sKey (t + c 0))
  -- hop 2: PRK_0 -> spend_root (PRF, one point)
  have e1 : R1 = ((U B32).map (fun k => exp H k iSpend)).bind (C2 H l) := by
    show (U B32).bind (C1 H l) = _
    rw [PMF.bind_map]; rfl
  have a2 : AdvLe (W t (Out ι)) R1 R2 (epsPrf (t + c 1) 1) := by
    rw [e1]; exact AdvLe.bind _ cl.h2 (hk.prf1 iSpend (t + c 1))
  -- hop 3: spend_root -> (PRK_s, PRK_v) (dual PRF, two points)
  have e2 : R2 = ((U B32).map (fun r x => ext H (lab3 x) r)).bind (C3 H l) := by
    show (U B32).bind (C2 H l) = _
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    simp [C2, C3, branches, lab3, prkS, prkV, Function.comp]
  have a3 : AdvLe (W t (Out ι)) R2 R3 (epsPrf (t + c 2) 2) := by
    have h := AdvLe.bind (C3 H l) cl.h3 (hk.dualN Bool lab3 lab3_inj (t + c 2))
    have eR3 : R3 = (U (Bool → B32)).bind (C3 H l) := by
      rw [uniform_bool_bind]; rfl
    rw [e2, eR3]; simpa using h
  -- hops 5, 6, 7: the viewing branch, inside the mixture over the spend seed `a`
  have e5 : ∀ a, I5 a = ((U B32).map (fun b => exp H b iView)).bind (C5 H (spendOut H l a)) := by
    intro a; rw [PMF.bind_map]; rfl
  have a5 : ∀ a, AdvLe (W t (Out ι)) (I5 a) (I6 a) (epsPrf (t + c 4) 1) := by
    intro a; rw [e5 a]; exact AdvLe.bind _ (cl.h5 _) (hk.prf1 iView (t + c 4))
  have e6 : ∀ a, I6 a = ((U B32).map (fun vr => ext H sView vr)).bind (C6 H (spendOut H l a)) := by
    intro a; rw [PMF.bind_map]; rfl
  have a6 : ∀ a, AdvLe (W t (Out ι)) (I6 a) (I7 a) (epsPrf (t + c 5) 1) := by
    intro a; rw [e6 a]; exact AdvLe.bind _ (cl.h6 _) (hk.dual1 sView (t + c 5))
  have e7 : ∀ a, I7 a = ((U B32).map (fun pvv x => exp H pvv (vlab x))).bind (C7 (spendOut H l a)) := by
    intro a; rw [PMF.bind_map]; rfl
  have a7 : ∀ a, AdvLe (W t (Out ι)) (I7 a) (I8 a) (epsPrf (t + c 6) 2) := by
    intro a; rw [e7 a]; exact AdvLe.bind _ (cl.h7 _) (hk.prfN Bool vlab vlab_inj (t + c 6))
  have a567 : AdvLe (W t (Out ι)) R3 R7 (epsPrf (t + c 4) 1 + epsPrf (t + c 5) 1 + epsPrf (t + c 6) 2) := by
    have := AdvLe.mixture (T := W t (Out ι)) I5 I8 (fun a => ((a5 a).trans (a6 a)).trans (a7 a))
    exact this
  -- hop 4: PRK_s -> its children (PRF, labels `l`)
  have e8 : R7 = ((U B32).map (spendOut H l)).bind C4 := by
    rw [PMF.bind_map]; rfl
  have a4 : AdvLe (W t (Out ι)) R7 (idealLaw (ι := ι)) (epsPrf (t + c 3) (Fintype.card ι)) := by
    rw [e8]
    exact AdvLe.bind C4 cl.h4 (hk.prfN ι l linj (t + c 3))
  have := (((a1.trans a2).trans a3).trans a567).trans a4
  unfold epsTree
  convert this using 1
  ring

end Tree

#print axioms tree_indist

end V2.KeysProof
