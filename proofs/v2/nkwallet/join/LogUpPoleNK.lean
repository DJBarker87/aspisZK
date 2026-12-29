import Priv.P15.FreeDisjoint
import Priv.P15.NonVacuity
import Priv.P14.Owner
import nkwallet.join.ProverMerkleNK

noncomputable section
namespace V2.ProverRefine2.NK
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK V2.ZK.Honest V2.ZK.Concrete
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK.P15
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-! ## Zero-loss LogUp skip-on-pole proof (`ValidPayment` and `campaignPrivacy` for `rustActOf`)

In `crates/aspis-statement/src/pool_v1/f5w24_copy.rs:748-768` (`build_copy_helper_f5w24`),
the pinned V2-PIN-1 Rust prover builds each LogUp copy helper column by iterating over the
133 copy links and, for each enabled link:
- computing `pd = chi - p_ep` and adding `pd⁻¹` to `helper[prow]` if `pd ≠ 0` (skipping on pole);
- computing `cd = chi - c_ep` and subtracting `cd⁻¹` from `helper[crow]` if `cd ≠ 0` (skipping on pole).

This module defines `rustActOf` matching that exact skip-on-pole rule and proves
`validPayment_of_valid_rustSkipOnPole` universally over all `x : V M 8250` and all copy challenges
`z : IOP.Challenges F` — including all denominator-pole challenges `pd = 0` or `cd = 0` and `z.2 = 0` —
with **zero** statistical distance loss. Consequently, `campaignPrivacy` and `ownerPrivacy130`
hold directly for `rustActOf` at the exact `130.242762`-bit campaign bound (`n = 2^20`), with no
`< 2^(-147)` per-payment pole term to charge.
-/

/-- Explicit skip-on-pole inversion matching `if pd != Quintic::ZERO { ... pd.try_inv() }`. -/
def rustSkipInv (d : F) : F :=
  if d = 0 then 0 else d⁻¹

theorem rustSkipInv_eq_inv (d : F) : rustSkipInv d = d⁻¹ := by
  unfold rustSkipInv
  split_ifs with h
  · rw [h, inv_zero]
  · rfl

/-- Single-link contribution under Rust's skip-on-pole rule. -/
def rustSkipTerm (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (i : Link) (f : Payment.Edge → Payment.Endpoint) : F :=
  if Payment.enabled s i then
    rustSkipInv (z.2 - (Payment.pattern a i (f (Payment.edge i))).eval z.1)
  else 0

theorem rustSkipTerm_eq_term (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (i : Link) (f : Payment.Edge → Payment.Endpoint) :
    rustSkipTerm s a z i f = Payment.term s a z i f := by
  unfold rustSkipTerm Payment.term
  rw [rustSkipInv_eq_inv]

/-- Explicit sanity check matching `copy_helper_double_pole_skips`: when a link hits a
denominator pole (`z.2 - ep = 0`), `rustSkipTerm` contributes `0` without inverting `0`. -/
theorem rustSkipTerm_pole_zero (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (i : Link) (f : Payment.Edge → Payment.Endpoint)
    (hpole : z.2 - (Payment.pattern a i (f (Payment.edge i))).eval z.1 = 0) :
    rustSkipTerm s a z i f = 0 := by
  unfold rustSkipTerm rustSkipInv
  rw [hpole]
  simp

/-- Logical-row helper value computed by `build_copy_helper_f5w24`: sum of `+pd⁻¹` over enabled
producer links touching `r` with `pd ≠ 0`, minus sum of `cd⁻¹` over enabled consumer links
touching `r` with `cd ≠ 0`. -/
def rustHelperRow (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F) (r : ℕ) : F :=
  (∑ i : Link, if (Payment.Edge.src (Payment.edge i)).r = r then
      rustSkipTerm s a z i Payment.Edge.src else 0) -
  (∑ i : Link, if (Payment.Edge.dst (Payment.edge i)).r = r then
      rustSkipTerm s a z i Payment.Edge.dst else 0)

private theorem sum_links_eq_pair_side (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    {f : Payment.Edge → Payment.Endpoint} (side : Payment.Side f) (r : ℕ) :
    (∑ i : Link, if (f (Payment.edge i)).r = r then rustSkipTerm s a z i f else 0) =
      Payment.share s a z r f 0 + Payment.share s a z r f 1 := by
  unfold Payment.share
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rustSkipTerm_eq_term]
  have hslot := (Payment.usedSide side i).2.1
  rcases (show (f (Payment.edge i)).slot = 0 ∨ (f (Payment.edge i)).slot = 1 by omega) with h0 | h1
  · by_cases hr : (f (Payment.edge i)).r = r <;> simp [hr, h0]
  · by_cases hr : (f (Payment.edge i)).r = r <;> simp [hr, h1]

theorem rustHelperRow_eq_pair (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (i : IOP.Row) :
    rustHelperRow s a z (Payment.readRow i) =
      Payment.pair s a z Payment.Edge.src i - Payment.pair s a z Payment.Edge.dst i := by
  unfold rustHelperRow Payment.pair
  rw [sum_links_eq_pair_side s a z (.inl rfl) (Payment.readRow i),
      sum_links_eq_pair_side s a z (.inr rfl) (Payment.readRow i)]

/-- Active-row index bijection helpers (matching `Priv/P15/FreeDisjoint.lean`). -/
def rustActiveIdx (k : Fin 207) : Fin 1024 :=
  ⟨Concrete.column (fun j => !Concrete.inactive j) k.val,
    (Concrete.column_spec (fun j => !Concrete.inactive j) k.val).1⟩

theorem rustActiveIdx_active (k : Fin 207) :
    Concrete.inactive (rustActiveIdx k).val = false := by
  have lt : k.val < ((List.range 1024).filter (fun j => !Concrete.inactive j)).length :=
    k.isLt.trans_eq Concrete.activeSize.symm
  have hmem := List.getElem_mem (l := (List.range 1024).filter (fun j => !Concrete.inactive j)) lt
  have hfl := (List.mem_filter.mp hmem).2
  have heq : (rustActiveIdx k).val =
      ((List.range 1024).filter (fun j => !Concrete.inactive j))[k.val]'lt := by
    unfold rustActiveIdx Concrete.column
    simp only [List.getElem?_eq_getElem lt, Option.getD_some]
  rw [heq]
  simpa using hfl

theorem rustActiveIdx_inj : Function.Injective rustActiveIdx := by
  intro k₁ k₂ heq
  have hnodup : ((List.range 1024).filter (fun j => !Concrete.inactive j)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hlt1 : k₁.val < ((List.range 1024).filter (fun j => !Concrete.inactive j)).length :=
    k₁.isLt.trans_eq Concrete.activeSize.symm
  have hlt2 : k₂.val < ((List.range 1024).filter (fun j => !Concrete.inactive j)).length :=
    k₂.isLt.trans_eq Concrete.activeSize.symm
  have hv := congrArg Fin.val heq
  unfold rustActiveIdx Concrete.column at hv
  simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some] at hv
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hv)

theorem rustActiveIdx_surj (j : Fin 1024) (hj : Concrete.inactive j.val = false) :
    ∃ k : Fin 207, rustActiveIdx k = j := by
  obtain ⟨k, hk⟩ := Concrete.member Concrete.activeSize j.isLt (by simp [hj])
  exact ⟨k, Fin.ext hk⟩

def rustActiveRow (k : Fin 207) : IOP.Row := Payment.number.symm (rustActiveIdx k)

theorem rustActiveRow_inj : Function.Injective rustActiveRow :=
  fun _ _ h => rustActiveIdx_inj (Payment.number.symm.injective h)

/-- Single copy-helper column restricted to the 207 active rows under Rust's skip-on-pole rule. -/
def rustHelperOne (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (k : Fin 207) : F :=
  rustHelperRow s a z (Payment.readRow (rustActiveRow k))

/-- Dual copy-helper `ActiveFn` implementing Rust's `build_copy_helper_f5w24` skip-on-pole rule
for both `(H1, H2)` helpers across all 414 active entries. -/
def rustActOf (s : Payment.Statement) (t : IOP.Witness M) : ActiveFn :=
  fun _ z k =>
    let a := Payment.base (realTrace t 0 0)
    if h : k.val < 207 then
      rustHelperOne s a z.1 ⟨k.val, h⟩
    else
      rustHelperOne s a z.2 ⟨k.val - 207, by omega⟩

/-- Local slot law: requires only that the single slot denominator `(slots s a r f j z).1` is
nonzero, with NO global `guard ≠ 0` hypothesis (so poles on other rows do not interfere). -/
theorem slotLaw_local (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    {f : Payment.Edge → Payment.Endpoint} (side : Payment.Side f) (r j : ℕ)
    (hnz : (Payment.slots s a r f j z).1 ≠ 0) :
    (Payment.slots s a r f j z).2 =
      Payment.share s a z r f j * (Payment.slots s a r f j z).1 := by
  let keys := Finset.univ.filter fun i : Link => (f (Payment.edge i)).r = r ∧ (f (Payment.edge i)).slot = j
  have eq : Payment.share s a z r f j = ∑ i ∈ keys, Payment.term s a z i f :=
    (Finset.sum_filter _ _).symm
  rw [eq]
  unfold Payment.slots at hnz ⊢
  change z.2 - (∑ i ∈ keys, _) ≠ 0 at hnz
  change (∑ i ∈ keys, _) = _ * (z.2 - (∑ i ∈ keys, _))
  by_cases ne : keys.Nonempty
  · obtain ⟨i, hi⟩ := ne
    have one : keys = {i} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hi, fun k hk => ?_⟩
      obtain ⟨e, b⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨c, d⟩ := (Finset.mem_filter.mp hi).2
      exact Payment.unique side (e.trans c.symm) (b.trans d.symm)
    simp only [one, Finset.sum_singleton] at hnz ⊢
    unfold Payment.term
    split
    · exact (inv_mul_cancel₀ hnz).symm
    · exact (zero_mul _).symm
  · simp only [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty, zero_mul]

/-- Unconditional row-wise copy-lane vanishing for `rustHelperOne`: holds for EVERY challenge
`z : F × F` (including every denominator pole and `z.2 = 0`), because any local pole annihilates
the cleared-denominator prefactor `pd * cd` in `Payment.copyLane`, while every non-pole row
satisfies `slotLaw_local` on all four slots. -/
theorem rustHelperOne_copyLane (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (k : Fin 207) :
    Payment.copyLane s a (Payment.readRow (rustActiveRow k)) z (rustHelperOne s a z k) = 0 := by
  unfold rustHelperOne
  rw [rustHelperRow_eq_pair]
  unfold Payment.copyLane
  dsimp only
  set u := Payment.slots s a (Payment.readRow (rustActiveRow k)) Payment.Edge.src 0 z
  set v := Payment.slots s a (Payment.readRow (rustActiveRow k)) Payment.Edge.src 1 z
  set x := Payment.slots s a (Payment.readRow (rustActiveRow k)) Payment.Edge.dst 0 z
  set y := Payment.slots s a (Payment.readRow (rustActiveRow k)) Payment.Edge.dst 1 z
  by_cases hzero : (u.1 * v.1) * (x.1 * y.1) = 0
  · rw [hzero, zero_mul]
  · have hpd : u.1 * v.1 ≠ 0 := (mul_ne_zero_iff.mp hzero).1
    have hcd : x.1 * y.1 ≠ 0 := (mul_ne_zero_iff.mp hzero).2
    have hu1 : u.1 ≠ 0 := (mul_ne_zero_iff.mp hpd).1
    have hv1 : v.1 ≠ 0 := (mul_ne_zero_iff.mp hpd).2
    have hx1 : x.1 ≠ 0 := (mul_ne_zero_iff.mp hcd).1
    have hy1 : y.1 ≠ 0 := (mul_ne_zero_iff.mp hcd).2
    have hu := slotLaw_local s a z (.inl rfl) (Payment.readRow (rustActiveRow k)) 0 hu1
    have hv := slotLaw_local s a z (.inl rfl) (Payment.readRow (rustActiveRow k)) 1 hv1
    have hx := slotLaw_local s a z (.inr rfl) (Payment.readRow (rustActiveRow k)) 0 hx1
    have hy := slotLaw_local s a z (.inr rfl) (Payment.readRow (rustActiveRow k)) 1 hy1
    unfold Payment.pair
    rw [hu, hv, hx, hy]
    ring

/-- Unconditional helper-column zero-sum for `rustHelperOne` on any trace satisfying the copy
equality (`∀ i, Payment.difference s a i = 0`): holds for EVERY challenge `z : F × F` (including
all denominator poles), because matching `(src, dst)` endpoints on an enabled link share the exact
same denominator `z.2 - ep` and therefore either both invert identically or both skip to `0`. -/
theorem rustHelperOne_sum (s : Payment.Statement) (a : Payment.BaseTrace)
    (hdiff : ∀ i : Link, Payment.difference s a i = 0) (z : F × F) :
    ∑ k : Fin 207, rustHelperOne s a z k = 0 := by
  have heq : ∀ k : Fin 207, rustHelperOne s a z k =
      Payment.pair s a z Payment.Edge.src (rustActiveRow k) -
      Payment.pair s a z Payment.Edge.dst (rustActiveRow k) :=
    fun k => rustHelperRow_eq_pair s a z (rustActiveRow k)
  simp_rw [heq]
  have hcut : (∑ k : Fin 207,
        (Payment.pair s a z Payment.Edge.src (rustActiveRow k) -
         Payment.pair s a z Payment.Edge.dst (rustActiveRow k))) =
      ∑ r : IOP.Row, Payment.cut (fun i =>
        Payment.pair s a z Payment.Edge.src i - Payment.pair s a z Payment.Edge.dst i) r := by
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image rustActiveRow) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun k₁ _ k₂ _ heq => rustActiveRow_inj heq)]
      apply Finset.sum_congr rfl
      intro k _
      unfold Payment.cut rustActiveRow
      simp only [Equiv.apply_symm_apply, rustActiveIdx_active, Bool.false_eq_true, ↓reduceIte]
    · intro r _ hr
      unfold Payment.cut
      by_cases hact : Concrete.inactive (Payment.number r).val = false
      · obtain ⟨k, hk⟩ := rustActiveIdx_surj (Payment.number r) hact
        exfalso; apply hr
        refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
        unfold rustActiveRow; rw [hk, Equiv.symm_apply_apply]
      · have ht : Concrete.inactive (Payment.number r).val = true := by
          cases h : Concrete.inactive (Payment.number r).val
          · exact absurd h hact
          · rfl
        simp only [ht, ↓reduceIte]
  rw [hcut]
  have hsplit : ∀ r : IOP.Row,
      Payment.cut (fun i => Payment.pair s a z Payment.Edge.src i - Payment.pair s a z Payment.Edge.dst i) r =
      Payment.cut (Payment.pair s a z Payment.Edge.src) r -
      Payment.cut (Payment.pair s a z Payment.Edge.dst) r := by
    intro r; unfold Payment.cut; split_ifs <;> simp
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Payment.sumPair s a z (.inl rfl), Payment.sumPair s a z (.inr rfl),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i _
  unfold Payment.term
  by_cases hen : Payment.enabled s i = true
  · simp only [hen, ↓reduceIte]
    have hdi := hdiff i
    unfold Payment.difference Payment.links at hdi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hen, ↓reduceIte] at hdi
    rw [sub_eq_zero.mp hdi, sub_self]
  · simp [hen]

private theorem scatter_rustActiveCol_eq (h0 h1 : Fin 207 → F) (b : Fin 2) (r : IOP.Row) :
    scatter activeCol (fun k : Fin 414 => if h : k.val < 207 then h0 ⟨k.val, h⟩ else h1 ⟨k.val - 207, by omega⟩)
      (atCol ⟨b.val, by omega⟩ (Payment.number r)) =
    if h : Concrete.inactive (Payment.number r).val = false then
      let k := (rustActiveIdx_surj (Payment.number r) h).choose
      if b = 0 then h0 k else h1 k
    else 0 := by
  rw [scatterAtBlock]
  by_cases hact : Concrete.inactive (Payment.number r).val = false
  · simp only [hact, ↓reduceDIte]
    let k0 := (rustActiveIdx_surj (Payment.number r) hact).choose
    have hk0 : rustActiveIdx k0 = Payment.number r := (rustActiveIdx_surj (Payment.number r) hact).choose_spec
    let idx : Fin 414 := ⟨207 * b.val + k0.val, by omega⟩
    have hhit : activeCol idx = atCol ⟨b.val, by omega⟩ (Payment.number r) := by
      apply Fin.ext
      have hdiv : idx.val / 207 = b.val := by change (207 * b.val + k0.val) / 207 = b.val; omega
      have hmod : idx.val % 207 = k0.val := by change (207 * b.val + k0.val) % 207 = k0.val; omega
      simp only [activeCol, atCol, hdiv, hmod]
      have := congrArg Fin.val hk0
      simp only [rustActiveIdx] at this
      omega
    rw [Finset.sum_eq_single idx]
    · simp only [hhit, ↓reduceIte]
      by_cases hb0 : b = 0
      · subst hb0
        have hlt : idx.val < 207 := by change 207 * 0 + k0.val < 207; omega
        simp only [hlt, ↓reduceDIte, ↓reduceIte]
        exact congrArg h0 (Fin.ext (by change 207 * 0 + k0.val = k0.val; omega))
      · have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.val ≠ 0 := fun h => hb0 (Fin.ext h); omega)
        subst hb1
        have hge : ¬ idx.val < 207 := by change ¬ (207 * 1 + k0.val < 207); omega
        simp only [hge, ↓reduceDIte, hb0, ↓reduceIte]
        exact congrArg h1 (Fin.ext (by change 207 * 1 + k0.val - 207 = k0.val; omega))
    · intro k _ hne
      have hne_col : activeCol k ≠ atCol ⟨b.val, by omega⟩ (Payment.number r) := by
        intro heq
        apply hne
        have hv := congrArg Fin.val heq
        have hlt := (Concrete.column_spec (fun m => !Concrete.inactive m) (k.val % 207)).1
        simp only [activeCol, atCol] at hv
        have hdiv : k.val / 207 = b.val := by omega
        have hcol : rustActiveIdx ⟨k.val % 207, Nat.mod_lt _ (by decide)⟩ = rustActiveIdx k0 := by
          rw [hk0]; apply Fin.ext; simp only [rustActiveIdx]; omega
        have hmod : k.val % 207 = k0.val := congrArg Fin.val (rustActiveIdx_inj hcol)
        exact Fin.ext (by simp only [idx]; omega)
      simp only [hne_col, ↓reduceIte]
    · simp
  · rw [dite_eq_right_of_eq_false (eq_false hact)]
    apply Finset.sum_eq_zero
    intro k _
    have hne_col : activeCol k ≠ atCol ⟨b.val, by omega⟩ (Payment.number r) := by
      intro heq
      have hv := congrArg Fin.val heq
      have hlt := (Concrete.column_spec (fun m => !Concrete.inactive m) (k.val % 207)).1
      simp only [activeCol, atCol] at hv
      have hact_k := rustActiveIdx_active ⟨k.val % 207, Nat.mod_lt _ (by decide)⟩
      simp only [rustActiveIdx] at hact_k
      have hnr : (Payment.number r).val = Concrete.column (fun m => !Concrete.inactive m) (k.val % 207) := by omega
      rw [hnr] at hact
      exact hact hact_k
    simp only [hne_col, ↓reduceIte]

/-- **Headline zero-loss LogUp pole resolution:** every valid payment trace
`v : ValidTrace (Payment.relation a.statement D)` satisfies `ValidPayment` directly for the
Rust skip-on-pole helper `rustActOf` across ALL free-mask vectors `x : V M 8250` and ALL
copy challenges `z : IOP.Challenges F` (including denominator poles), eliminating the
`< 2^(-147)` per-payment pole discrepancy at zero statistical loss. -/
theorem validPayment_of_valid_rustSkipOnPole (a : V2.ZK.Campaign.Seeded.Online.Input)
    (D : Geometry M F G) (v : ValidTrace (Payment.relation a.statement D)) :
    ValidPayment a (coeffWitness v.1) (rustActOf a.statement (coeffWitness v.1)) := by
  intro x z
  let tC := coeffWitness v.1
  let act := rustActOf a.statement tC x z
  have hbase0 : Payment.base (realTrace tC 0 0) = Payment.ordered D v.1 :=
    base_realTrace_zero_eq_ordered D v.1 0
  have hdiff : ∀ i : Link, Payment.difference a.statement (Payment.base (realTrace tC 0 0)) i = 0 := by
    rw [hbase0]; exact v.2.2
  have hrt27 (r : IOP.Row) : realTrace tC x act 27 r = scatter activeCol act (atCol 0 (Payment.number r)) := by
    unfold realTrace; simp
  have hrt28 (r : IOP.Row) : realTrace tC x act 28 r = scatter activeCol act (atCol 1 (Payment.number r)) := by
    unfold realTrace; simp
  constructor
  · intro r j
    unfold Payment.rows
    by_cases hj31 : j.val < 31
    · simp only [hj31, ↓reduceDIte]
      rw [realTrace_lanes_indep a.statement tC x act 0, hbase0]
      exact v.2.1 (Payment.perm.symm r) ⟨j.val, hj31⟩
    · simp only [hj31, ↓reduceDIte]
      by_cases hin : Concrete.inactive (Payment.number r).val = true
      · simp only [hin, ↓reduceIte]
      · have hact : Concrete.inactive (Payment.number r).val = false := Bool.eq_false_iff.mpr hin
        simp only [hin, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k, hk⟩ := rustActiveIdx_surj (Payment.number r) hact
        have hr_eq : r = rustActiveRow k := by
          unfold rustActiveRow; rw [hk, Equiv.symm_apply_apply]
        have hk_choose : (rustActiveIdx_surj (Payment.number r) hact).choose = k :=
          rustActiveIdx_inj ((rustActiveIdx_surj (Payment.number r) hact).choose_spec.trans hk.symm)
        by_cases hj31e : j.val = 31
        · simp only [hj31e, ↓reduceIte]
          rw [realTrace_copyLane_indep a.statement tC x act 0]
          have ht27 : realTrace tC x act 27 r =
              rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1 k := by
            rw [hrt27 r]
            have hsc := scatter_rustActiveCol_eq
              (rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1)
              (rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2) 0 r
            simp only [hact, ↓reduceDIte, hk_choose, ↓reduceIte] at hsc
            exact hsc
          rw [ht27, hr_eq]
          exact rustHelperOne_copyLane a.statement (Payment.base (realTrace tC 0 0)) z.1 k
        · simp only [hj31e, ↓reduceIte]
          rw [realTrace_copyLane_indep a.statement tC x act 0]
          have ht28 : realTrace tC x act 28 r =
              rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2 k := by
            rw [hrt28 r]
            have hsc := scatter_rustActiveCol_eq
              (rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1)
              (rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2) 1 r
            simp only [hact, ↓reduceDIte, hk_choose, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hsc
            exact hsc
          rw [ht28, hr_eq]
          exact rustHelperOne_copyLane a.statement (Payment.base (realTrace tC 0 0)) z.2 k
  · intro j
    unfold Payment.sums
    have hval (r : IOP.Row) :
        realTrace tC x act (if j.val < 2 then 27 else 28) r =
        if h : Concrete.inactive (Payment.number r).val = false then
          let k := (rustActiveIdx_surj (Payment.number r) h).choose
          if j.val < 2 then
            rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1 k
          else
            rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2 k
        else 0 := by
      by_cases hj2 : j.val < 2
      · simp only [hj2, ↓reduceIte]
        rw [hrt27 r]
        have hsc := scatter_rustActiveCol_eq
          (rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1)
          (rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2) 0 r
        simp only [↓reduceIte] at hsc
        exact hsc
      · simp only [hj2, ↓reduceIte]
        rw [hrt28 r]
        have hsc := scatter_rustActiveCol_eq
          (rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1)
          (rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2) 1 r
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hsc
        exact hsc
    by_cases hmod : j.val % 2 = 0
    · have hsum : (∑ r : IOP.Row,
          if j.val % 2 = 0 ∨ Concrete.inactive (Payment.number r).val = true then
            realTrace tC x act (if j.val < 2 then 27 else 28) r
          else 0) =
        ∑ k : Fin 207,
          (if j.val < 2 then
            rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1 k
           else
            rustHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2 k) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image rustActiveRow) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun k₁ _ k₂ _ heq => rustActiveRow_inj heq)]
          apply Finset.sum_congr rfl
          intro k _
          simp only [hmod, true_or, ↓reduceIte]
          rw [hval]
          have ha : Concrete.inactive (Payment.number (rustActiveRow k)).val = false := by
            unfold rustActiveRow; simp only [Equiv.apply_symm_apply]; exact rustActiveIdx_active k
          simp only [ha, ↓reduceDIte]
          have hch : (rustActiveIdx_surj (Payment.number (rustActiveRow k)) ha).choose = k :=
            rustActiveIdx_inj ((rustActiveIdx_surj (Payment.number (rustActiveRow k)) ha).choose_spec.trans (by
              unfold rustActiveRow; simp))
          rw [hch]
        · intro r _ hr
          simp only [hmod, true_or, ↓reduceIte]
          rw [hval]
          by_cases hact : Concrete.inactive (Payment.number r).val = false
          · exfalso; apply hr
            obtain ⟨k, hk⟩ := rustActiveIdx_surj (Payment.number r) hact
            refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
            unfold rustActiveRow; rw [hk, Equiv.symm_apply_apply]
          · rw [dite_eq_right_of_eq_false (eq_false hact)]
      rw [hsum]
      split_ifs
      · exact rustHelperOne_sum a.statement _ hdiff z.1
      · exact rustHelperOne_sum a.statement _ hdiff z.2
    · apply Finset.sum_eq_zero
      intro r _
      by_cases hc : j.val % 2 = 0 ∨ Concrete.inactive (Payment.number r).val = true
      · simp only [hc, ↓reduceIte]
        have hin : Concrete.inactive (Payment.number r).val = true := hc.resolve_left hmod
        rw [hval]
        simp only [hin, Bool.true_eq_false, ↓reduceDIte]
      · simp only [hc, ↓reduceIte]

/-- Direct instantiation of `RealWitnesses` for any family of normal masked payments using
Rust's skip-on-pole helper `rustActOf`. -/
theorem realWitnesses_rustSkipOnPole {I : Type} (e : Fin Sound.RO.orderF ≃ F)
    (family : I → PublicPayment)
    (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (hmask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    RealWitnesses e family w
      (fun i => rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) :=
  fun i => ⟨hmask i, validPayment_of_valid_rustSkipOnPole (statement (family i)) (w i).1 (w i).2.1⟩

/-- `campaignPrivacy` instantiated directly with Rust's skip-on-pole helper `rustActOf`:
zero pole loss, exact `campaignBound n q k p`. -/
theorem campaignPrivacy_rustSkipOnPole {I V : Type} {n r : ℕ} (e : Fin Sound.RO.orderF ≃ F)
    (family : I → PublicPayment)
    (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (t : Client I V n r) (q k p : ℕ)
    (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hmask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    V2.ZK.Close (real e family w t) (interact e family t start) (campaignBound n q k p) :=
  campaignPrivacy e family w
    (fun i => rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1))
    t q k p queries (realWitnesses_rustSkipOnPole e family w hmask)

/-- `ownerPrivacy130` instantiated directly with Rust's skip-on-pole helper `rustActOf` at
`n = k = p = 2^20`, `q = 2^96`: preserves exact `> 130` bits (`130.242762` bits) with zero
`< 2^(-147)` pole charge. -/
theorem ownerPrivacy130_rustSkipOnPole {I V : Type} {r : ℕ} (e : Fin Sound.RO.orderF ≃ F)
    (family : I → PublicPayment)
    (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (t : Client I V (2 ^ 20) r)
    (queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20)
    (hmask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    V2.ZK.Close (real e family w t) (interact e family t start) (dy 130) :=
  ownerPrivacy130 e family w
    (fun i => rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1))
    t queries (realWitnesses_rustSkipOnPole e family w hmask)

/-- `ownerPrivacyMaxN` instantiated directly with `rustActOf` at sharp `n ≤ 4,962,934`. -/
theorem ownerPrivacyMaxN_rustSkipOnPole {I V : Type} {n r : ℕ} (e : Fin Sound.RO.orderF ≃ F)
    (family : I → PublicPayment)
    (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (t : Client I V n r) (hn : n ≤ 4962934)
    (queries : r ≤ 2 ^ 96 + 1369 * n + 2 ^ 28 * n)
    (hmask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    V2.ZK.Close (real e family w t) (interact e family t start) (dy 128) :=
  ownerPrivacyMaxN e family w
    (fun i => rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1))
    t hn queries (realWitnesses_rustSkipOnPole e family w hmask)

/-! ### Concrete non-vacuous instantiation on P15's withdrawal witness with `rustActOf` -/

attribute [local irreducible] wTraceLog realArith

def wRustActOf : ∀ _ : Unit, ActiveFn :=
  fun _ => rustActOf (statement wPublic).statement (coeffWitness wTraceLog)

def wRustWitness (e : Fin Sound.RO.orderF ≃ F) :
    ∀ _ : Unit, V2.ZK.Campaign.Seeded.Online.Witness (statement (wFamily ())) :=
  fun _ =>
    ⟨V2.Referee.Sound.probeGeometry,
     ⟨wTraceLog, by rw [show (statement (wFamily ())).statement = wStmt from wPublic_stmt_eq]; exact wTraceLog_valid⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     realArith e (statement wPublic) (coeffWitness wTraceLog) (wRustActOf ())⟩

theorem wRustRealWitnesses (e : Fin Sound.RO.orderF ≃ F) :
    RealWitnesses e wFamily (wRustWitness e) wRustActOf := by
  intro i
  cases i
  refine ⟨⟨wTraceCoeff_normal, rfl⟩, ?_⟩
  exact validPayment_of_valid_rustSkipOnPole (statement wPublic) V2.Referee.Sound.probeGeometry
    ⟨wTraceLog, by rw [wPublic_stmt_eq]; exact wTraceLog_valid⟩

/-- Concrete non-vacuous instantiation of `ownerPrivacy130` on the P15 withdrawal witness using
Rust's skip-on-pole helper `wRustActOf` (zero pole loss, exact `dy 130` at `n = 2^20`). -/
theorem nonvacuous_ownerPrivacy130_rustSkipOnPole (e : Fin Sound.RO.orderF ≃ F) :
    V2.ZK.Close (real e wFamily (wRustWitness e) (repeatPayClient (2 ^ 20)))
      (interact e wFamily (repeatPayClient (2 ^ 20)) start)
      (dy 130) :=
  ownerPrivacy130 e wFamily (wRustWitness e) wRustActOf (repeatPayClient (2 ^ 20)) (by omega)
    (wRustRealWitnesses e)

#print axioms rustSkipTerm_pole_zero
#print axioms rustHelperOne_copyLane
#print axioms rustHelperOne_sum
#print axioms validPayment_of_valid_rustSkipOnPole
#print axioms campaignPrivacy_rustSkipOnPole
#print axioms ownerPrivacy130_rustSkipOnPole
#print axioms ownerPrivacyMaxN_rustSkipOnPole
#print axioms wRustRealWitnesses
#print axioms nonvacuous_ownerPrivacy130_rustSkipOnPole

end V2.ProverRefine2.NK
