import nkmodel.Base
import Sound.Copy
import P8.Strategy

/-!
# Split-Key Two-Lane LogUp Copy Schedule and Soundness (`139` Links, `215` Active Rows)

Proves the complete copy-argument obligations for the split-key circuit (`edgesNK`,
`139` links, `278` endpoints, `215` active rows, `809` inactive rows):
- All `278` endpoints lie on active rows with valid slots `< 2` (`usedNK`), and all
  source slots and destination slots are pairwise distinct (`srcSlotsNK`, `dstSlotsNK`).
- Every endpoint has width `≤ 24` (`widthsNK`).
- At most `118` links are enabled for any statement (`enabledCountNK`; exact counts
  `118` on transfer and `112` on withdrawal in `enabledExactNK`), giving `compare`
  degree `≤ 118 * 24 = 2,832` (`compareBoundNK`) and `guard * numerator` degree
  `≤ 279 + 235 = 514` (`numeratorBoundNK`), total `3,346 ≤ 3,724` matching
  `Sound/Charges.lean`.
- Two-lane LogUp soundness (`copy_linksNK`) deriving all `139` enabled copy
  equalities outside the copy exception, and honest cancellation (`balancedNK`).
-/

noncomputable section
namespace V2.Sound.IOP.Payment.NKCopy

open Polynomial Finset V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Abstract 139-link LogUp pole lemma -/

structure LinksNK (E : Type) [Field E] where
  enabled : Finset LinkNK
  src : LinkNK → E[X]
  dst : LinkNK → E[X]
  shared : ∀ i ∈ enabled, (src i).coeff 0 = (dst i).coeff 0
  tags : ∀ i ∈ enabled, ∀ j ∈ enabled, i ≠ j → (src i).coeff 0 ≠ (dst j).coeff 0

namespace LinksNK
variable {E : Type} [Field E] (L : LinksNK E)

def broken (i : LinkNK) : Prop := i ∈ L.enabled ∧ L.src i ≠ L.dst i
def compare (i : LinkNK) : E[X] := ∏ j ∈ L.enabled, (L.src i - L.dst j)
def factor (a : E) (i : LinkNK) : E[X] :=
  (X - C ((L.src i).eval a)) * (X - C ((L.dst i).eval a))
def guard (a : E) : E[X] := X * ∏ j : LinkNK, L.factor a j
def values (a : E) (v : LinkNK → E[X]) : Finset E := L.enabled.image (fun j => (v j).eval a)
def roots (s : Finset E) : E[X] := ∏ x ∈ s, (X - C x)
def mult (a : E) (v : LinkNK → E[X]) (x : E) : ℕ :=
  (L.enabled.filter fun j => (v j).eval a = x).card
def residues (a : E) (v : LinkNK → E[X]) : E[X] :=
  ∑ x ∈ L.values a v, C (L.mult a v x : E) * roots ((L.values a v).erase x)
def numerator (a : E) : E[X] :=
  L.residues a L.src * roots (L.values a L.dst) -
  L.residues a L.dst * roots (L.values a L.src)
def reduced (a : E) : E[X] := roots (L.values a L.src) * roots (L.values a L.dst)

theorem compare_ne {i} (h : L.broken i) : L.compare i ≠ 0 := by
  refine prod_ne_zero_iff.mpr ?_
  intro j hj
  apply sub_ne_zero.mpr
  by_cases he : i = j
  · exact he ▸ h.2
  exact fun eq => L.tags i h.1 j hj he (congrArg (fun f : E[X] => f.coeff 0) eq)

theorem root_test (x : E) (s : Finset E) : (roots s).eval x = 0 ↔ x ∈ s := by
  simp [roots, eval_prod, prod_eq_zero_iff, sub_eq_zero]

theorem pole (char : ∀ n : ℕ, 0 < n → n ≤ 139 → (n : E) ≠ 0)
    {i a} (h : L.broken i) (ha : (L.compare i).eval a ≠ 0) : L.numerator a ≠ 0 := by
  let x := (L.src i).eval a
  have hx : x ∈ L.values a L.src := mem_image_of_mem _ h.1
  have hy : x ∉ L.values a L.dst := by
    intro hy
    obtain ⟨j, hj, he⟩ := mem_image.mp hy
    apply ha
    rw [compare, eval_prod]
    exact prod_eq_zero hj (by rw [eval_sub]; exact sub_eq_zero.mpr he.symm)
  suffices (L.numerator a).eval x ≠ 0 from fun z => this (by rw [z, eval_zero])
  rw [numerator, eval_sub, eval_mul, eval_mul, (root_test _ _).mpr hx, mul_zero, sub_zero]
  apply mul_ne_zero _ (mt (root_test _ _).mp hy)
  rw [residues, eval_finsetSum, sum_eq_single_of_mem x hx]
  · rw [eval_mul, eval_C]
    apply mul_ne_zero _ (mt (root_test _ _).mp (notMem_erase _ _))
    apply char
    · exact card_pos.mpr ⟨i, mem_filter.mpr ⟨h.1, rfl⟩⟩
    · exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  · intro y _ ne
    rw [eval_mul, (root_test _ _).mpr (mem_erase.mpr ⟨ne.symm, hx⟩), mul_zero]

theorem guard_ne (a : E) : L.guard a ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  exact prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)

def Trial (i : LinkNK) (t : CopyTrial E) : Prop :=
  Recorded t.1 (L.compare i) ∧
  ∀ a, Recorded (t.2 a) (L.guard a * L.numerator a)

theorem hidden (char : ∀ n : ℕ, 0 < n → n ≤ 139 → (n : E) ≠ 0)
    {i t} (h : L.broken i) (r : L.Trial i t) (z : E × E)
    (vanish : (L.guard z.1).eval z.2 ≠ 0 → (L.numerator z.1).eval z.2 = 0) :
    conceal t z := by
  by_contra bad
  have no := not_or.mp bad
  have ha := fun hz => L.compare_ne h (keep no.1 r.1 hz)
  apply mul_ne_zero (L.guard_ne z.1) (L.pole char h ha)
  apply keep no.2 (r.2 z.1)
  rw [eval_mul]
  by_cases hz : (L.guard z.1).eval z.2 = 0
  · rw [hz, zero_mul]
  rw [vanish hz, mul_zero]

def reciprocal (z : E × E) (v : LinkNK → E[X]) : E :=
  ∑ i ∈ L.enabled, (z.2 - (v i).eval z.1)⁻¹

attribute [local irreducible] LinksNK.guard LinksNK.factor in
theorem safeAux (z : E × E) (s : Finset LinkNK)
    (h : (X * ∏ j ∈ s, L.factor z.1 j).eval z.2 ≠ 0) :
    z.2 ≠ 0 ∧ ∀ i ∈ s, z.2 - (L.src i).eval z.1 ≠ 0 ∧ z.2 - (L.dst i).eval z.1 ≠ 0 := by
  rw [eval_mul, eval_X, eval_prod, mul_ne_zero_iff, prod_ne_zero_iff] at h
  refine ⟨h.1, fun i hi => ?_⟩
  simpa only [LinksNK.factor, eval_mul, eval_sub, eval_X, eval_C, mul_ne_zero_iff] using h.2 i hi

theorem safe (z : E × E) (h : (L.guard z.1).eval z.2 ≠ 0) :
    z.2 ≠ 0 ∧ ∀ i, z.2 - (L.src i).eval z.1 ≠ 0 ∧ z.2 - (L.dst i).eval z.1 ≠ 0 := by
  unfold LinksNK.guard at h
  obtain ⟨a, b⟩ := safeAux L z univ h
  exact ⟨a, fun i => b i (mem_univ _)⟩

theorem residues_eval (z : E × E) (v : LinkNK → E[X]) (h : ∀ i, z.2 - (v i).eval z.1 ≠ 0) :
    (L.residues z.1 v).eval z.2 = (LinksNK.roots (L.values z.1 v)).eval z.2 *
      L.reciprocal z v := by
  unfold reciprocal
  rw [← sum_fiberwise_of_maps_to (g := fun i => (v i).eval z.1)
    (t := L.values z.1 v) (fun i hi => mem_image_of_mem _ hi)]
  rw [LinksNK.residues, eval_finsetSum, Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  have nz : z.2 - x ≠ 0 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact h i
  have eq : (∑ i ∈ L.enabled.filter (fun i => (v i).eval z.1 = x),
      (z.2 - (v i).eval z.1)⁻¹) = (L.mult z.1 v x : E) * (z.2 - x)⁻¹ := by
    apply (sum_congr rfl (g := fun _ => (z.2 - x)⁻¹)
      (fun i hi => by rw [(mem_filter.mp hi).2])).trans
    rw [sum_const, nsmul_eq_mul]
    rfl
  rw [eq, eval_mul, eval_C, LinksNK.roots, LinksNK.roots, ← mul_prod_erase _ _ hx,
    eval_mul, eval_sub, eval_X, eval_C]
  field_simp

theorem quotient (z : E × E) (h : (L.guard z.1).eval z.2 ≠ 0) :
    (L.numerator z.1).eval z.2 = (L.reduced z.1).eval z.2 *
      (L.reciprocal z L.src - L.reciprocal z L.dst) := by
  rw [LinksNK.numerator, LinksNK.reduced, eval_sub, eval_mul, eval_mul, eval_mul,
    residues_eval _ _ _ (fun i => ((safe L z h).2 i).1),
    residues_eval _ _ _ (fun i => ((safe L z h).2 i).2)]
  ring

end LinksNK

def LogUpNK {B E K : Type} [Field B] [Field E] [Field K]
    (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
    [Fintype E] [Fintype K] (w : Coins D m)
    (L : LinksNK E) (z : E × E) (lane : Fin 33) (a b : Fin 4) (v : Tuple E) : Prop :=
  (∀ i, A.rows (w .copy) (data D v) i lane = 0) → (L.guard z.1).eval z.2 ≠ 0 →
  (L.numerator z.1).eval z.2 =
    (L.reduced z.1).eval z.2 * (A.sums (data D v) a - A.sums (data D v) b)

structure CopyTestsNK {B E K : Type} [Field B] [Field E] [Field K]
    (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
    [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
    (p : Strategy (Game D m)) (layout : (Fin 27 → Row → E) → LinksNK E) : Prop where
  char : ∀ n : ℕ, 0 < n → n ≤ 139 → (n : E) ≠ 0
  links : ∀ t, (∀ i ∈ (layout t).enabled, (layout t).src i = (layout t).dst i) →
    ∀ j, A.link t j = 0
  tests : ∀ u, projectedList D T u →
    let L := layout (fun j => D.read (u j))
    (∃ i, L.broken i) → ∃ i, L.broken i ∧ ∃ j,
      let pair := (msg D m w p .copy : Copies E) j
      L.Trial i pair.1 ∧ L.Trial i pair.2
  equations : ∀ v, listed D T v → InCode D v →
    let z : Challenges E := w .copy
    let L := layout (trace D v)
    LogUpNK D A m w L z.1 31 0 1 v ∧ LogUpNK D A m w L z.2 32 2 3 v

/-! ## 2. Active-row support, slot uniqueness, and link widths -/

def occupiedNK (e : Endpoint) : Prop :=
  e.r < 1024 ∧ e.slot < 2 ∧ inactiveNK (V2.ZK.Concrete.row e.r) = false

def addressNK (e : Endpoint) : ℕ := 2 * e.r + e.slot

theorem usedNK (i : LinkNK) : occupiedNK (edgeNK i).src ∧ occupiedNK (edgeNK i).dst := by
  have h : ∀ a ∈ edgesNK, occupiedNK a.src ∧ occupiedNK a.dst := by
    unfold occupiedNK
    decide +kernel
  exact h _ (List.getElem_mem _)

def sortedNK (l : List ℕ) : List ℕ := List.insertionSort (· ≤ ·) l

theorem distinctSlotsNK (l : List ℕ) (h : (sortedNK l).IsChain (· < ·)) : l.Nodup := by
  have d := h.sortedLT.pairwise.imp (fun lt => ne_of_lt lt)
  exact (List.perm_insertionSort (· ≤ ·) l).nodup_iff.mp d

theorem srcSlotsNK : (edgesNK.map (addressNK ∘ Edge.src)).Nodup := by
  apply distinctSlotsNK
  decide +kernel

theorem dstSlotsNK : (edgesNK.map (addressNK ∘ Edge.dst)).Nodup := by
  apply distinctSlotsNK
  decide +kernel

def SideNK (f : Edge → Endpoint) : Prop := f = Edge.src ∨ f = Edge.dst

theorem usedSideNK {f} (side : SideNK f) (i : LinkNK) : occupiedNK (f (edgeNK i)) := by
  rcases side with rfl | rfl
  · exact (usedNK i).1
  · exact (usedNK i).2

theorem uniqueSlotNK {f} (side : SideNK f) {i j : LinkNK}
    (h : (f (edgeNK i)).r = (f (edgeNK j)).r)
    (e : (f (edgeNK i)).slot = (f (edgeNK j)).slot) : i = j := by
  have d : (edgesNK.map (addressNK ∘ f)).Nodup := by
    rcases side with rfl | rfl
    · exact srcSlotsNK
    · exact dstSlotsNK
  have eq : addressNK (f (edgeNK i)) = addressNK (f (edgeNK j)) := by
    rw [addressNK, addressNK, h, e]
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff d
    (hi := by rw [List.length_map, countNK]; exact i.isLt)
    (hj := by rw [List.length_map, countNK]; exact j.isLt)).mp
    (by rw [List.getElem_map, List.getElem_map]; exact eq)

theorem widthsNK (i : LinkNK) :
    (edgeNK i).src.width ≤ 24 ∧ (edgeNK i).dst.width ≤ 24 := by
  have all : ∀ e ∈ edgesNK, e.src.width ≤ 24 ∧ e.dst.width ≤ 24 := by decide +kernel
  exact all _ (List.getElem_mem _)

/-! ## 3. Copy links, two-lane AIR, and exact enabled counts (`≤ 118`) -/

section LinksAir
variable (s : Statement)

def linksNK (a : BaseTrace) : LinksNK F where
  enabled := Finset.univ.filter fun i => enabledNK s i
  src i := patternNK a i (edgeNK i).src
  dst i := patternNK a i (edgeNK i).dst
  shared i _ := by rw [constantNK, constantNK]
  tags i _ j _ h := by rw [constantNK, constantNK]; exact distinctNK.ne h

def slotsNK (a : BaseTrace) (r : ℕ) (side : Edge → Endpoint) (j : ℕ)
    (z : F × F) : F × F :=
  let keys := Finset.univ.filter fun i : LinkNK =>
    (side (edgeNK i)).r = r ∧ (side (edgeNK i)).slot = j
  (z.2 - ∑ i ∈ keys, (patternNK a i (side (edgeNK i))).eval z.1,
   ∑ i ∈ keys, if enabledNK s i then 1 else 0)

def copyLaneNK (a : BaseTrace) (r : ℕ) (z : F × F) (h : F) : F :=
  let u := slotsNK s a r Edge.src 0 z
  let v := slotsNK s a r Edge.src 1 z
  let x := slotsNK s a r Edge.dst 0 z
  let y := slotsNK s a r Edge.dst 1 z
  let pd := u.1 * v.1
  let cd := x.1 * y.1
  let pn := u.2 * v.1 + v.2 * u.1
  let cn := x.2 * y.1 + y.2 * x.1
  pd * cd * (pd * (h * cd + cn) - cd * pn)

def rowsNK (z : Challenges F) (t : Trace F) (i : Row) (j : Fin 33) : F :=
  if h : j.val < 31 then lanesNK s (base t) (perm.symm i) ⟨j.val, h⟩
  else if inactiveNK (number i) then 0
  else if j.val = 31 then copyLaneNK s (base t) (number (perm.symm i)) z.1 (t 27 i)
  else copyLaneNK s (base t) (number (perm.symm i)) z.2 (t 28 i)

def sumsNK (t : Trace F) (j : Fin 4) : F :=
  ∑ i, if j.val % 2 = 0 ∨ inactiveNK (number i) then
    t (if j.val < 2 then 27 else 28) i else 0

def airNK (opening : Air F G) : Air F G :=
  { opening with rows := rowsNK s, sums := sumsNK, link := differenceNK s, maskTotal := maskTotal }

attribute [local irreducible] lanesNK copyLaneNK perm

theorem layoutNK (D : Geometry M F G) (opening : Air F G) :
    RowLayout D (airNK s opening) perm (baseNK s D) := by
  constructor
  · intro z t a h i j
    have eq : base t = liftTrace D a := funext fun k => funext (h k)
    simp only [baseNK, order, airNK, rowsNK, Fin.val_castLE, dite_eq_left j.isLt, eq,
      Equiv.symm_apply_apply]
  · intro a
    simp only [baseNK, order, airNK]

theorem copy_identityNK (opening : Air F G) (a : BaseTrace)
    (h : ∀ i ∈ (linksNK s a).enabled, (linksNK s a).src i = (linksNK s a).dst i) :
    ∀ j, (airNK s opening).link a j = 0 := by
  intro j
  change differenceNK s a j = 0
  unfold differenceNK
  apply ite_eq_left
  intro i on
  exact h i (by simp only [linksNK, mem_filter, mem_univ, on, and_self])

theorem characteristicNK (n : ℕ) (lo : 0 < n) (hi : n ≤ 139) : (n : F) ≠ 0 := by
  have lt : n < p := by unfold p; omega
  intro eq
  have mapped : algebraMap M F (n : M) = algebraMap M F 0 := by
    rw [map_natCast, map_zero, eq]
  have h := congrArg ZMod.val ((algebraMap M F).injective mapped)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt, ZMod.val_zero] at h
  exact lo.ne' h

theorem link_degreeNK (i : LinkNK) (a : BaseTrace) (e : Endpoint) :
    (patternNK a i e).natDegree ≤ e.width := by
  apply natDegree_add_le_of_degree_le
  · simp
  rw [Finset.mul_sum]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [← mul_assoc]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have h := natDegree_mul_le (p := (X : F[X])) (q := C (cell a e.r (e.start + k)))
  rw [natDegree_X, natDegree_C, add_zero] at h
  have := Finset.mem_range.mp hk
  omega

/-- Twenty-one disabled links for any statement `s`: the 20 disabled append links
(indices `20..59`) plus either link `18` (withdrawal-only, disabled on transfer) or
link `2` (transfer-only, disabled on withdrawal). -/
def omittedNK (j : Fin 21) : LinkNK :=
  if h : j.val < 20 then
    ⟨20 + 2 * j.val + (if s.appendIndex.testBit j.val then 0 else 1), by split <;> omega⟩
  else
    if s.transfer then ⟨18, by decide⟩ else ⟨2, by decide⟩

theorem omittedNK_off (j : Fin 21) : enabledNK s (omittedNK s j) = false := by
  by_cases hj : j.val < 20
  · have pairs : ∀ k : Fin 20,
        let l : LinkNK := ⟨20 + 2 * k.val, by omega⟩
        let r : LinkNK := ⟨20 + 2 * k.val + 1, by omega⟩
        (edgeNK l).kind = 3 ∧ (edgeNK l).level = k.val ∧
        (edgeNK r).kind = 4 ∧ (edgeNK r).level = k.val := by
      intro k
      fin_cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hl, el, hr, er⟩ := pairs ⟨j.val, hj⟩
    by_cases hb : s.appendIndex.testBit j.val = true
    · have eq : omittedNK s j = ⟨20 + 2 * j.val, by omega⟩ :=
        Fin.ext (by simp [omittedNK, hj, hb])
      rw [eq]
      simp only [enabledNK, hl, el, hb]
      rfl
    · have eq : omittedNK s j = ⟨20 + 2 * j.val + 1, by omega⟩ :=
        Fin.ext (by simp [omittedNK, hj, hb])
      rw [eq]
      simp only [enabledNK, hr, er]
      exact Bool.eq_false_iff.mpr hb
  · cases ht : s.transfer with
    | true =>
      have eq : omittedNK s j = ⟨18, by decide⟩ := Fin.ext (by simp [omittedNK, hj, ht])
      rw [eq]
      have h18 : (edgeNK ⟨18, by decide⟩).kind = 2 := rfl
      simp only [enabledNK, h18, ht]
      rfl
    | false =>
      have eq : omittedNK s j = ⟨2, by decide⟩ := Fin.ext (by simp [omittedNK, hj, ht])
      rw [eq]
      have h2 : (edgeNK ⟨2, by decide⟩).kind = 1 := rfl
      simp only [enabledNK, h2, ht]

theorem omittedNK_inj : Function.Injective (omittedNK s) := by
  intro i j h
  have e := congrArg Fin.val h
  by_cases hi : i.val < 20 <;> by_cases hj : j.val < 20
  · simp only [omittedNK, hi, hj, ↓reduceDIte] at e
    apply Fin.ext
    split_ifs at e <;> omega
  · simp only [omittedNK, hi, hj, ↓reduceDIte] at e
    split_ifs at e <;> simp at e <;> omega
  · simp only [omittedNK, hi, hj, ↓reduceDIte] at e
    split_ifs at e <;> simp at e <;> omega
  · exact Fin.ext (by omega)

/-- At most `118` of the `139` copy links are enabled for any statement `s`
(`118` on transfer, `112` on withdrawal). -/
theorem enabledCountNK (a : BaseTrace) : (linksNK s a).enabled.card ≤ 118 := by
  have lo : 21 ≤ ((linksNK s a).enabledᶜ).card := by
    rw [← Fintype.card_fin 21, ← card_univ, ← card_image_of_injective _ (omittedNK_inj s)]
    apply card_le_card
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    simp [linksNK, omittedNK_off]
  rw [card_compl, Fintype.card_fin] at lo
  omega

/-- Exact enabled counts: `118` on transfer (`91` unconditional + `7` transfer-only + `20` append)
and `112` on withdrawal (`91` unconditional + `1` withdrawal-only + `20` append). -/
theorem enabledExactNK (a : BaseTrace) :
    (s.transfer = true → (linksNK s a).enabled.card = 118) ∧
    (s.transfer = false → (linksNK s a).enabled.card = 112) := by
  have kindCounts :
      (Finset.univ.filter fun i : LinkNK => (edgeNK i).kind = 0).card = 91 ∧
      (Finset.univ.filter fun i : LinkNK => (edgeNK i).kind = 1).card = 7 ∧
      (Finset.univ.filter fun i : LinkNK => (edgeNK i).kind = 2).card = 1 := by
    decide +kernel
  have appendEn :
      (Finset.univ.filter fun i : LinkNK =>
        ((edgeNK i).kind = 3 ∨ (edgeNK i).kind = 4) ∧ enabledNK s i = true).card = 20 := by
    let pick : Fin 20 → LinkNK := fun k =>
      ⟨20 + 2 * k.val + (if s.appendIndex.testBit k.val then 1 else 0), by split <;> omega⟩
    have hpinj : Function.Injective pick := by
      intro i j h
      have e := congrArg Fin.val h
      simp only [pick] at e
      apply Fin.ext
      split_ifs at e <;> omega
    have hkind : ∀ i : LinkNK,
        ((edgeNK i).kind = 3 ∨ (edgeNK i).kind = 4) ↔ 20 ≤ i.val ∧ i.val < 60 := by
      decide +kernel
    have pairs : ∀ k : Fin 20,
        let l : LinkNK := ⟨20 + 2 * k.val, by omega⟩
        let r : LinkNK := ⟨20 + 2 * k.val + 1, by omega⟩
        (edgeNK l).kind = 3 ∧ (edgeNK l).level = k.val ∧
        (edgeNK r).kind = 4 ∧ (edgeNK r).level = k.val := by
      intro k; fin_cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hset : (Finset.univ.filter fun i : LinkNK =>
        ((edgeNK i).kind = 3 ∨ (edgeNK i).kind = 4) ∧ enabledNK s i = true) =
        Finset.univ.image pick := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hk, hen⟩
        have hrange := (hkind i).mp hk
        let k : Fin 20 := ⟨(i.val - 20) / 2, by omega⟩
        refine ⟨k, ?_⟩
        obtain ⟨hl, el, hr, er⟩ := pairs k
        by_cases heven : (i.val - 20) % 2 = 0
        · have hi : i = ⟨20 + 2 * k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hi] at hen
          simp only [enabledNK, hl, el, Bool.not_eq_true'] at hen
          exact Fin.ext (by simp [pick, k, hen]; omega)
        · have hi : i = ⟨20 + 2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hi] at hen
          simp only [enabledNK, hr, er] at hen
          exact Fin.ext (by simp [pick, k, hen]; omega)
      · rintro ⟨k, rfl⟩
        obtain ⟨hl, el, hr, er⟩ := pairs k
        cases hb : s.appendIndex.testBit k.val with
        | false =>
          have hp : pick k = ⟨20 + 2 * k.val, by omega⟩ := Fin.ext (by simp [pick, hb])
          rw [hp]
          exact ⟨Or.inl hl, by simp [enabledNK, hl, el, hb]⟩
        | true =>
          have hp : pick k = ⟨20 + 2 * k.val + 1, by omega⟩ := Fin.ext (by simp [pick, hb])
          rw [hp]
          exact ⟨Or.inr hr, by simp [enabledNK, hr, er, hb]⟩
    rw [hset, card_image_of_injective _ hpinj, card_univ, Fintype.card_fin]
  have allKind : ∀ i : LinkNK,
      (edgeNK i).kind = 0 ∨ (edgeNK i).kind = 1 ∨ (edgeNK i).kind = 2 ∨
      (edgeNK i).kind = 3 ∨ (edgeNK i).kind = 4 := by
    decide +kernel
  constructor
  · intro ht
    have hsplit : (linksNK s a).enabled =
        (Finset.univ.filter fun i : LinkNK => (edgeNK i).kind = 0) ∪
        (Finset.univ.filter fun i : LinkNK => (edgeNK i).kind = 1) ∪
        (Finset.univ.filter fun i : LinkNK =>
          ((edgeNK i).kind = 3 ∨ (edgeNK i).kind = 4) ∧ enabledNK s i = true) := by
      ext i
      simp only [linksNK, mem_filter, mem_univ, true_and, mem_union]
      rcases allKind i with hk | hk | hk | hk | hk <;> simp [enabledNK, hk, ht]
    rw [hsplit, card_union_of_disjoint, card_union_of_disjoint,
        kindCounts.1, kindCounts.2.1, appendEn]
    · rw [Finset.disjoint_filter]; intro i _ h0 h1; omega
    · rw [Finset.disjoint_left]
      intro i hi h34
      simp only [mem_union, mem_filter, mem_univ, true_and] at hi h34
      rcases hi with h0 | h1 <;> rcases h34.1 with h3 | h4 <;> omega
  · intro hf
    have hsplit : (linksNK s a).enabled =
        (Finset.univ.filter fun i : LinkNK => (edgeNK i).kind = 0) ∪
        (Finset.univ.filter fun i : LinkNK => (edgeNK i).kind = 2) ∪
        (Finset.univ.filter fun i : LinkNK =>
          ((edgeNK i).kind = 3 ∨ (edgeNK i).kind = 4) ∧ enabledNK s i = true) := by
      ext i
      simp only [linksNK, mem_filter, mem_univ, true_and, mem_union]
      rcases allKind i with hk | hk | hk | hk | hk <;> simp [enabledNK, hk, hf]
    rw [hsplit, card_union_of_disjoint, card_union_of_disjoint,
        kindCounts.1, kindCounts.2.2, appendEn]
    · rw [Finset.disjoint_filter]; intro i _ h0 h2; omega
    · rw [Finset.disjoint_left]
      intro i hi h34
      simp only [mem_union, mem_filter, mem_univ, true_and] at hi h34
      rcases hi with h0 | h2 <;> rcases h34.1 with h3 | h4 <;> omega

/-! ## 4. Polynomial degree bounds (`2,832` and `514`, sum `3,346 ≤ 3,724`) -/

attribute [local irreducible] edgeNK patternNK

theorem compareBoundNK (a : BaseTrace) (i : LinkNK) :
    ((linksNK s a).compare i).natDegree ≤ 2832 := by
  unfold LinksNK.compare
  apply (natDegree_prod_le _ _).trans
  apply (sum_le_sum (g := fun _ => 24) ?_).trans
  · have h := enabledCountNK s a
    rw [sum_const, smul_eq_mul]
    omega
  intro j _
  exact natDegree_sub_le _ _ |>.trans (max_le
    ((link_degreeNK i a (edgeNK i).src).trans (widthsNK i).1)
    ((link_degreeNK j a (edgeNK j).dst).trans (widthsNK j).2))

theorem rootsBoundNK (v : Finset F) : (LinksNK.roots v).natDegree ≤ v.card := by
  unfold LinksNK.roots
  apply (natDegree_prod_le _ _).trans
  simp

theorem numeratorBoundNK (L : LinksNK F) (x : F) (cap : L.enabled.card ≤ 118) :
    (L.guard x * L.numerator x).natDegree ≤ 514 := by
  have g : (L.guard x).natDegree ≤ 279 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    refine Nat.add_le_add_left (m := 278) ?_ 1
    apply (natDegree_prod_le _ _).trans
    apply (sum_le_sum (g := fun _ => 2) ?_).trans
    · simp
    intro i _
    apply natDegree_mul_le.trans
    simp
  have vb (v : LinkNK → F[X]) : (L.values x v).card ≤ 118 := card_image_le.trans cap
  have rb (v : LinkNK → F[X]) : (L.residues x v).natDegree ≤ 117 := by
    apply natDegree_sum_le_of_forall_le
    intro y hy
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    apply (rootsBoundNK _).trans
    rw [card_erase_of_mem hy]
    have := vb v
    omega
  have h (u v : LinkNK → F[X]) :
      (L.residues x u * LinksNK.roots (L.values x v)).natDegree ≤ 235 :=
    natDegree_mul_le.trans (Nat.add_le_add (rb u) ((rootsBoundNK _).trans (vb v)))
  exact natDegree_mul_le.trans (Nat.add_le_add g
    ((natDegree_sub_le _ _).trans (max_le (h _ _) (h _ _))))

def testNK (a : BaseTrace) (i : LinkNK) : CopyTrial F :=
  (fun _ => ⟨_, (compareBoundNK s a i).trans (by decide)⟩,
   fun x _ => ⟨_, (numeratorBoundNK (linksNK s a) x (enabledCountNK s a)).trans (by decide)⟩)

theorem trialNK (a : BaseTrace) (i : LinkNK) : (linksNK s a).Trial i (testNK s a i) :=
  ⟨⟨0, rfl⟩, fun _ => ⟨0, rfl⟩⟩

def chooseTestNK (a : BaseTrace) : CopyTrial F :=
  if h : ∃ i, (linksNK s a).broken i then testNK s a h.choose else testNK s a 0

def copiesNK (D : Geometry M F G) (C : Codes D) (t : Circle → Fin 27 → M) : Copies F := fun j =>
  let a := fun c => D.read ((projected D C t).choose j c)
  (chooseTestNK s a, chooseTestNK s a)

attribute [local irreducible] linksNK testNK

theorem chosenNK (a : BaseTrace) (h : ∃ i, (linksNK s a).broken i) :
    (linksNK s a).Trial h.choose (chooseTestNK s a) := by
  have e : chooseTestNK s a = testNK s a h.choose := dite_eq_left h
  exact e ▸ trialNK s a h.choose

theorem capturesNK (D : Geometry M F G) (C : Codes D) (T : Messages M F G)
    (u : ListWord) (hu : projectedList D T u) :
    let L := linksNK s (fun j => D.read (u j))
    (∃ i, L.broken i) → ∃ i, L.broken i ∧ ∃ j,
      let pair := copiesNK s D C T.base j
      L.Trial i pair.1 ∧ L.Trial i pair.2 := by
  intro L h
  obtain ⟨j, hj⟩ := (projected D C T.base).choose_spec T rfl u hu
  refine ⟨h.choose, h.choose_spec, j, ?_⟩
  simp only [copiesNK, hj]
  exact ⟨chosenNK s _ h, chosenNK s _ h⟩

end LinksAir

/-! ## 5. Two-lane LogUp reciprocal sum identity, soundness, and honest cancellation -/

section LogUpIdentity
variable (s : Statement) (a : BaseTrace) (z : F × F)

def termNK (i : LinkNK) (f : Edge → Endpoint) : F :=
  if enabledNK s i then (z.2 - (patternNK a i (f (edgeNK i))).eval z.1)⁻¹ else 0

def shareNK (r : ℕ) (f : Edge → Endpoint) (j : ℕ) : F :=
  ∑ i : LinkNK, if (f (edgeNK i)).r = r ∧ (f (edgeNK i)).slot = j then termNK s a z i f else 0

def pairNK (f : Edge → Endpoint) (i : Row) : F :=
  shareNK s a z (number (perm.symm i)).val f 0 + shareNK s a z (number (perm.symm i)).val f 1

def cutNK (u : Row → F) (i : Row) : F :=
  if inactiveNK (number i) then 0 else u i

theorem activeSumNK (h : Row → F) :
    (∑ i, h i) - (∑ i, if inactiveNK (number i) then h i else 0) = ∑ i, cutNK h i := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold cutNK
  split <;> simp

attribute [local irreducible] patternNK edgeNK enabledNK LinksNK.guard

theorem slotLawNK {f : Edge → Endpoint} (h : ((linksNK s a).guard z.1).eval z.2 ≠ 0)
    (side : SideNK f) (r j : ℕ) :
    (slotsNK s a r f j z).1 ≠ 0 ∧
    (slotsNK s a r f j z).2 = shareNK s a z r f j * (slotsNK s a r f j z).1 := by
  let keys := univ.filter fun i : LinkNK => (f (edgeNK i)).r = r ∧ (f (edgeNK i)).slot = j
  have good := LinksNK.safe _ _ h
  have eq : shareNK s a z r f j = ∑ i ∈ keys, termNK s a z i f := (sum_filter _ _).symm
  rw [eq]
  unfold slotsNK
  change z.2 - (∑ i ∈ keys, _) ≠ 0 ∧ (∑ i ∈ keys, _) = _ * (z.2 - (∑ i ∈ keys, _))
  by_cases ne : keys.Nonempty
  · obtain ⟨i, hi⟩ := ne
    have one : keys = {i} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hi, fun k hk => ?_⟩
      obtain ⟨e, b⟩ := (mem_filter.mp hk).2
      obtain ⟨c, d⟩ := (mem_filter.mp hi).2
      exact uniqueSlotNK side (e.trans c.symm) (b.trans d.symm)
    have nz : z.2 - (patternNK a i (f (edgeNK i))).eval z.1 ≠ 0 := by
      rcases side with rfl | rfl
      · exact (good.2 i).1
      · exact (good.2 i).2
    rw [one, sum_singleton, sum_singleton, sum_singleton]
    refine ⟨nz, ?_⟩
    unfold termNK
    split
    · field_simp
    · simp
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp [good.1]

theorem clearedNK {d0 d1 c0 c1 n0 n1 m0 m1 s0 s1 t0 t1 u : F}
    (h0 : d0 ≠ 0 ∧ n0 = s0 * d0) (h1 : d1 ≠ 0 ∧ n1 = s1 * d1)
    (g0 : c0 ≠ 0 ∧ m0 = t0 * c0) (g1 : c1 ≠ 0 ∧ m1 = t1 * c1)
    (zero : (d0 * d1) * (c0 * c1) *
      ((d0 * d1) * (u * (c0 * c1) + (m0 * c1 + m1 * c0)) -
        (c0 * c1) * (n0 * d1 + n1 * d0)) = 0) :
    u = (s0 + s1) - (t0 + t1) := by
  have hd : d0 * d1 ≠ 0 := mul_ne_zero h0.1 h1.1
  have hc : c0 * c1 ≠ 0 := mul_ne_zero g0.1 g1.1
  have inner : (d0 * d1) * (u * (c0 * c1) + (m0 * c1 + m1 * c0)) -
      (c0 * c1) * (n0 * d1 + n1 * d0) = 0 :=
    (mul_eq_zero.mp zero).resolve_left (mul_ne_zero hd hc)
  rw [h0.2, h1.2, g0.2, g1.2] at inner
  have fac : (d0 * d1) * (c0 * c1) * (u - ((s0 + s1) - (t0 + t1))) = 0 := by
    linear_combination inner
  exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_left (mul_ne_zero hd hc))

theorem sumPairNK {f : Edge → Endpoint} (side : SideNK f) :
    ∑ i : Row, cutNK (pairNK s a z f) i = ∑ i : LinkNK, termNK s a z i f := by
  have perm_sum :
      ∑ i : Row, cutNK (pairNK s a z f) i =
      ∑ r : Fin 1024, if inactiveNK (V2.ZK.Concrete.row r.val) then 0
        else shareNK s a z r.val f 0 + shareNK s a z r.val f 1 := by
    let e : Row ≃ Fin 1024 := perm.symm.trans number
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hi : (number i).val = V2.ZK.Concrete.row (e i).val := by
      have hrow : ∀ k : Fin 1024, V2.ZK.Concrete.row (swapDigits k).val = k.val := by
        decide +kernel
      have he : e i = swapDigits (number i) := by
        simp [e, perm]
      rw [he, hrow]
    unfold cutNK pairNK
    simp only [hi]
    rfl
  rw [perm_sum]
  have swap :
      ∑ r : Fin 1024, (if inactiveNK (V2.ZK.Concrete.row r.val) then 0
        else shareNK s a z r.val f 0 + shareNK s a z r.val f 1) =
      ∑ i : LinkNK, ∑ r : Fin 1024,
        if inactiveNK (V2.ZK.Concrete.row r.val) then 0
        else (if (f (edgeNK i)).r = r.val ∧ (f (edgeNK i)).slot = 0 then termNK s a z i f else 0) +
             (if (f (edgeNK i)).r = r.val ∧ (f (edgeNK i)).slot = 1 then termNK s a z i f else 0) := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro r _
    by_cases hact : inactiveNK (V2.ZK.Concrete.row r.val)
    · simp [hact]
    · simp only [hact, Bool.false_eq_true, ↓reduceIte, shareNK, Finset.sum_add_distrib]
  rw [swap]
  apply sum_congr rfl
  intro i _
  obtain ⟨hr, hslot, hact⟩ := usedSideNK side i
  let r0 : Fin 1024 := ⟨(f (edgeNK i)).r, hr⟩
  rw [Finset.sum_eq_single r0]
  · simp only [r0, hact, Bool.false_eq_true, ↓reduceIte, true_and]
    have h01 : (f (edgeNK i)).slot = 0 ∨ (f (edgeNK i)).slot = 1 := by omega
    rcases h01 with hs0 | hs1
    · simp [hs0]
    · simp [hs1]
  · intro r _ hne
    have hne' : (f (edgeNK i)).r ≠ r.val := fun heq => hne (Fin.ext heq.symm)
    simp [hne']
  · intro habs; exact (habs (mem_univ r0)).elim

theorem summedNK (h : ((linksNK s a).guard z.1).eval z.2 ≠ 0) (u : Row → F)
    (zero : ∀ i, inactiveNK (number i) = false →
      copyLaneNK s a (number (perm.symm i)).val z (u i) = 0) :
    ∑ i, cutNK u i =
      (linksNK s a).reciprocal z (linksNK s a).src -
      (linksNK s a).reciprocal z (linksNK s a).dst := by
  have eq (i : Row) : cutNK u i =
      cutNK (pairNK s a z Edge.src) i - cutNK (pairNK s a z Edge.dst) i := by
    unfold cutNK
    split
    · simp
    · rename_i act
      exact clearedNK (slotLawNK s a z h (.inl rfl) (number (perm.symm i)).val 0)
        (slotLawNK s a z h (.inl rfl) (number (perm.symm i)).val 1)
        (slotLawNK s a z h (.inr rfl) (number (perm.symm i)).val 0)
        (slotLawNK s a z h (.inr rfl) (number (perm.symm i)).val 1)
        (zero i (by simpa using act))
  rw [sum_congr rfl (fun i _ => eq i), sum_sub_distrib,
    sumPairNK s a z (.inl rfl), sumPairNK s a z (.inr rfl)]
  simp only [LinksNK.reciprocal, linksNK, sum_filter, termNK]

end LogUpIdentity

section SoundnessAndBalance
variable (s : Statement) (D : Geometry M F G) (opening : Air F G)
local notation "m" => Record.excluded

attribute [local irreducible] linksNK copyLaneNK perm inactiveNK LinksNK.guard LinksNK.reduced

theorem logUpNK (w : Coins D m) (v : Tuple F) :
    let z : Challenges F := w .copy
    let L := linksNK s (trace D v)
    LogUpNK D (airNK s opening) m w L z.1 31 0 1 v ∧
      LogUpNK D (airNK s opening) m w L z.2 32 2 3 v := by
  intro z L
  constructor
  · intro zero h
    rw [LinksNK.quotient L _ h]
    apply congrArg (_ * ·)
    have e : (airNK s opening).sums (data D v) 0 - (airNK s opening).sums (data D v) 1 =
        ∑ i, cutNK (data D v 27) i := by
      simp only [airNK, sumsNK, show (0 : Fin 4).val % 2 = 0 by decide,
        show (1 : Fin 4).val % 2 ≠ 0 by decide, show (0 : Fin 4).val < 2 by decide,
        show (1 : Fin 4).val < 2 by decide, true_or, false_or, ite_true]
      exact activeSumNK _
    rw [e]
    refine (summedNK s (trace D v) z.1 h _ ?_).symm
    intro i hi
    have b := zero i
    simp only [airNK, rowsNK, hi, Bool.false_eq_true, ite_false,
      show (31 : Fin 33).val = 31 by decide, ite_true] at b
    exact b
  · intro zero h
    rw [LinksNK.quotient L _ h]
    apply congrArg (_ * ·)
    have e : (airNK s opening).sums (data D v) 2 - (airNK s opening).sums (data D v) 3 =
        ∑ i, cutNK (data D v 28) i := by
      simp only [airNK, sumsNK, show (2 : Fin 4).val % 2 = 0 by decide,
        show (3 : Fin 4).val % 2 ≠ 0 by decide, show ¬ (2 : Fin 4).val < 2 by decide,
        show ¬ (3 : Fin 4).val < 2 by decide, true_or, false_or, ite_true, ite_false]
      exact activeSumNK _
    rw [e]
    refine (summedNK s (trace D v) z.2 h _ ?_).symm
    intro i hi
    have b := zero i
    simp only [airNK, rowsNK, show ¬ (32 : Fin 33).val < 31 by decide, hi, Bool.false_eq_true,
      ite_false, show (32 : Fin 33).val ≠ 31 by decide] at b
    exact b

theorem copyTestsNK (w : Coins D m) (C : Codes D) (T : Messages M F G) (p : Strategy (Game D m))
    (read : (msg D m w p .copy : Copies F) = copiesNK s D C T.base) :
    CopyTestsNK D (airNK s opening) m T w p (linksNK s) := by
  refine ⟨characteristicNK, copy_identityNK s opening, ?_, fun v _ _ => logUpNK s D opening w v⟩
  intro u hu
  rw [read]
  exact capturesNK s D C T u hu

/-- Copy soundness using only the copy loss event (without requiring all other safe events). -/
theorem copy_linksNK (w : Coins D m) (T : Messages M F G) (p : Strategy (Game D m))
    (tests : CopyTestsNK D (airNK s opening) m T w p (linksNK s))
    (safe : ¬ lost m D.e D.nodes .copy (msg D m w p .copy) (w .copy))
    {v} (hv : listed D T v) (code : InCode D v)
    (valid : ValidRows D (airNK s opening) m w v) :
    ∀ i, (airNK s opening).link (trace D v) i = 0 := by
  apply tests.links
  intro i en
  by_contra ne
  let L := linksNK s (trace D v)
  obtain ⟨k, hk, j, r, s'⟩ := tests.tests _ (project D T hv) ⟨i, en, ne⟩
  obtain ⟨l₁, l₂⟩ := tests.equations _ hv code
  have h (i j) := V2.Sound.IOP.unpack (valid.1 i) j
  apply safe
  refine ⟨j, L.hidden tests.char hk r _ ?_, L.hidden tests.char hk s' _ ?_⟩
  · intro hg
    rw [l₁ (fun i => h i _) hg, valid.2, valid.2, sub_self, mul_zero]
  · intro hg
    rw [l₂ (fun i => h i _) hg, valid.2, valid.2, sub_self, mul_zero]

/-- Honest cancellation: on any valid split-key trace `AirNK`, the active LogUp sum
vanishes away from poles, so the total helper sum equals the inactive sum. -/
theorem balancedNK (a : Witness M) (ok : AirNK s D a) (z : F × F)
    (pole : ((linksNK s (ordered D a)).guard z.1).eval z.2 ≠ 0)
    (u : Row → F)
    (residual : ∀ i, inactiveNK (number i) = false →
      copyLaneNK s (ordered D a) (number (perm.symm i)).val z (u i) = 0) :
    (∑ i, u i) = ∑ i, if inactiveNK (number i) then u i else 0 := by
  apply sub_eq_zero.mp
  rw [activeSumNK, summedNK s _ z pole u residual]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  simp only [linksNK, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [ok.2 i hi]

end SoundnessAndBalance

#print axioms usedNK
#print axioms srcSlotsNK
#print axioms dstSlotsNK
#print axioms enabledCountNK
#print axioms enabledExactNK
#print axioms compareBoundNK
#print axioms numeratorBoundNK
#print axioms copy_linksNK
#print axioms balancedNK
end V2.Sound.IOP.Payment.NKCopy
