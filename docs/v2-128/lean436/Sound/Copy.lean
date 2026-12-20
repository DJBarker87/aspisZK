import Sound.Semantic

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

abbrev Link := Fin 133

structure Links (E : Type) [Field E] where
  enabled : Finset Link
  src : Link → E[X]
  dst : Link → E[X]
  shared : ∀ i ∈ enabled, (src i).coeff 0 = (dst i).coeff 0
  tags : ∀ i ∈ enabled, ∀ j ∈ enabled, i ≠ j → (src i).coeff 0 ≠ (dst j).coeff 0

namespace Links
variable (L : Links E)

def broken (i : Link) := i ∈ L.enabled ∧ L.src i ≠ L.dst i
def compare (i : Link) := ∏ j ∈ L.enabled, (L.src i - L.dst j)
def factor (a : E) (i : Link) :=
  (X - C ((L.src i).eval a)) * (X - C ((L.dst i).eval a))
def denominator (a : E) := ∏ j ∈ L.enabled, L.factor a j
def guard (a : E) := X * ∏ j, L.factor a j
def values (a : E) (v : Link → E[X]) := L.enabled.image (fun j => (v j).eval a)
def roots (s : Finset E) := ∏ x ∈ s, (X - C x)
def mult (a : E) (v : Link → E[X]) (x : E) := (L.enabled.filter fun j => (v j).eval a = x).card
def residues (a : E) (v : Link → E[X]) :=
  ∑ x ∈ L.values a v, C (L.mult a v x : E) * roots ((L.values a v).erase x)
def numerator (a : E) := L.residues a L.src * roots (L.values a L.dst) -
  L.residues a L.dst * roots (L.values a L.src)
def reduced (a : E) := roots (L.values a L.src) * roots (L.values a L.dst)

theorem compare_ne {i} (h : L.broken i) : L.compare i ≠ 0 := by
  refine prod_ne_zero_iff.mpr ?_
  intro j hj
  apply sub_ne_zero.mpr
  by_cases he : i = j
  · exact he ▸ h.2
  exact fun eq => L.tags i h.1 j hj he (congrArg (fun f : E[X] => f.coeff 0) eq)

theorem root_test (x : E) (s : Finset E) : (roots s).eval x = 0 ↔ x ∈ s := by
  simp [roots,eval_prod,prod_eq_zero_iff,sub_eq_zero]

/-- Collect equal poles before clearing denominators. The multiplicity of
a producer is between one and 133, even if producers coincide. -/
theorem pole (char : ∀ n : ℕ, 0 < n → n ≤ 133 → (n : E) ≠ 0)
    {i a} (h : L.broken i) (ha : (L.compare i).eval a ≠ 0) : L.numerator a ≠ 0 := by
  let x := (L.src i).eval a
  have hx : x ∈ L.values a L.src := mem_image_of_mem _ h.1
  have hy : x ∉ L.values a L.dst := by
    intro hy
    obtain ⟨j,hj,he⟩ := mem_image.mp hy
    apply ha
    rw [compare,eval_prod]
    exact prod_eq_zero hj (by rw [eval_sub]; exact sub_eq_zero.mpr he.symm)
  suffices (L.numerator a).eval x ≠ 0 from fun z => this (by rw [z,eval_zero])
  rw [numerator,eval_sub,eval_mul,eval_mul,(root_test _ _).mpr hx,mul_zero,sub_zero]
  apply mul_ne_zero _ (mt (root_test _ _).mp hy)
  rw [residues,eval_finsetSum,sum_eq_single_of_mem x hx]
  · rw [eval_mul,eval_C]
    apply mul_ne_zero _ (mt (root_test _ _).mp (notMem_erase _ _))
    apply char
    · exact card_pos.mpr ⟨i,mem_filter.mpr ⟨h.1,rfl⟩⟩
    · exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  · intro y _ ne
    rw [eval_mul,(root_test _ _).mpr (mem_erase.mpr ⟨ne.symm,hx⟩),mul_zero]

theorem guard_ne (a : E) : L.guard a ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  exact prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)

def Trial (i : Link) (t : CopyTrial E) :=
  Recorded t.1 (L.compare i) ∧
  ∀ a, Recorded (t.2 a) (L.guard a * L.numerator a)

theorem hidden (char : ∀ n : ℕ, 0 < n → n ≤ 133 → (n : E) ≠ 0)
    {i t} (h : L.broken i) (r : L.Trial i t) (z : E × E)
    (vanish : (L.guard z.1).eval z.2 ≠ 0 → (L.numerator z.1).eval z.2 = 0) :
    conceal t z := by
  by_contra! bad
  have no := not_or.mp bad
  have ha := fun hz => L.compare_ne h (keep no.1 r.1 hz)
  apply mul_ne_zero (L.guard_ne z.1) (L.pole char h ha)
  apply keep no.2 (r.2 z.1)
  rw [eval_mul]
  by_cases hz : (L.guard z.1).eval z.2 = 0
  · rw [hz,zero_mul]
  rw [vanish hz,mul_zero]

end Links

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

def projectedList (v : Fin 27 → E[X]) :=
  (∀ j, (v j).natDegree ≤ 1024) ∧ ∃ S : Finset Circle, 101951 ≤ S.card ∧
    ∀ i ∈ S, ∀ j, (v j).eval (D.b (D.t i)) = D.b (T.base i j)

omit [Fintype E] [Fintype K] in
theorem project {v} (h : listed D T v) : projectedList D T (fun j => v (baseCol j)) := by
  obtain ⟨S,sz,ag⟩ := h.2
  refine ⟨fun j => h.1 _,S,sz,fun i hi j => (ag i hi (baseCol j)).trans ?_⟩
  simp only [word,baseCol,j.isLt,↓reduceDIte]

/-- The two helper lanes encode the cleared signed reciprocal sums.
The active sum is the total minus the inactive sum. -/
def LogUp (L : Links E) (z : E × E) (lane : Fin 33) (a b : Fin 4) (v : Tuple E) :=
  (∀ i, A.rows (w .copy) (data D v) i lane = 0) → (L.guard z.1).eval z.2 ≠ 0 →
  (L.numerator z.1).eval z.2 =
    (L.reduced z.1).eval z.2 * (A.sums (data D v) a - A.sums (data D v) b)

structure CopyTests (layout : (Fin 27 → Row → E) → Links E) : Prop where
  char : ∀ n : ℕ, 0 < n → n ≤ 133 → (n : E) ≠ 0
  links : ∀ t i, A.link t i = if i ∈ (layout t).enabled then
    (layout t).src i - (layout t).dst i else 0
  tests : ∀ u, projectedList D T u →
    let L := layout (fun j => D.read (u j))
    (∃ i, L.broken i) → ∃ i, L.broken i ∧ ∃ j,
      let pair := (msg D m w p .copy : Copies E) j
      L.Trial i pair.1 ∧ L.Trial i pair.2
  equations : ∀ v, listed D T v → InCode D v →
    let z : Challenges E := w .copy
    let L := layout (trace D v)
    LogUp D A m w L z.1 31 0 1 v ∧ LogUp D A m w L z.2 32 2 3 v

theorem copy_links {layout} (tests : CopyTests D A m T w p layout)
    (safe : Safe D m w p) {v} (hv : listed D T v) (code : InCode D v)
    (valid : ValidRows D A m w v) : ∀ i, A.link (trace D v) i = 0 := by
  intro i
  rw [tests.links]
  split
  · rename_i en
    apply sub_eq_zero.mpr
    by_contra ne
    let L := layout (trace D v)
    obtain ⟨k,hk,j,r,s⟩ := tests.tests _ (project D T hv) ⟨i,en,ne⟩
    obtain ⟨l₁,l₂⟩ := tests.equations _ hv code
    have h (i j) := unpack (valid.1 i) j
    apply safe .copy
    refine ⟨j,L.hidden tests.char hk r _ ?_,L.hidden tests.char hk s _ ?_⟩
    · intro hg
      rw [l₁ (fun i => h i _) hg,valid.2,valid.2,sub_self,mul_zero]
    · intro hg
      rw [l₂ (fun i => h i _) hg,valid.2,valid.2,sub_self,mul_zero]
  · rfl

#print axioms Links.pole
#print axioms copy_links
end V2.Sound.IOP
