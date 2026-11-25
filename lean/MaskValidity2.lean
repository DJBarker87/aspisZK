import MaskValidity

/-! All-mask boundary reduction for already balanced trace sources.
The terminal's constraint part reads selected trace claims; its remaining
part is linear in the unshifted H1 claim. No real terminal is attached here.
A corrected ConcreteSources instance needs eligible : Fin 16 → Finset (Row n)
and a dependent cell for each lane, inside I and unread in that lane (not row
zero). Fill the other eligible cells freely and choose that dependent value
to make inactiveL zero. The full generated mask, including the dependent cell,
must satisfy readSupport and B2. H1 needs paddingSupport and B2; the concrete
terminal must supply core_reads, decompose, and paddingWeight. Witness B1 and
the witness-only boundary remain separate real-witness obligations.
- Consistent physical inactive set: Boolean zero together with `inactive`.
- Eligibility and dependent relation-free cells must be chosen PER LANE.
- A concrete b-source must preserve every selected access through Public.shift,
  including its per-lane dependent cell, and satisfy maskBalanced (B2).
  Free cells followed by specification balancing do not suffice.
- M/G/D a-columns never enter the terminal argument, without source hypotheses.
-/
noncomputable section
open scoped BigOperators
namespace PTOP.MaskValidity2
open ProtocolRecords EarlyRows LateRows SpecAttempt
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}

abbrev Row (n : ℕ) := Fin n → Bool

def point (r : Row n) : List F := List.ofFn (fun i => if r i then 1 else 0)

def basis (x : List F) (r : Row n) : F :=
  ∏ i : Fin n, if r i then x.getD i.val 0 else 1-x.getD i.val 0

def view (shift : Fin 2 → List F → List F) (C : Columns F n) (x : List F) :
    Fin 3 → Fin 17 → F := fun p i => mle (C (uLane i)) (claimPoints shift x p)

/-- No balance, support, or geometry assumption on the a-source. -/
theorem a_invisible (inactive : Finset (Row n))
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (T : Columns F n) (a : A) (b : B)
    (dc : Column F n →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F) (x : List F) :
    traceClaims (row25 dc shift x (sourceColumns inactive aSource bSource T a b)) =
      traceClaims (row25 dc shift x (bColumns (balanceColumns inactive (T+bSource b)))) :=
  by simpa only [sourceColumns] using
    (trace_sum dc shift x (balanceColumns inactive (aSource a))
      (balanceColumns inactive (T+bSource b)))

theorem balanced_fixed (inactive : Finset (Row n)) (C : Column F n)
    (h : inactiveL inactive C = 0) : balanced inactive C = C := by
  funext r
  simp only [balanced, LinearMap.coe_mk, AddHom.coe_mk]
  change (if r = (fun _ => false) then -(∑ j ∈ inactive, C j) else C r) = C r
  split_ifs with hr
  · subst r
    change C (fun _ => false) + ∑ j ∈ inactive, C j = 0 at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  · rfl

/-- B1 and B2 concern exactly lanes 0..15 and 26, via uLane. -/
theorem balance_fixed (inactive : Finset (Row n))
    (bSource : B →+ Columns F n) (T : Columns F n)
    (witnessBalanced : ∀ i, inactiveL inactive (T (uLane i)) = 0)
    (maskBalanced : ∀ b i, inactiveL inactive (bSource b (uLane i)) = 0) (b : B) :
    bColumns (balanceColumns inactive (T+bSource b)) = bColumns (T+bSource b) := by
  funext l
  by_cases hl : aLane l
  · simp [bColumns, hl]
  · have hi : ∃ i, uLane i = l := by
      by_cases hlt : l.val < 16
      · exact ⟨⟨l.val, by omega⟩, by simp [uLane, hlt]⟩
      · have he : l = (26 : Fin 29) := by
          apply Fin.ext
          simp only [aLane] at hl
          omega
        exact ⟨16, by simp [uLane, he]⟩
    obtain ⟨i, rfl⟩ := hi
    simp only [bColumns, not_a_uLane, ↓reduceIte]
    simp only [balanceColumns, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    apply balanced_fixed
    change inactiveL inactive (T (uLane i) + bSource b (uLane i)) = 0
    rw [map_add, witnessBalanced, maskBalanced, add_zero]

theorem source_view (inactive : Finset (Row n))
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n) (T : Columns F n)
    (hw : ∀ i, inactiveL inactive (T (uLane i)) = 0)
    (hb : ∀ b i, inactiveL inactive (bSource b (uLane i)) = 0)
    (shift : Fin 2 → List F → List F) (a : A) (b : B) (x : List F) :
    view shift (sourceColumns inactive aSource bSource T a b) x = view shift (T+bSource b) x := by
  unfold view
  have h := congrArg Prod.fst (a_invisible inactive aSource bSource T a b
    (0 : Column F n →ₗ[F] Vec F 56) shift x)
  rw [balance_fixed inactive bSource T hw hb b] at h
  funext p i
  have hi := congrFun (congrFun h p) i
  simpa only [traceClaims, row25, bColumns, not_a_uLane, ↓reduceIte] using hi

/-- Boolean interpolation uses a symbolic delta, not numeral expansion. -/
theorem basis_point (r s : Row n) : basis (point r : List F) s = if s = r then 1 else 0 := by
  by_cases h : s = r
  · subst s
    simp only [basis, ite_true]
    apply Finset.prod_eq_one
    intro i _
    cases hri : r i <;> simp [point, hri]
  · obtain ⟨i, hi⟩ : ∃ i, s i ≠ r i := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hs : s i <;> cases hr : r i <;> simp_all [point]

theorem mle_point (C : Column F n) (r : Row n) : mle C (point r) = C r := by
  change (∑ s, basis (point r) s * C s) = C r
  simp_rw [basis_point]
  simp

theorem cube_sum (f : List F → F) : cube n f = ∑ r : Row n, f (point r) := by
  induction n generalizing f with
  | zero => simp [cube, point, List.ofFn_zero]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
    simp [cube, ih, Fintype.sum_prod_type, point, List.ofFn_succ, Fin.consEquiv, add_comm]

/-- A terminal-only factorisation plus source-only support/balance facts.
`Read r p i` selects a trace access. Its physical row support includes the
multilinear basis at Public.shift, so no Boolean-shift assumption is hidden.
`weight` can combine mu and mu^2(1-A); only constancy on I is needed.
This is a sufficient interface, without claiming a unique weakest syntax. -/
structure MaskNoninterference
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (bSource : B →+ Columns F n) (T : Columns F n) where
  witnessBalanced : ∀ i, inactiveL c.inactive (T (uLane i)) = 0
  maskBalanced : ∀ b i, inactiveL c.inactive (bSource b (uLane i)) = 0
  Read : Row n → Fin 3 → Fin 16 → Prop
  core : Row n → (Fin 3 → Fin 17 → F) → F
  weight : Row n → F
  core_reads : ∀ r U V,
    (∀ p i, Read r p i → U p ⟨i.val, by omega⟩ = V p ⟨i.val, by omega⟩) →
      core r U = core r V
  decompose : ∀ C r, terminal (view c.shift C (point r)) (point r) c.challenge =
    core r (view c.shift C (point r)) + weight r * C 26 r
  readSupport : ∀ b r p i s, Read r p i →
    basis (claimPoints c.shift (point r) p) s ≠ 0 →
      bSource b (uLane ⟨i.val, by omega⟩) s = 0
  paddingSupport : ∀ b r, r ≠ (fun _ => false) → r ∉ c.inactive → bSource b 26 r = 0
  paddingWeight : ∀ r, r = (fun _ => false) ∨ r ∈ c.inactive →
    weight r = weight (fun _ => false)

theorem sum_supported (inactive : Finset (Row n))
    (hzero : (fun _ => false) ∉ inactive) (C : Column F n)
    (hs : ∀ r, r ≠ (fun _ => false) → r ∉ inactive → C r = 0) :
    (∑ r, C r) = inactiveL inactive C := by
  calc
    _ = ∑ r ∈ insert (fun _ => false) inactive, C r := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      exact hs r (fun h => hr (by simp [h])) (fun h => hr (by simp [h]))
    _ = _ := by rw [Finset.sum_insert hzero]; rfl

theorem weighted_padding (inactive : Finset (Row n))
    (hzero : (fun _ => false) ∉ inactive) (C : Column F n) (w : Row n → F)
    (hs : ∀ r, r ≠ (fun _ => false) → r ∉ inactive → C r = 0)
    (hw : ∀ r, r = (fun _ => false) ∨ r ∈ inactive → w r = w (fun _ => false))
    (hb : inactiveL inactive C = 0) : (∑ r, w r * C r) = 0 := by
  calc
    _ = w (fun _ => false) * ∑ r, C r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r = (fun _ => false) ∨ r ∈ inactive
      · rw [hw r hr]
      · rw [hs r (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h)), mul_zero, mul_zero]
    _ = 0 := by rw [sum_supported inactive hzero C hs, hb, mul_zero]

variable {terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F}
    {c : Public F E Ch n m nq} {bSource : B →+ Columns F n} {T : Columns F n}

/-- Selected claims are unchanged; the support test is per physical cell. -/
theorem read_unchanged (h : MaskNoninterference terminal c bSource T)
    (b : B) (r : Row n) (p : Fin 3) (i : Fin 16) (hr : h.Read r p i) :
    view c.shift (T+bSource b) (point r) p ⟨i.val, by omega⟩ =
      view c.shift T (point r) p ⟨i.val, by omega⟩ := by
  unfold view
  change mle (T (uLane _) + bSource b (uLane _)) _ = _
  rw [show mle (T (uLane _) + bSource b (uLane _)) _ =
    mle (T (uLane _)) _ + mle (bSource b (uLane _)) _ from (mleL _).map_add _ _]
  suffices hz : mle (bSource b (uLane ⟨i.val, by omega⟩))
      (claimPoints c.shift (point r) p) = 0 by rw [hz, add_zero]
  change (∑ s, basis (claimPoints c.shift (point r) p) s * bSource b (uLane _) s) = 0
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : basis (claimPoints c.shift (point r) p) s = 0
  · rw [hs, zero_mul]
  · rw [h.readSupport b r p i s hr hs, mul_zero]

/-- Zero-mask boundary plus structural facts yields every mask boundary.
Only the first conjunct of geo is required; other geometry is irrelevant here. -/
theorem all_masks (aSource : A →+ Columns F n)
    (hzero : (fun _ => false) ∉ c.inactive)
    (h : MaskNoninterference terminal c bSource T)
    (zeroBoundary : cube n (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns c.inactive aSource bSource T 0 0))).1) x c.challenge) = 0) :
    boundaryValid aSource bSource terminal c T := by
  have summand (a : A) (b : B) (r : Row n) :
      terminal (view c.shift (sourceColumns c.inactive aSource bSource T a b) (point r))
        (point r) c.challenge =
      terminal (view c.shift T (point r)) (point r) c.challenge +
        h.weight r * bSource b 26 r := by
    rw [source_view c.inactive aSource bSource T h.witnessBalanced h.maskBalanced,
      h.decompose, h.decompose]
    rw [h.core_reads r _ _ (fun p i hi => read_unchanged h b r p i hi)]
    simp only [Pi.add_apply]
    ring
  have sum_eq (a : A) (b : B) :
      cube n (fun x => terminal
        ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
          (sourceColumns c.inactive aSource bSource T a b))).1) x c.challenge) =
      cube n (fun x => terminal (view c.shift T x) x c.challenge) := by
    rw [cube_sum, cube_sum]
    change (∑ r, terminal (view c.shift (sourceColumns c.inactive aSource bSource T a b)
      (point r)) (point r) c.challenge) = _
    simp_rw [summand a b]
    rw [Finset.sum_add_distrib, weighted_padding c.inactive hzero _ h.weight
      (h.paddingSupport b) h.paddingWeight (h.maskBalanced b 16), add_zero]
  intro a b
  exact (sum_eq a b).trans ((sum_eq 0 0).symm.trans zeroBoundary)

/-- The zero-mask boundary is precisely a witness-only boundary under B1/B2. -/
theorem zero_boundary_iff (aSource : A →+ Columns F n)
    (h : MaskNoninterference terminal c bSource T) :
    (cube n (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns c.inactive aSource bSource T 0 0))).1) x c.challenge) = 0) ↔
    cube n (fun x => terminal (view c.shift T x) x c.challenge) = 0 := by
  have hv (x : List F) := source_view c.inactive aSource bSource T
    h.witnessBalanced h.maskBalanced c.shift 0 0 x
  simp only [map_zero, add_zero] at hv
  simp only [show (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns c.inactive aSource bSource T 0 0))).1) x c.challenge) =
      (fun x => terminal (view c.shift T x) x c.challenge) from by
    funext x; exact congrArg (fun v => terminal v x c.challenge) (hv x)]

theorem issued_valid {C : Type*} (issued : C → Public F E Ch n m nq)
    (aSource : A →+ Columns F n)
    (hzero : ∀ j, (fun _ => false) ∉ (issued j).inactive)
    (h : ∀ j, MaskNoninterference terminal (issued j) bSource T)
    (hz : ∀ j, cube n (fun x => terminal (view (issued j).shift T x) x
      (issued j).challenge) = 0) : specValid aSource bSource terminal issued T := by
  intro j
  exact all_masks aSource (hzero j) (h j) ((zero_boundary_iff aSource (h j)).mpr (hz j))

namespace Toy
/-- Four-dimensional cube: Public.order has its genuine 16-row carrier. -/
def p : Row 4 := fun i => i == 0
def q : Row 4 := fun i => i == 1

theorem pq : p ≠ q := by
  intro h
  have := congrFun h 0
  norm_num [p, q] at this

theorem pz : p ≠ (fun _ => false) := by
  intro h
  have := congrFun h 0
  norm_num [p] at this

theorem qz : q ≠ (fun _ => false) := by
  intro h
  have := congrFun h 1
  norm_num [q] at this

def inactive : Finset (Row 4) := {p,q}

def pub : Public ℚ ℚ Unit 4 1 0 where
  order := Fintype.equivOfCardEq (by norm_num [Fintype.card_fun])
  first := fun _ => 0
  inactive := inactive
  alpha := fun _ => 0
  shift := fun _ x => x
  zx := fun _ => 0
  zy := fun _ => 0
  embedding := RingHom.id ℚ
  gamma := 0
  kappa := 0
  alpha0 := 0
  alpha1 := 0
  node := fun _ => 0
  queries := Fin.elim0
  cx := Fin.elim0
  cy := Fin.elim0
  lx := Fin.elim0
  ly := Fin.elim0
  nodes := fun i => i.val
  w := fun _ _ => 0
  challenge := ()
  eta := 0

def source : ℚ →+ Columns ℚ 4 where
  toFun b l r := if l = 0 ∨ l = 26 then
    if r = p then b else if r = q then -b else 0 else 0
  map_zero' := by ext l r; simp
  map_add' b d := by ext l r; dsimp; split_ifs <;> simp [add_comm]

def toyTerminal (s : Fin 3 → Fin 17 → ℚ) (x : List ℚ) (_ : Unit) : ℚ :=
  basis x (fun _ : Fin 4 => false) * s 0 0 + s 0 16

theorem hzero : (fun _ => false) ∉ pub.inactive := by
  simp [pub, inactive, Ne.symm pz, Ne.symm qz]

/-- Even the full public geometry is satisfiable for this toy. -/
theorem geometry : geo pub := by
  refine ⟨hzero, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
    (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
    (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
    by norm_num, by norm_num, ?_⟩
  intro i j hij
  apply Fin.ext
  change (i.val : ℚ) = (j.val : ℚ) at hij
  exact_mod_cast hij

theorem balanced_source (b : ℚ) (i : Fin 17) :
    inactiveL pub.inactive (source b (uLane i)) = 0 := by
  simp [inactiveL, pub, inactive, source, pq, Ne.symm pq, Ne.symm pz, Ne.symm qz]
  split_ifs <;> ring

theorem source_zero (b : ℚ) (l : Fin 29) : source b l (fun _ => false) = 0 := by
  simp [source, Ne.symm pz, Ne.symm qz]

def noninterference : MaskNoninterference toyTerminal pub source (0 : Columns ℚ 4) where
  witnessBalanced := by intro i; exact map_zero _
  maskBalanced := balanced_source
  Read r j i := r = (fun _ => false) ∧ j = 0 ∧ i = 0
  core r U := if r = (fun _ => false) then U 0 0 else 0
  weight := fun _ => 1
  core_reads := by
    intro r U V h
    by_cases hr : r = (fun _ => false)
    · simp only [hr, ↓reduceIte]
      exact h 0 0 ⟨hr, rfl, rfl⟩
    · simp [hr]
  decompose := by
    intro C r
    simp only [toyTerminal, basis_point]
    unfold view
    change (if (fun _ => false) = r then 1 else 0) *
      mle (C (uLane 0)) (point r) + mle (C (uLane 16)) (point r) = _
    rw [mle_point, mle_point]
    by_cases hr : r = (fun _ => false)
    · simp [hr, uLane, view, pub, claimPoints, mle_point]
    · simp [hr, Ne.symm hr, uLane, view, pub, claimPoints, mle_point]
  readSupport := by
    intro b r j i s hr hs
    rcases hr with ⟨rfl, rfl, rfl⟩
    change basis (point (fun _ : Fin 4 => false) : List ℚ) s ≠ 0 at hs
    rw [basis_point] at hs
    have he : s = (fun _ => false) := by
      by_contra hn
      exact hs (by simp [hn])
    subst s
    exact source_zero b _
  paddingSupport := by
    intro b r _ hr
    have hp : r ≠ p := by intro he; exact hr (by simp [pub, inactive, he])
    have hq : r ≠ q := by intro he; exact hr (by simp [pub, inactive, he])
    simp [source, hp, hq]
  paddingWeight := by intros; rfl

theorem witness_boundary : cube 4 (fun x => toyTerminal (view pub.shift (0 : Columns ℚ 4) x)
    x pub.challenge) = 0 := by
  have hz (x : List ℚ) : toyTerminal (view pub.shift (0 : Columns ℚ 4) x)
      x pub.challenge = 0 := by
    simp [toyTerminal, view, mle]
  simp_rw [hz]
  exact (cube_const 4 0).trans (mul_zero _)

theorem valid : boundaryValid (0 : ℚ →+ Columns ℚ 4) source toyTerminal pub 0 :=
  all_masks 0 hzero noninterference ((zero_boundary_iff 0 noninterference).mpr witness_boundary)

/-- Trace cells really change even though the sole selected trace read does not. -/
theorem trace_changes : source 1 0 p = 1 := by simp [source]

/-- Padding changes the actual toyTerminal at inactive row p. -/
theorem padding_changes :
    toyTerminal (view pub.shift
      (sourceColumns pub.inactive (0 : ℚ →+ Columns ℚ 4) source 0 0 1) (point p))
      (point p) () = 1 := by
  rw [source_view pub.inactive (0 : ℚ →+ Columns ℚ 4) source 0
    noninterference.witnessBalanced noninterference.maskBalanced]
  simp only [zero_add]
  simp [toyTerminal, view, pub, claimPoints, mle_point, basis_point,
    Ne.symm pz, uLane, source]
theorem trace_claim_changes :
    view pub.shift
      (sourceColumns pub.inactive (0 : ℚ →+ Columns ℚ 4) source 0 0 1)
      (point p) 0 0 = 1 := by
  rw [source_view pub.inactive (0 : ℚ →+ Columns ℚ 4) source 0
    noninterference.witnessBalanced noninterference.maskBalanced]
  simp [view, pub, claimPoints, mle_point, uLane, source]

theorem padding_changes_pointwise :
    toyTerminal (view pub.shift
      (sourceColumns pub.inactive (0 : ℚ →+ Columns ℚ 4) source 0 0 1) (point p))
        (point p) () ≠ toyTerminal (view pub.shift (0 : Columns ℚ 4) (point p)) (point p) () := by
  rw [padding_changes]
  simp [toyTerminal, view, mle]

/-- This source retains B2 but writes the selected trace read at Boolean zero. -/
def badSource : ℚ →+ Columns ℚ 4 where
  toFun b l r := if l = 0 then
    if r = (fun _ => false) then b else if r = q then -b else 0 else 0
  map_zero' := by ext l r; simp
  map_add' b d := by ext l r; dsimp; split_ifs <;> simp [add_comm]

theorem bad_balanced (b : ℚ) (i : Fin 17) :
    inactiveL pub.inactive (badSource b (uLane i)) = 0 := by
  simp [inactiveL, pub, inactive, badSource, pq, pz, qz]
  split_ifs <;> ring

theorem bad_read : badSource 1 0 (fun _ => false) = 1 := by simp [badSource]

theorem bad_boundary (b : ℚ) : cube 4 (fun x => toyTerminal
    ((traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift x
      (sourceColumns pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 b))).1)
      x pub.challenge) = b := by
  rw [cube_sum]
  change (∑ r, toyTerminal (view pub.shift
    (sourceColumns pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 b)
      (point r)) (point r) ()) = b
  have ht (r : Row 4) : toyTerminal (view pub.shift
      (sourceColumns pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 b)
        (point r)) (point r) () = if r = (fun _ => false) then b else 0 := by
    rw [source_view pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0
      (fun _ => map_zero _) bad_balanced]
    simp only [zero_add]
    simp only [toyTerminal, basis_point]
    unfold view
    change (if (fun _ => false) = r then 1 else 0) *
      mle (badSource b (uLane 0)) (point r) + mle (badSource b (uLane 16)) (point r) = _
    rw [mle_point, mle_point]
    by_cases hr : r = (fun _ => false)
    · simp [hr, badSource, uLane]
    · simp [hr, Ne.symm hr, badSource, uLane]
  simp_rw [ht]
  simp

theorem violator_zero : cube 4 (fun x => toyTerminal
    ((traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift x
      (sourceColumns pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 0))).1)
      x pub.challenge) = 0 := bad_boundary 0

theorem violator : ¬ boundaryValid (0 : ℚ →+ Columns ℚ 4) badSource toyTerminal pub 0 := by
  intro h
  have hz := h 0 1
  rw [bad_boundary] at hz
  norm_num at hz
end Toy

/-- The first-pass diagnostic is a second violator: raw read support alone
leaves its inactive sum nonzero, and balance then changes the read cell.
The original diagnostic (n=1) is deliberately retained, not a Public instance. -/
theorem diagnostic_not_maskBalanced :
    inactiveL {fun _ : Fin 1 => true}
      (MaskValidity.diagnosticSource 1 0) ≠ 0 := by
  norm_num [inactiveL, MaskValidity.diagnosticSource]

theorem diagnostic_raw_support :
    ∀ b : ℚ, MaskValidity.diagnosticSource b 0 (fun _ => false) = 0 :=
  MaskValidity.raw_zero

theorem diagnostic_balance_changes :
    MaskValidity.diagnosticSource 1 0 (fun _ => false) ≠
      MaskValidity.diagnosticColumns 1 0 (fun _ => false) :=
  MaskValidity.balancing_changes_read_cell

#print axioms a_invisible
#print axioms balanced_fixed
#print axioms balance_fixed
#print axioms source_view
#print axioms basis_point
#print axioms mle_point
#print axioms cube_sum
#print axioms sum_supported
#print axioms weighted_padding
#print axioms read_unchanged
#print axioms all_masks
#print axioms zero_boundary_iff
#print axioms issued_valid
#print axioms Toy.pq
#print axioms Toy.pz
#print axioms Toy.qz
#print axioms Toy.geometry
#print axioms Toy.trace_claim_changes
#print axioms Toy.padding_changes_pointwise
#print axioms Toy.hzero
#print axioms Toy.balanced_source
#print axioms Toy.source_zero
#print axioms Toy.witness_boundary
#print axioms Toy.valid
#print axioms Toy.trace_changes
#print axioms Toy.padding_changes
#print axioms Toy.bad_balanced
#print axioms Toy.bad_read
#print axioms Toy.bad_boundary
#print axioms Toy.violator_zero
#print axioms Toy.violator
#print axioms diagnostic_not_maskBalanced
#print axioms diagnostic_raw_support
#print axioms diagnostic_balance_changes
#print axioms Toy.noninterference
end PTOP.MaskValidity2
