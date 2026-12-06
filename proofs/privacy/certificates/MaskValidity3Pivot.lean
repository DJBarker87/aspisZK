import MaskValidity2PivotToy
import MaskValidity3

/-! Pivot restatement of the generalised all-mask boundary interface of `MaskValidity3`.

Same method as `MaskValidity2Pivot`: the all-false vector in `paddingSupport`, `paddingWeight`,
`hzero` and the balancing/`inactiveL` maps is replaced by the explicit parameter `pivot`; every
other field is unchanged.  Old instances embed: `MaskNoninterferenceAt.toThree` (pivot version of
`of_v2`) and the old structure at the all-false vector (`MaskNoninterference3At.ofOld3`,
`all_masks3_of_pivot`).  The toy at pivot = all-true places the "active" read row at the
all-false row (the roles of the two Boolean corner rows are exchanged relative to the old
toy, since the old active row was the all-true row, which is the pivot here).
No lemma depends on `pivot = all-false`.  Source helper statements only. -/
noncomputable section
open scoped BigOperators
namespace PTOP.MaskValidity3Pivot
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot MaskValidity2Pivot
open PTOP.SpecAttempt (Public)
open PTOP.MaskValidity2 (point basis view basis_point mle_point cube_sum Row)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}

structure MaskNoninterference3At (pivot : Row n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (bSource : B →+ Columns F n) (T : Columns F n) where
  witnessBalanced : ∀ i, inactiveLAt pivot c.inactive (T (uLane i)) = 0
  maskBalanced : ∀ b i, inactiveLAt pivot c.inactive (bSource b (uLane i)) = 0
  Read : Row n → Fin 3 → Fin 16 → Prop
  core : Row n → (Fin 3 → Fin 17 → F) → F
  weight : Row n → F
  Read26 : Row n → Fin 3 → Prop
  core_reads3 : ∀ r U V,
    (∀ p i, Read r p i → U p ⟨i.val, by omega⟩ = V p ⟨i.val, by omega⟩) →
    (∀ p, Read26 r p → U p 16 = V p 16) →
      core r U = core r V
  decompose : ∀ C r, terminal (view c.shift C (point r)) (point r) c.challenge =
    core r (view c.shift C (point r)) + weight r * C 26 r
  readSupport : ∀ b r p i s, Read r p i →
    basis (claimPoints c.shift (point r) p) s ≠ 0 →
      bSource b (uLane ⟨i.val, by omega⟩) s = 0
  read26Support : ∀ b r p s, Read26 r p →
    basis (claimPoints c.shift (point r) p) s ≠ 0 → bSource b 26 s = 0
  paddingSupport : ∀ b r, r ≠ pivot → r ∉ c.inactive → bSource b 26 r = 0
  paddingWeight : ∀ r, r = pivot ∨ r ∈ c.inactive → weight r = weight pivot

variable {pivot : Row n} {terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F}
    {c : Public F E Ch n m nq} {bSource : B →+ Columns F n} {T : Columns F n}

/-- Selected claims are unchanged; the support test is per physical cell. -/
theorem read_unchanged3 (h : MaskNoninterference3At pivot terminal c bSource T)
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

theorem read26_unchanged (h : MaskNoninterference3At pivot terminal c bSource T)
    (b : B) (r : Row n) (p : Fin 3) (hr : h.Read26 r p) :
    view c.shift (T+bSource b) (point r) p 16 =
      view c.shift T (point r) p 16 := by
  unfold view
  change mle (T (uLane _) + bSource b (uLane _)) _ = _
  rw [show mle (T (uLane _) + bSource b (uLane _)) _ =
    mle (T (uLane _)) _ + mle (bSource b (uLane _)) _ from (mleL _).map_add _ _]
  suffices hz : mle (bSource b (uLane 16))
      (claimPoints c.shift (point r) p) = 0 by rw [hz, add_zero]
  change (∑ s, basis (claimPoints c.shift (point r) p) s * bSource b (uLane _) s) = 0
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : basis (claimPoints c.shift (point r) p) s = 0
  · rw [hs, zero_mul]
  · change basis (claimPoints c.shift (point r) p) s * bSource b 26 s = 0
    rw [h.read26Support b r p s hr hs, mul_zero]

theorem all_masks3 (aSource : A →+ Columns F n)
    (hpivot : pivot ∉ c.inactive)
    (h : MaskNoninterference3At pivot terminal c bSource T)
    (zeroBoundary : cube n (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns pivot c.inactive aSource bSource T 0 0))).1) x c.challenge) = 0) :
    boundaryValid pivot aSource bSource terminal c T := by
  have summand (a : A) (b : B) (r : Row n) :
      terminal (view c.shift (sourceColumns pivot c.inactive aSource bSource T a b) (point r))
        (point r) c.challenge =
      terminal (view c.shift T (point r)) (point r) c.challenge +
        h.weight r * bSource b 26 r := by
    rw [source_view pivot c.inactive aSource bSource T h.witnessBalanced h.maskBalanced,
      h.decompose, h.decompose]
    rw [h.core_reads3 r _ _ (fun p i hi => read_unchanged3 h b r p i hi)
      (fun p hp => read26_unchanged h b r p hp)]
    simp only [Pi.add_apply]
    ring
  have sum_eq (a : A) (b : B) :
      cube n (fun x => terminal
        ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
          (sourceColumns pivot c.inactive aSource bSource T a b))).1) x c.challenge) =
      cube n (fun x => terminal (view c.shift T x) x c.challenge) := by
    rw [cube_sum, cube_sum]
    change (∑ r, terminal (view c.shift (sourceColumns pivot c.inactive aSource bSource T a b)
      (point r)) (point r) c.challenge) = _
    simp_rw [summand a b]
    rw [Finset.sum_add_distrib, weighted_padding pivot c.inactive hpivot _ h.weight
      (h.paddingSupport b) h.paddingWeight (h.maskBalanced b 16), add_zero]
  intro a b
  exact (sum_eq a b).trans ((sum_eq 0 0).symm.trans zeroBoundary)

theorem zero_boundary_iff3 (aSource : A →+ Columns F n)
    (h : MaskNoninterference3At pivot terminal c bSource T) :
    (cube n (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns pivot c.inactive aSource bSource T 0 0))).1) x c.challenge) = 0) ↔
    cube n (fun x => terminal (view c.shift T x) x c.challenge) = 0 := by
  have hv (x : List F) := source_view pivot c.inactive aSource bSource T
    h.witnessBalanced h.maskBalanced c.shift 0 0 x
  simp only [map_zero, add_zero] at hv
  simp only [show (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns pivot c.inactive aSource bSource T 0 0))).1) x c.challenge) =
      (fun x => terminal (view c.shift T x) x c.challenge) from by
    funext x; exact congrArg (fun v => terminal v x c.challenge) (hv x)]

theorem issued_valid3 {C : Type*} (issued : C → Public F E Ch n m nq)
    (aSource : A →+ Columns F n)
    (hpivot : ∀ j, pivot ∉ (issued j).inactive)
    (h : ∀ j, MaskNoninterference3At pivot terminal (issued j) bSource T)
    (hz : ∀ j, cube n (fun x => terminal (view (issued j).shift T x) x
      (issued j).challenge) = 0) : specValid pivot aSource bSource terminal issued T := by
  intro j
  exact all_masks3 aSource (hpivot j) (h j) ((zero_boundary_iff3 aSource (h j)).mpr (hz j))

/-- Every pivot instance of the version-2 interface embeds without changing any field. -/
def toThree (h : MaskNoninterferenceAt pivot terminal c bSource T) :
    MaskNoninterference3At pivot terminal c bSource T where
  witnessBalanced := h.witnessBalanced
  maskBalanced := h.maskBalanced
  Read := h.Read
  core := h.core
  weight := h.weight
  Read26 := fun _ _ => False
  core_reads3 := fun r U V ht _ => h.core_reads r U V ht
  decompose := h.decompose
  readSupport := h.readSupport
  read26Support := by intros; contradiction
  paddingSupport := h.paddingSupport
  paddingWeight := h.paddingWeight

/-- The old structure is a pivot instance at the all-false vector, field by field. -/
def MaskNoninterference3At.ofOld3
    (h : PTOP.MaskValidity3.MaskNoninterference3 terminal c bSource T) :
    MaskNoninterference3At (fun _ => false) terminal c bSource T where
  witnessBalanced := by intro i; rw [inactiveLAt_false]; exact h.witnessBalanced i
  maskBalanced := by intro b i; rw [inactiveLAt_false]; exact h.maskBalanced b i
  Read := h.Read
  core := h.core
  weight := h.weight
  Read26 := h.Read26
  core_reads3 := h.core_reads3
  decompose := h.decompose
  readSupport := h.readSupport
  read26Support := h.read26Support
  paddingSupport := h.paddingSupport
  paddingWeight := h.paddingWeight

/-- The existing `MaskValidity3.all_masks3`, derived from the pivot theorem. -/
theorem all_masks3_of_pivot (aSource : A →+ Columns F n)
    (hzero : (fun _ => false) ∉ c.inactive)
    (h : PTOP.MaskValidity3.MaskNoninterference3 terminal c bSource T)
    (zeroBoundary : cube n (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (PTOP.LateRows.sourceColumns c.inactive aSource bSource T 0 0))).1) x c.challenge) = 0) :
    PTOP.SpecAttempt.boundaryValid aSource bSource terminal c T := by
  refine (boundaryValid_false_iff aSource bSource terminal c T).mp ?_
  refine all_masks3 (pivot := fun _ => false) aSource hzero (MaskNoninterference3At.ofOld3 h) ?_
  rw [sourceColumns_false]
  exact zeroBoundary

namespace ToyAt
open PTOP.MaskValidity2.Toy (p q pq pub source)
open PTOP.MaskValidity2Pivot.ToyAt (allTrue_ne_p allTrue_ne_q hpivot balanced_source)

/-- The active read row of the pivot toy: the all-false row (not the pivot, not inactive). -/
def active : Row 4 := fun _ => false

theorem active_ne_p : active ≠ p := by
  intro h
  have := congrFun h 0
  norm_num [active, p] at this

theorem active_ne_q : active ≠ q := by
  intro h
  have := congrFun h 1
  norm_num [active, q] at this

theorem active_ne_pivot : active ≠ (allTrue : Row 4) := by
  intro h
  have := congrFun h 0
  norm_num [active, allTrue] at this

theorem shift_point (r : Row 4) (j : Fin 3) :
    claimPoints pub.shift (point r : List ℚ) j = point r := by
  fin_cases j <;> rfl

def toyTerminal3 (U : Fin 3 → Fin 17 → ℚ) (x : List ℚ) (_ : Unit) : ℚ :=
  basis x active * ((U 0 0 + 1) * U 0 16) + (1 - basis x active) * U 0 16

theorem at_row (C : Columns ℚ 4) (r : Row 4) :
    toyTerminal3 (view pub.shift C (point r)) (point r) () =
      if r = active then (C 0 r + 1) * C 26 r else C 26 r := by
  simp only [toyTerminal3, basis_point, view, shift_point, mle_point]
  by_cases hr : r = active
  · simp [hr, uLane]
  · simp [hr, Ne.symm hr, uLane]

theorem source_active (b : ℚ) (l : Fin 29) : source b l active = 0 := by
  simp [source, active_ne_p, active_ne_q]

def noninterference :
    MaskNoninterference3At (allTrue : Row 4) toyTerminal3 pub source (0 : Columns ℚ 4) where
  witnessBalanced := by intro i; exact map_zero _
  maskBalanced := balanced_source
  Read r j i := r = active ∧ j = 0 ∧ i = 0
  Read26 r j := r = active ∧ j = 0
  core r U := if r = active then (U 0 0 + 1) * U 0 16 else 0
  weight r := if r = active then 0 else 1
  core_reads3 := by
    intro r U V ht hh
    by_cases hr : r = active
    · simp only [hr, ↓reduceIte]
      have he := ht 0 0 ⟨hr, rfl, rfl⟩
      change U 0 0 = V 0 0 at he
      rw [he, hh 0 ⟨hr, rfl⟩]
    · simp [hr]
  decompose := by
    intro C r
    rw [at_row]
    by_cases hr : r = active <;>
      simp [hr, view, shift_point, mle_point, uLane]
  readSupport := by
    intro b r j i s hr hs
    rcases hr with ⟨rfl, rfl, rfl⟩
    rw [shift_point, basis_point] at hs
    have he : s = active := by
      by_contra hn
      exact hs (by simp [hn])
    subst s
    exact source_active b _
  read26Support := by
    intro b r j s hr hs
    rcases hr with ⟨rfl, rfl⟩
    rw [shift_point, basis_point] at hs
    have he : s = active := by
      by_contra hn
      exact hs (by simp [hn])
    subst s
    exact source_active b _
  paddingSupport := PTOP.MaskValidity2Pivot.ToyAt.noninterference.paddingSupport
  paddingWeight := by
    intro r hr
    have hn : r ≠ active := by
      rcases hr with hr | hr
      · exact fun he => active_ne_pivot (he.symm.trans hr)
      · simp only [pub, PTOP.MaskValidity2.Toy.inactive, Finset.mem_insert,
          Finset.mem_singleton] at hr
        rcases hr with hr | hr
        · exact fun he => active_ne_p (he.symm.trans hr)
        · exact fun he => active_ne_q (he.symm.trans hr)
    simp [hn, Ne.symm active_ne_pivot]

theorem witness_boundary : cube 4 (fun x => toyTerminal3
    (view pub.shift (0 : Columns ℚ 4) x) x ()) = 0 := by
  have hz (x : List ℚ) : toyTerminal3 (view pub.shift (0 : Columns ℚ 4) x) x () = 0 := by
    simp [toyTerminal3, view, mle]
  simp_rw [hz]
  exact (cube_const 4 0).trans (mul_zero _)

theorem valid : boundaryValid (allTrue : Row 4) (0 : ℚ →+ Columns ℚ 4) source toyTerminal3 pub 0 :=
  all_masks3 0 hpivot noninterference
    ((zero_boundary_iff3 0 noninterference).mpr witness_boundary)

theorem trace_claim_changes :
    view pub.shift (sourceColumns (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4)
      source 0 0 1) (point p) 0 0 = 1 := by
  rw [source_view (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) source 0
    noninterference.witnessBalanced noninterference.maskBalanced]
  simp [view, pub, claimPoints, mle_point, uLane, source]

theorem padding_cell_changes : source 1 26 p = 1 := by simp [source]

theorem padding_terminal_changes :
    toyTerminal3 (view pub.shift (sourceColumns (allTrue : Row 4) pub.inactive
      (0 : ℚ →+ Columns ℚ 4) source 0 0 1) (point p)) (point p) () = 1 := by
  rw [source_view (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) source 0
    noninterference.witnessBalanced noninterference.maskBalanced, at_row]
  simp [Ne.symm active_ne_p, source]

/-- Probe arbitrary trace/helper values without enumerating the cube. -/
def probe (k h : ℚ) : Columns ℚ 4 := fun l _ =>
  if l = 0 then k else if l = 26 then h else 0

theorem probe_trace (k h : ℚ) (j : Fin 3) (i : Fin 16) :
    view pub.shift (probe k h) (point active) j ⟨i.val, by omega⟩ =
      if i.val = 0 then k else 0 := by
  simp only [view, shift_point, mle_point]
  have hn : (uLane ⟨i.val, by omega⟩ : Fin 29) ≠ 26 := by
    simp only [uLane, i.isLt, ↓reduceDIte]
    intro he
    have hh := congrArg Fin.val he
    change i.val = 26 at hh
    have hi := i.isLt
    omega
  have hz : (uLane ⟨i.val, by omega⟩ : Fin 29) = 0 ↔ i.val = 0 := by
    simp only [uLane, i.isLt, ↓reduceDIte]
    exact Fin.ext_iff
  simp only [probe, ite_eq_right hn, hz]

/-- No trace-only core and public weight can decompose `toyTerminal3`: the pivot version of the
version-2 interface still has no instance for it, so `Read26` is needed at the pivot as well. -/
theorem old_decompose_false :
    ¬ ∃ (Read : Row 4 → Fin 3 → Fin 16 → Prop)
      (core : Row 4 → (Fin 3 → Fin 17 → ℚ) → ℚ) (weight : Row 4 → ℚ),
      (∀ r U V, (∀ j i, Read r j i → U j ⟨i.val, by omega⟩ =
        V j ⟨i.val, by omega⟩) → core r U = core r V) ∧
      (∀ C r, toyTerminal3 (view pub.shift C (point r)) (point r) () =
        core r (view pub.shift C (point r)) + weight r * C 26 r) := by
  rintro ⟨Read, core, weight, hc, hd⟩
  have same (k : ℚ) : core active (view pub.shift (probe k 1) (point active)) =
      core active (view pub.shift (probe k 0) (point active)) := by
    apply hc
    intro j i _
    rw [probe_trace, probe_trace]
  have e00 := hd (probe 0 0) active
  have e01 := hd (probe 0 1) active
  have e10 := hd (probe 1 0) active
  have e11 := hd (probe 1 1) active
  rw [same 0] at e01
  rw [same 1] at e11
  simp only [at_row, ite_true, probe] at e00 e01 e10 e11
  norm_num at e00 e01 e10 e11
  linarith

theorem no_old_instance :
    ¬ Nonempty (MaskNoninterferenceAt (allTrue : Row 4) toyTerminal3 pub source
      (0 : Columns ℚ 4)) := by
  rintro ⟨h⟩
  exact old_decompose_false ⟨h.Read, h.core, h.weight, h.core_reads, h.decompose⟩

/-- A selected helper-cell write; it also violates paddingSupport, since the selected unshifted
active row is outside I and not the pivot. B2 still holds. -/
def badSource : ℚ →+ Columns ℚ 4 where
  toFun b l r := if l = 26 ∧ r = active then b else 0
  map_zero' := by ext l r; simp
  map_add' b d := by ext l r; dsimp; split_ifs <;> simp

theorem bad_balanced (b : ℚ) (i : Fin 17) :
    inactiveLAt (allTrue : Row 4) pub.inactive (badSource b (uLane i)) = 0 := by
  change badSource b (uLane i) allTrue + ∑ j ∈ pub.inactive, badSource b (uLane i) j = 0
  simp [pub, PTOP.MaskValidity2.Toy.inactive, badSource, Ne.symm active_ne_pivot,
    Ne.symm active_ne_p, Ne.symm active_ne_q, active_ne_pivot, active_ne_p, active_ne_q]

theorem read26Support_fails : ¬ (∀ b r j s, noninterference.Read26 r j →
    basis (claimPoints pub.shift (point r) j) s ≠ 0 → badSource b 26 s = 0) := by
  intro h
  have he := h 1 active 0 active ⟨rfl, rfl⟩
    (by rw [shift_point, basis_point]; norm_num)
  norm_num [badSource] at he

theorem bad_boundary (b : ℚ) : cube 4 (fun x => toyTerminal3
    ((traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift x
      (sourceColumns (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 b))).1)
      x ()) = b := by
  rw [cube_sum]
  change (∑ r, toyTerminal3 (view pub.shift
    (sourceColumns (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 b)
      (point r)) (point r) ()) = b
  have ht (r : Row 4) : toyTerminal3 (view pub.shift
      (sourceColumns (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0 0 b)
        (point r)) (point r) () = if r = active then b else 0 := by
    rw [source_view (allTrue : Row 4) pub.inactive (0 : ℚ →+ Columns ℚ 4) badSource 0
      (fun _ => map_zero _) bad_balanced, at_row]
    by_cases hr : r = active <;> simp [hr, badSource]
  simp_rw [ht]
  simp

theorem violator : ¬ boundaryValid (allTrue : Row 4) (0 : ℚ →+ Columns ℚ 4) badSource
    toyTerminal3 pub 0 := by
  intro h
  have hz := h 0 1
  rw [bad_boundary] at hz
  norm_num at hz
end ToyAt

#print axioms read_unchanged3
#print axioms read26_unchanged
#print axioms all_masks3
#print axioms zero_boundary_iff3
#print axioms issued_valid3
#print axioms toThree
#print axioms MaskNoninterference3At.ofOld3
#print axioms all_masks3_of_pivot
#print axioms ToyAt.active_ne_p
#print axioms ToyAt.active_ne_q
#print axioms ToyAt.active_ne_pivot
#print axioms ToyAt.shift_point
#print axioms ToyAt.toyTerminal3
#print axioms ToyAt.at_row
#print axioms ToyAt.source_active
#print axioms ToyAt.noninterference
#print axioms ToyAt.witness_boundary
#print axioms ToyAt.valid
#print axioms ToyAt.trace_claim_changes
#print axioms ToyAt.padding_cell_changes
#print axioms ToyAt.padding_terminal_changes
#print axioms ToyAt.probe
#print axioms ToyAt.probe_trace
#print axioms ToyAt.old_decompose_false
#print axioms ToyAt.no_old_instance
#print axioms ToyAt.badSource
#print axioms ToyAt.bad_balanced
#print axioms ToyAt.read26Support_fails
#print axioms ToyAt.bad_boundary
#print axioms ToyAt.violator
end PTOP.MaskValidity3Pivot
