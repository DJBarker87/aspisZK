import PathSuccessor
import PathInitial
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false

noncomputable def inclusiveRow (lo hi h : Usize) : Result Bool :=
  core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
    core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ⟨lo,hi,false⟩ h

/-- Exact local boundary, without any specification of the external row. -/
theorem node_kind_true_boundary (h : Usize) :
    node_kind h = ok true ↔
      inclusiveRow 4#usize 24#usize h = ok true ∨
      (inclusiveRow 4#usize 24#usize h = ok false ∧
       inclusiveRow 33#usize 56#usize h = ok true) := by
  unfold node_kind core.ops.range.RangeInclusive.new
  simp only [bind_ok]
  change ((do let b ← inclusiveRow 4#usize 24#usize h
              if b then ok true else inclusiveRow 33#usize 56#usize h) = ok true) ↔ _
  constructor
  · intro hx
    obtain ⟨b,hb,hrest⟩ := I1.bind_returns _ _ _ hx
    cases b
    · exact Or.inr ⟨hb,by simpa only [Bool.false_eq_true,↓reduceIte] using hrest⟩
    · exact Or.inl hb
  · intro hx
    rcases hx with hx | ⟨hx,hy⟩
    · simp only [hx,bind_ok,↓reduceIte]
    · simp only [hx,bind_ok,Bool.false_eq_true,↓reduceIte,hy]

/-- The initial sponge branch requires these exact rows, even at h=3. -/
theorem node_kind_false_boundary (h : Usize) :
    node_kind h = ok false ↔
      inclusiveRow 4#usize 24#usize h = ok false ∧
      inclusiveRow 33#usize 56#usize h = ok false := by
  unfold node_kind core.ops.range.RangeInclusive.new
  simp only [bind_ok]
  change ((do let b ← inclusiveRow 4#usize 24#usize h
              if b then ok true else inclusiveRow 33#usize 56#usize h) = ok false) ↔ _
  constructor
  · intro hx
    obtain ⟨b,hb,hrest⟩ := I1.bind_returns _ _ _ hx
    cases b
    · exact ⟨hb,by simpa only [Bool.false_eq_true,↓reduceIte] using hrest⟩
    · simp only [↓reduceIte] at hrest
      cases Result.ok_injective hrest
  · rintro ⟨hx,hy⟩
    simp only [hx,bind_ok,Bool.false_eq_true,↓reduceIte,hy]

theorem zero_kind_false_boundary (p : RP) (h : Usize) :
    zero_kind p h = ok false ↔
      p.transfer = true ∨ (p.transfer = false ∧
        inclusiveRow 27#usize 29#usize h = ok false) := by
  unfold zero_kind core.ops.range.RangeInclusive.new
  cases ht : p.transfer <;> simp [ht,bind_ok,inclusiveRow]

#print axioms node_kind_true_boundary
#print axioms node_kind_false_boundary
#print axioms zero_kind_false_boundary
end I2
