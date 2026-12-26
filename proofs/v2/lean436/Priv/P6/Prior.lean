import P5.Privacy

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF
open scoped Classical
variable {K S V B Z : Type} {U a n m q : ℕ} (h : History K U a)

/-- Unpinned calls that precede the private schedule use the background oracle.
The returned word is the same on a hit, including a repeat of the statement. -/
def prefetch (k : K) : Fin U × History K U (a+1) :=
  ((initial h k).getD (h.base k), ⟨h.base,Fin.cons k h.prior⟩)

theorem fetched (k : K) :
    (prefetch h k).1 = h.base k ∧
    initial (prefetch h k).2 = Function.update (initial h) k (some (h.base k)) := by
  constructor
  · simp only [prefetch,initial]
    split <;> rfl
  · funext j
    have eq : (∃ i, (prefetch h k).2.prior i = j) ↔ k = j ∨ ∃ i, h.prior i = j := by
      constructor
      · rintro ⟨i,hi⟩
        cases i using Fin.cases with
        | zero => exact .inl hi
        | succ i => exact .inr ⟨i,by simpa [prefetch] using hi⟩
      · rintro (rfl|⟨i,hi⟩)
        · exact ⟨0,rfl⟩
        · exact ⟨i.succ,by simpa [prefetch] using hi⟩
    by_cases hj : j = k
    · subst j
      rw [Function.update_self,initial,if_pos (eq.mpr (.inl rfl))]
      rfl
    · simp only [Function.update_of_ne hj,initial,eq,or_iff_right (Ne.symm hj)]
      rfl

variable [NeZero U] [Fintype B] [Nonempty B]

theorem publicDigest (k : K) (build : Fin U → Circuit K S V B Z U n m q)
    (d : ∀ b, Wiring (build (h.base k)) b) :
    Close (experiment (execute (prefetch h k).2 (build (prefetch h k).1)))
      (((uniformOfFintype B).map (build (h.base k)).observe).bind
        (applyPublic (prefetch h k).2 (build (h.base k)).publicView))
      (cost n m (a+1) q / (U : ℝ)) := by
  rw [(fetched h k).1]
  exact coupled _ _ d

#print axioms fetched
#print axioms publicDigest
end V2.ZK.Hybrid.Lazy
