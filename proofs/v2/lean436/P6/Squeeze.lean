import P6.Route

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange

variable {Q : ℕ} (e : Fin orderF ≃ F) (t : Trace)

/-- A repeat is read at its first occurrence. A missing request or a
missing reservation has no value in this reader. -/
def issue (x : Bytes) (i : Fin Q) (r : Reservoir e Q) (y : Digest) :=
  entry t i = some (x,y) ∧ (beforeRead t i).lookup x = none ∧
  assignment e t i = some r

def squeeze (x : Bytes) (r : Reservoir e Q) : Option Digest :=
  if h : ∃ y, ∃ i, issue e t x i r y then some h.choose else none

theorem unmatched (x : Bytes) (r : Reservoir e Q) :
    squeeze e t x r = none ↔ ¬∃ y, ∃ i, issue e t x i r y := by
  unfold squeeze
  split <;> simp_all only [not_true_eq_false,not_false_eq_true,reduceCtorEq]

variable {e t} {u : User} {l : Log Bytes (Raw (v2 e))}
    (v : Lift e u Q t l) {x : Bytes} {i : Fin Q} {r : Reservoir e Q} {y : Digest}

include v in
theorem issued (h : issue e t x i r y) :
    r.1 < i ∧ y = bundle e ((v.calls r.1).2,v.noise r.1) r.2 := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨z,hz,hv⟩ := records v i
  rw [hz,Option.some.injEq,Prod.mk.injEq] at a
  rw [a.1,b,Option.getD_none] at hv
  rw [← a.2,hv]
  exact reservedWord v i r ((assignedAt v i).symm.trans c)

include v in
theorem squeezeLaw :
    squeeze e t x r = some y ↔ ∃ i, issue e t x i r y := by
  unfold squeeze
  split
  · rename_i h
    constructor
    · intro eq
      rw [← Option.some.inj eq]
      exact h.choose_spec
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := h.choose_spec
      exact congrArg some ((issued v hj).2.trans (issued v hi).2.symm)
  · rename_i h
    exact iff_of_false (by simp) (fun he => h ⟨y,he⟩)

theorem noFallback (h : squeeze e t x r = some y) :
    y = bundle e ((v.calls r.1).2,v.noise r.1) r.2 := by
  obtain ⟨i,hi⟩ := (squeezeLaw v).mp h
  exact (issued v hi).2

#print axioms unmatched
#print axioms issued
#print axioms squeezeLaw
#print axioms noFallback
end V2.Sound.RO.Exchange
