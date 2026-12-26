import ScriptProducer

-- Uses V2.Sound.RO.Exchange.{issue,squeeze} and Strict.Run.probe from P10/Read.lean.
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

variable {a b : Fin Q} {r : Reservoir e Q}

theorem assigned_iff :
    assignment e t a = some r ↔
      route e t a = some r ∧ ∀ j, j < a → route e t j ≠ some r := by
  unfold assignment
  split
  next h =>
    obtain ⟨j,lt,same⟩ := h
    exact iff_of_false (by simp) (fun h => h.2 j lt (same.trans h.1))
  next h =>
    exact ⟨fun ha => ⟨ha,fun j lt hj => h ⟨j,lt,hj.trans ha.symm⟩⟩,And.left⟩

theorem unique_issue {x x' : Bytes} {y y' : Digest}
    (first : issue e t x a r y) (second : issue e t x' b r y') :
    a = b ∧ x = x' ∧ y = y' := by
  obtain ⟨ha,ua⟩ := assigned_iff.mp first.2.2
  obtain ⟨hb,ub⟩ := assigned_iff.mp second.2.2
  rcases lt_trichotomy a b with lt|eq|gt
  · exact False.elim (ub _ lt ha)
  · subst b
    exact ⟨rfl,Prod.mk.inj (Option.some.inj (first.1.symm.trans second.1))⟩
  exact False.elim (ua _ gt hb)

theorem squeeze_iff {x : Bytes} {y : Digest} :
    squeeze e t x r = some y ↔ ∃ i, issue e t x i r y := by
  unfold squeeze
  split
  next h =>
    constructor
    · intro eq
      rw [← Option.some.inj eq]
      exact h.choose_spec
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := h.choose_spec
      exact congrArg some (unique_issue hj hi).2.2
  next h => exact iff_of_false (by simp) (fun hit => h ⟨y,hit⟩)

theorem probe_iff {pos : Fin Q} {i : Test} {k : Fin (v2 e i).count} {j : Fin (width i)}
    {y : Digest} :
    probe e t pos i k j = some y ↔ ∃ x a, issue e t x a (pos,⟨i,k,j⟩) y := by
  unfold probe
  split
  next h =>
    constructor
    · intro ok
      exact ⟨_,squeeze_iff.mp ok⟩
    · rintro ⟨x,a,ha⟩
      obtain ⟨z,hz⟩ := h.choose_spec
      obtain ⟨b,hb⟩ := squeeze_iff.mp hz
      exact hz.trans (congrArg some (unique_issue hb ha).2.2)
  next h =>
    exact iff_of_false (by simp) (fun ⟨x,hit⟩ => h ⟨x,y,squeeze_iff.mpr hit⟩)

#print axioms assigned_iff
#print axioms unique_issue
#print axioms squeeze_iff
#print axioms probe_iff
end
end V2.Refine
