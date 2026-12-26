import LoopLog
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
noncomputable section

variable {α β : Type} {H : Bytes → Block}

theorem returns_unroll (h : SHA H) (f : α → Plan (ControlFlow α β))
    (a : α) (b : β) (ks : List Bytes)
    (run : Returns H (Plan.repeatLoop f a) b ks) :
    ∃ step pre, Returns H (f a) step pre ∧
      match step with
      | .done v => v = b ∧ ks = pre
      | .cont u => ∃ post, Returns H (Plan.repeatLoop f u) b post ∧ ks = pre ++ post := by
  have eq := run.1
  rw [erase_loop,loop] at eq
  rcases outcome (f a).erase with e | ⟨err,e⟩ | ⟨step,e⟩
  · simp [e] at eq
  · simp [e] at eq
  rw [e,bind_ok] at eq
  have body : Returns H (f a) step (callsOf (f a) H) := ⟨e,rfl⟩
  refine ⟨step,_,body,?_⟩
  cases step with
  | done v =>
    have same : v = b := by simpa using eq
    exact ⟨same,run.2.symm.trans (returns_done h f a body).2⟩
  | cont u =>
    have rest : Returns H (Plan.repeatLoop f u) b (callsOf (Plan.repeatLoop f u) H) :=
      ⟨by rw [erase_loop]; exact eq,rfl⟩
    exact ⟨_,rest,run.2.symm.trans (returns_cont h f a body rest).2⟩

#print axioms returns_unroll
end
end V2.Refine
