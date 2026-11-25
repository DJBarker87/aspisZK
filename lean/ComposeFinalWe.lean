import ComposeFinalWd

noncomputable section
open Classical
open PTOP.EarlyRows
namespace PTOP.ComposeSupportW

/-- A formal boundary-consistent set of rounds ending at any chosen field value. -/
theorem rounds_endW {F : Type} [Field F] (n : ℕ) (alpha : Fin n → F) (target : F) :
    ∃ (running : F) (p : Rounds F n), boundaries n alpha running p = 0 ∧
      lastEval n alpha running p = target := by
  induction n with
  | zero =>
    refine ⟨target, Fin.elim0, ?_, rfl⟩
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨run, p, hb, he⟩ := ih (fun i => alpha i.succ)
    let p0 : Wire F := (run, 0, fun _ => 0)
    let all : Rounds F (n+1) := Fin.cases p0 p
    refine ⟨2 * run, all, ?_, ?_⟩
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [boundaries, all, p0, wireBoundary]
      · simpa [boundaries, all, p0, wireEval] using congrFun hb j
    · simpa [lastEval, all, p0, wireEval] using he

#print axioms rounds_endW
end PTOP.ComposeSupportW
end
