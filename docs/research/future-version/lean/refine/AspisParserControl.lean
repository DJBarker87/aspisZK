import AspisParserRangeLoops
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- Failure effects and divergence cannot be concealed by a later bind. -/
theorem bind_eq_ok_iff {α β : Type} (m : Result α) (f : α → Result β) (y : β) :
    Aeneas.Std.bind m f = .ok y ↔ ∃ x, m = .ok x ∧ f x = .ok y := by
  cases h : m <;> simp

/-- Exact success condition for emitted Rust `?`, including failing conversions. -/
theorem try_bind_accepts {E F : Type} (convert : core.convert.From F E)
    (m : Result (core.result.Result Unit E))
    (k : Unit → Result (core.result.Result Unit F)) :
    (Aeneas.Std.bind m fun r =>
        Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf =>
        match cf with
        | core.ops.control_flow.ControlFlow.Continue u => k u
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit convert residual) = .ok (.Ok ()) ↔
      m = .ok (.Ok ()) ∧ k () = .ok (.Ok ()) := by
  cases hm : m with
  | vis e k => simp
  | div => simp
  | ret r =>
    cases r with
    | Ok u => cases u; simp [core.result.Result.Insts.CoreOpsTry.branch]
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      cases convert.from e <;> simp

theorem option_bind_accepts {α E : Type} (e : E) (m : Result (Option α))
    (k : α → Result (core.result.Result Unit E)) :
    (Aeneas.Std.bind m fun o =>
        match o with
        | none => .ok (core.result.Result.Err e)
        | some x => k x) = .ok (.Ok ()) ↔
      ∃ x, m = .ok (some x) ∧ k x = .ok (.Ok ()) := by
  cases m with
  | vis e k => simp
  | div => simp
  | ret o => cases o <;> simp

theorem bind_option_accepts {α E : Type} (m : Result (Option α))
    (f : Option α → Result (core.result.Result Unit E))
    (hnone : f none ≠ .ok (.Ok ())) :
    Aeneas.Std.bind m f = .ok (.Ok ()) ↔
      ∃ x, m = .ok (some x) ∧ f (some x) = .ok (.Ok ()) := by
  rw [bind_eq_ok_iff]
  constructor
  · rintro ⟨o,ho,hf⟩
    cases o with
    | none => exact False.elim (hnone hf)
    | some x => exact ⟨x,ho,hf⟩
  · rintro ⟨x,hx,hf⟩
    exact ⟨some x,hx,hf⟩

theorem bind_rust_accepts {E F : Type} (m : Result (core.result.Result Unit E))
    (f : core.result.Result Unit E → Result (core.result.Result Unit F))
    (herr : ∀ e, f (.Err e) ≠ .ok (.Ok ())) :
    Aeneas.Std.bind m f = .ok (.Ok ()) ↔
      m = .ok (.Ok ()) ∧ f (.Ok ()) = .ok (.Ok ()) := by
  cases m with
  | vis e k => simp
  | div => simp
  | ret r =>
    cases r with
    | Err e => simp [herr]
    | Ok u => cases u; simp

#print axioms bind_rust_accepts
#print axioms bind_option_accepts
#print axioms option_bind_accepts
#print axioms bind_eq_ok_iff
#print axioms try_bind_accepts
end AspisRefine.Parser
