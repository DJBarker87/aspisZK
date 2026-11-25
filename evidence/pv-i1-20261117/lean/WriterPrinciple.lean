import AfterRecordsRemaining
namespace I1
open Aeneas Aeneas.Std Result ProverAspis

/-- A canonical-returning counted writer preserves its whole buffer. -/
theorem canonical_writer_loop {n : Usize}
    (body : Array U32 n × Usize → Result (ControlFlow (Array U32 n × Usize) (Array U32 n)))
    (step : ∀ a i r, CanonArray a → body (a, i) = ok r →
      match r with
      | .cont p => CanonArray p.1
      | .done b => CanonArray b)
    (a : Array U32 n) (i : Usize) (out : Array U32 n) (ha : CanonArray a)
    (h : loop body (a, i) = ok out) : CanonArray out := by
  exact loop_return_invariant body (fun p => CanonArray p.1) CanonArray
    (by
      rintro ⟨a, i⟩ ha r hr
      have hs := step a i r ha hr
      cases r <;> exact hs) (a, i) ha out h

/-- No bound on the write index is needed beyond successful return. -/
theorem canonical_writer_update {n : Usize} (a out : Array U32 n) (i : Usize) (x : U32)
    (ha : CanonArray a) (hx : CanonM x) (h : Array.update a i x = ok out) :
    CanonArray out := update_return_canonical a out ha i x hx h

#print axioms canonical_writer_loop
#print axioms canonical_writer_update
end I1
