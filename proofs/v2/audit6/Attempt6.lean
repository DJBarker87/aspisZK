import Driver

namespace V2.Audit6
open Aeneas Aeneas.Std V2.Retry5
set_option autoImplicit false

-- Exact predicate from retry5/Bounds.lean. The audit checks the source text.
def RefinesAttemptAt {A R T : Type} (g : A → R ⊕ Option T) (u : U8 × Trial) (a : A) : Prop :=
  (∀ t, g a = .inr (some t) → ∃ proof ranks, u.2 = .ok (.Ok (proof, ranks))) ∧
  (∀ r, g a = .inl r →
    u.2 = .ok (.Err .Rejected) ∨ ∃ proof ranks, u.2 = .ok (.Ok (proof, ranks)))

/-- Even divergence satisfies the row predicate on a scan abort. -/
theorem scan_unconstrained (u : U8 × Trial) :
    RefinesAttemptAt (R := Unit) (T := Unit) (fun _ => .inr none) u () := by
  constructor
  · intro t h
    cases h
  · intro r h
    cases h

/-- A publishing result satisfies the predicate even when the guard rejects. -/
theorem publish_on_reject (i : U8) (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize) :
    RefinesAttemptAt (T := Unit) (fun _ => .inl ()) (i, .ok (.Ok (proof, ranks))) () := by
  constructor
  · intro t h
    cases h
  · exact fun _ _ => .inr ⟨proof, ranks, rfl⟩

#print axioms scan_unconstrained
#print axioms publish_on_reject
end V2.Audit6
