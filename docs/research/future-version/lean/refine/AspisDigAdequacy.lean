import AspisDigBridge

/-! Universal stateless value equality determines query membership on successful
ideal runs. It does NOT determine the ordered trace or its multiplicities.
The explicit counterexample below succeeds under every ideal oracle. -/
set_option autoImplicit false
namespace AspisRefine.DigCode
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {α : Type}

def once (ps : Parts) : DigCode Unit := .call ps (fun _ => .done ())
def twice (ps : Parts) : DigCode Unit := .call ps (fun _ => once ps)

theorem once_twice_run (ps : Parts) (D : aspis_core.digest.Digest32 Unit) :
    run D (once ps) = run D (twice ps) := by
  unfold once twice run
  cases h : D.digest () ps with
  | ret x => simp [h, once, run]
  | div => simp [h, once, run]
  | vis i k =>
      cases i with
      | fail e =>
          have hk : k = PEmpty.elim := by funext x; exact PEmpty.elim x
          subst k
          simp [h, once, run, ← Result.fail_eq_vis]

theorem once_twice_success (ps : Parts) (H : Oracle) :
    run (dig H) (once ps) = .ok () ∧ run (dig H) (twice ps) = .ok () := by
  constructor <;> simp [once, twice, run, dig]

theorem once_twice_trace_ne (ps : Parts) (H : Oracle) :
    trace H (once ps) ≠ trace H (twice ps) := by
  intro h
  have := congrArg List.length h
  change 1 = 2 at this
  omega

/-- Fails on exactly one flattened request. This is an ordinary instance of
the emitted trait; no effectful or stateful oracle is assumed. -/
noncomputable def probe (H : Oracle) (q : Bytes) : aspis_core.digest.Digest32 Unit :=
  { dig H with digest := fun _ ps =>
      if flatten ps = q then .fail .panic else (dig H).digest () ps }

theorem probe_run (H : Oracle) (q : Bytes) (p : DigCode α) (a : α)
    (success : run (dig H) p = .ok a) :
    run (probe H q) p = if q ∈ trace H p then .fail .panic else .ok a := by
  classical
  induction p with
  | done x =>
      have hx : x = a := by simpa [run] using success
      subst x
      rfl
  | fail e => simp [run] at success
  | div => simp [run] at success
  | call ps next ih =>
      have hs : run (dig H) (next (bytesOf (H (flatten ps)))) = .ok a := by
        simpa [run, dig] using success
      by_cases hq : flatten ps = q
      · simp [run, probe, hq, trace_call]
      · simpa [run, probe, hq, dig, trace_call, Ne.symm hq] using
          ih (bytesOf (H (flatten ps))) hs

/-- The success of either run suffices: universal value equality gives success
of the other. The conclusion preserves membership, not order or duplicates. -/
theorem trace_membership_adequacy (p₁ p₂ : DigCode α)
    (equivalent : ∀ D : aspis_core.digest.Digest32 Unit, run D p₁ = run D p₂)
    (H : Oracle) (a : α) (success : run (dig H) p₁ = .ok a) (q : Bytes) :
    q ∈ trace H p₁ ↔ q ∈ trace H p₂ := by
  classical
  have hs₂ : run (dig H) p₂ = .ok a := (equivalent (dig H)).symm.trans success
  have hm := equivalent (probe H q)
  rw [probe_run H q p₁ a success, probe_run H q p₂ a hs₂] at hm
  by_cases h₁ : q ∈ trace H p₁ <;> by_cases h₂ : q ∈ trace H p₂ <;>
    simp_all

/-- Any two universally correct reifications give the same queried-input set
on a successful ideal run of the emitted function. This does not define an
ordered emittedTrace, which the counterexample proves is impossible here. -/
theorem source_query_membership (f : aspis_core.digest.Digest32 Unit → Result α)
    (p₁ p₂ : DigCode α)
    (source₁ : ∀ D, run D p₁ = f D) (source₂ : ∀ D, run D p₂ = f D)
    (H : Oracle) (a : α) (success : f (dig H) = .ok a) (q : Bytes) :
    q ∈ trace H p₁ ↔ q ∈ trace H p₂ :=
  trace_membership_adequacy p₁ p₂ (fun D => (source₁ D).trans (source₂ D).symm)
    H a ((source₁ (dig H)).trans success) q

#print axioms once_twice_run
#print axioms once_twice_success
#print axioms once_twice_trace_ne
#print axioms probe_run
#print axioms trace_membership_adequacy
#print axioms source_query_membership
end AspisRefine.DigCode
