import AspisPrivacyCertificate62m1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeReplayX
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Attach an output field using the successful attempt's own index and tape. -/
def mapCallAt62 {X A B : Type} (attach : Nat → X → A → B) (k : Nat) {n : Nat}
    (t : Fin n → X) : CallLawPivot.Publication (Outcome31 A) n → CallLawPivot.Publication (Outcome31 B) n :=
  Option.map (fun z => (z.1,mapOutcomeX (attach (k+z.1.val) (t z.1)) z.2))

/-- Index-dependent attachment changes neither retry nor the selected attempt.
No added premise. -/
theorem call_map_at62 {X A B : Type} (attach : Nat → X → A → B) (f : Nat → X → Outcome31 A) :
    ∀ n k (t : Fin n → X),
    call31 (fun i x => mapOutcomeX (attach i x) (f i x)) retry31 n k t =
      mapCallAt62 attach k t (call31 f retry31 n k t) := by
  intro n
  induction n with
  | zero => intro k t; rfl
  | succ n ih =>
    intro k t
    simp only [call31,retry_mapX]
    split
    · rw [ih]
      unfold mapCallAt62
      cases he : call31 f retry31 n (k+1) (Fin.tail t) with
      | none => rfl
      | some z =>
        rcases z with ⟨i,o⟩
        simp only [Option.map_some,Fin.val_succ,Fin.tail]
        rw [show (k+1)+i.val = k+(i.val+1) by omega]
    · simp only [mapCallAt62,Option.map_some,Fin.val_zero,Nat.add_zero]

#print axioms call_map_at62
end PTOP.AspisPrivacyCertificate62
