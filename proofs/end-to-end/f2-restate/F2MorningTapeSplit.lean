import F2MorningProspectiveSaltTail

/-! The independent fill law expressed as two successive segments of a
single raw tape. The boundary is deterministic here. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall ManySpend.PublicSampler ManySpend.FiniteLaw
open AspisE2E.F2Keyed
open PTOP.T1AssemblyPivot (indicator)

private theorem tape_length_transport {S : Type} (fill : Law S) (test : List S → ℚ)
    {n m : Nat} (h : n = m) :
    expectation (tapeLaw fill n) (fun raw => test (List.ofFn raw)) =
      expectation (tapeLaw fill m) (fun raw => test (List.ofFn raw)) := by
  cases h
  rfl

theorem iid_tape_split_expectation {S : Type} (fill : Law S)
    (frontLen tailLen : Nat) (test : List S → ℚ) :
    expectation (tapeLaw fill (frontLen + tailLen)) (fun raw => test (List.ofFn raw)) =
      expectation (tapeLaw fill frontLen) (fun front =>
        expectation (tapeLaw fill tailLen) (fun tail => test (List.ofFn front ++ List.ofFn tail))) := by
  induction frontLen generalizing test with
  | zero =>
    simpa only [tapeLaw, expectation_point, List.ofFn_zero, List.nil_append] using
      (tape_length_transport fill test (Nat.zero_add tailLen))
  | succ frontLen ih =>
    rw [tape_length_transport fill test (Nat.succ_add frontLen tailLen)]
    simp only [tapeLaw, expectation_bind, expectation_push, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ, List.cons_append]
    apply congrArg (expectation fill)
    funext head
    exact ih (fun raw => test (head :: raw))

theorem iid_tape_split_mass {S : Type} (fill : Law S)
    (frontLen tailLen : Nat) (event : List S → Prop) :
    (tapeLaw fill (frontLen + tailLen)).mass (fun raw => event (List.ofFn raw)) =
      (Law.sigmaD (tapeLaw fill frontLen) (fun _ => tapeLaw fill tailLen)).mass
        (fun raw => event (List.ofFn raw.1 ++ List.ofFn raw.2)) := by
  rw [sigmaD_mass (tapeLaw fill frontLen) (fun _ => tapeLaw fill tailLen)
    (fun front tail => event (List.ofFn front ++ List.ofFn tail))]
  change (tapeLaw fill (frontLen + tailLen)).mass (fun raw => event (List.ofFn raw)) =
    expectation (tapeLaw fill frontLen) (fun front =>
      (tapeLaw fill tailLen).mass (fun tail => event (List.ofFn front ++ List.ofFn tail)))
  simp only [mass_expectation]
  exact iid_tape_split_expectation fill frontLen tailLen (fun raw => indicator (event raw))

#print axioms iid_tape_split_expectation
#print axioms iid_tape_split_mass
end AspisE2E.F2Morning
