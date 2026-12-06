import AspisPrivacyCertificate63_69jt
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
/-- Pure chronological last-row readback of the existing row-end function.
No source, success, hash or row-chain hypothesis is needed. -/
theorem row_end_last69 (initial : State) (rows : List Row4) (n : Nat) (z : Row4)
    (length_added : rows.length = n+1) (read_added : rows[n]? = some z) :
    rowEnd35 initial rows = z.advanced := by
  induction rows generalizing initial n with
  | nil => simp only [List.length_nil] at length_added; omega
  | cons a tail ih =>
    cases n with
    | zero =>
      have nil_added : tail = [] := by
        have zero_added : tail.length = 0 := by simp only [List.length_cons] at length_added; omega
        cases tail with
        | nil => rfl
        | cons b rest => simp only [List.length_cons] at zero_added; omega
      subst tail
      have same_added : a = z := Option.some.inj read_added
      subst z
      rfl
    | succ n =>
      exact ih a.advanced n (by simp only [List.length_cons] at length_added; omega)
        (by simpa only [List.getElem?_cons_succ] using read_added)
#print axioms row_end_last69
end PTOP.AspisPrivacyCertificate62
