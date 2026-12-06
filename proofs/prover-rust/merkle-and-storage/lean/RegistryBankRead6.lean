import MergeCheckRead6
import BankComplement6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def intendedLate (r : Nat) : Bool := decide (544 ≤ r ∧ r < 864)

/-- Same-execution merge validation identifies the registry bank without specifying
late_row's separate half-open-range external. -/
theorem registry_bank_read (platform : I1.PlatformWord64) pt st lt sb lb
    (c r k : Usize) b x
    (hc : c.val < 16) (hr : r.val < 1024) (hk : k.val = c.val*1024+r.val)
    (hloop : merged_banks_loop {start := 0#usize,«end» := 16384#usize} pt
      (Array.repeat 16384#usize 0#u32) (Array.repeat 16384#usize 0#u32) = ok (st,lt))
    (hcheck : aspis_r0_writer_copies.merge_check st lt = ok true)
    (hb : late_row k = ok b) (hx : physicalSource pt k b = ok x)
    (hs : columns st = ok sb) (hl : columns lt = ok lb) :
    (((if intendedLate r.val then lb else sb)[c.val]!).val[r.val]!) = x := by
  have hbound : k.val < 16384 := by omega
  have selected := merged_loop_read pt _ _ st lt k b x hbound hb hx hloop
  have other := merged_loop_complement pt _ _ st lt k b x hbound hb hx hloop
  have forbidden := merge_check_read platform st lt hcheck k hbound
  have rem : k.val % 1024 = r.val := by rw [hk]; omega
  unfold forbiddenBank at forbidden
  rw [rem] at forbidden
  have stcol := columns_read st sb hs c.val hc r.val hr
  have ltcol := columns_read lt lb hl c.val hc r.val hr
  rw [←hk] at stcol ltcol
  unfold intendedLate
  by_cases expected : 544 ≤ r.val ∧ r.val < 864
  · rw [if_pos expected] at forbidden
    rw [show decide (544 ≤ r.val ∧ r.val < 864) = true from decide_eq_true expected]
    simp only [↓reduceIte]
    rw [ltcol]
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte] at selected other
      exact other.trans (forbidden.symm.trans selected)
    · exact selected
  · rw [if_neg expected] at forbidden
    rw [show decide (544 ≤ r.val ∧ r.val < 864) = false from decide_eq_false expected]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [stcol]
    cases b
    · exact selected
    · simp only [↓reduceIte] at selected other
      exact other.trans (forbidden.symm.trans selected)

#print axioms registry_bank_read
end I2
