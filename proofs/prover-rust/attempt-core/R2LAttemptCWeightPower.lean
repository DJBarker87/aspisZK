import ClientLane1g
import SourcePortScalars

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Pure binary-power invariant; no concrete exponent is normalized. -/
theorem weight_power_halving {Q : Type} [CommMonoid Q] (a x : Q) (n : Nat) :
    a*x^n=(if n%2=1 then a*x else a)*(x*x)^(n/2) := by
  have split : x^n=x^(n%2)*(x*x)^(n/2) := by
    calc
      x^n=x^(n%2+2*(n/2)) := congrArg (fun k : Nat => x^k) (Nat.mod_add_div n 2).symm
      _=x^(n%2)*(x*x)^(n/2) := by rw [pow_add,pow_mul,pow_two]
  rw [split]
  by_cases odd : n%2=1
  · simp only [odd,ite_true,pow_one,mul_assoc]
  · have even : n%2=0 := by have := Nat.mod_lt n (by omega : 0 < 2);omega
    rw [if_neg odd]
    simp only [even,pow_zero,one_mul]

theorem weight_power_shift (exp : U64) :
    (U64.wrapping_shr exp 1#u32).val=exp.val/2 := by
  change (exp.bv.ushiftRight (1 % 64)).toNat = _
  rw [BitVec.ushiftRight_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem weight_power_low_bit (exp : U64) :
    (exp &&& 1#u64)=1#u64 ↔ exp.val%2=1 := by
  have bits : (exp &&& 1#u64).val=exp.val%2 := by
    rw [UScalar.val_and]
    change exp.val &&& (2^1-1) = exp.val % 2^1
    exact Nat.and_two_pow_sub_one_eq_mod exp.val 1
  constructor
  · intro h;rw [← bits,h];rfl
  · intro h;apply UScalar.eq_of_val_eq;rw [bits,h];rfl

/-- Actual emitted binary-power loop, with its final squaring retained even
when the next exponent is zero. Canonicality discharges each arithmetic call. -/
theorem weight_power_loop (exp : U64) (base acc : aspis_core.field.QM31)
    (cb : CanonQM31 base) (ca : CanonQM31 acc) :
    ∃ out, aspis_core.field.QM31.pow_loop exp base acc=ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 acc*absQM31 base^exp.val := by
  generalize hn : exp.val=n
  induction n using Nat.strong_induction_on generalizing exp base acc with
  | h n ih =>
    by_cases positive : 0 < exp.val
    · have hgt : exp>0#u64 := by scalar_tac
      obtain ⟨next,he,cn,decoded⟩ : ∃ next,
          (if (exp &&& 1#u64)=1#u64 then aspis_core.field.QM31.mul acc base else ok acc)=ok next ∧
          CanonQM31 next ∧ absQM31 next=(if exp.val%2=1 then absQM31 acc*absQM31 base else absQM31 acc) := by
        by_cases odd : exp.val%2=1
        · obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines acc base ca cb
          exact ⟨out,by rw [if_pos ((weight_power_low_bit exp).mpr odd),ho],co,by rw [if_pos odd];exact eo⟩
        · exact ⟨acc,by rw [if_neg (fun h => odd ((weight_power_low_bit exp).mp h))],ca,by rw [if_neg odd]⟩
      obtain ⟨square,hs,cs,ds⟩ := qm31_square_refines base cb
      let half := U64.wrapping_shr exp 1#u32
      have hv : half.val=exp.val/2 := weight_power_shift exp
      have less : half.val < n := by rw [hv];omega
      obtain ⟨out,ho,co,eo⟩ := ih half.val less half square next cs cn rfl
      refine ⟨out,?_,co,?_⟩
      · unfold aspis_core.field.QM31.pow_loop at ho ⊢
        rw [loop]
        simpa only [aspis_core.field.QM31.pow_loop.body,hgt,ite_true,lift,bind_ok,he,hs,half] using ho
      · rw [← hn,eo,decoded,ds,pow_two,hv]
        exact (weight_power_halving (absQM31 acc) (absQM31 base) exp.val).symm
    · have hnot : ¬exp>0#u64 := by scalar_tac
      refine ⟨acc,?_,ca,?_⟩
      · unfold aspis_core.field.QM31.pow_loop
        rw [loop]
        simp only [aspis_core.field.QM31.pow_loop.body,hnot,ite_false,bind_ok]
      · have zero : exp.val=0 := by omega
        rw [← hn,zero,pow_zero,mul_one]

theorem weight_power (base : aspis_core.field.QM31) (exp : U64) (cb : CanonQM31 base) :
    ∃ out, aspis_core.field.QM31.pow base exp=ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 base^exp.val := by
  obtain ⟨out,ho,co,eo⟩ := weight_power_loop exp base aspis_core.field.QM31.ONE cb PVSim.SourceGuard.value_one_canonical
  exact ⟨out,ho,co,by simpa only [absQM31_one,one_mul] using eo⟩

#print axioms weight_power_halving
#print axioms weight_power_shift
#print axioms weight_power_low_bit
#print axioms weight_power_loop
#print axioms weight_power
end PTOP.R2L.C
end
