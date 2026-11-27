import I3PackedU64Small
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def packBaseRawWord0 (t : Nat → Nat → U64) (B : U64) : U64 :=
  let w0 := U64.wrapping_sub B (t 1 1)
  let w1 := U64.wrapping_add (t 0 0) w0
  let w2 := U64.wrapping_mul 2#u64 (t 2 2)
  let w3 := U64.wrapping_add w1 w2
  let w4 := U64.wrapping_sub B (t 2 3)
  let w5 := U64.wrapping_add w3 w4
  let w6 := U64.wrapping_sub B (t 3 2)
  let w7 := U64.wrapping_add w5 w6
  let w8 := U64.wrapping_mul 2#u64 B
  let w9 := U64.wrapping_mul 2#u64 (t 3 3)
  let w10 := U64.wrapping_sub w8 w9
  let w11 := U64.wrapping_add w7 w10
  w11

theorem packBaseRawWord0_value (t : Nat → Nat → U64) (B : U64)
    (hB : B.val<2^60) (hb : ∀ r l : Fin 4, (t r.val l.val).val<B.val) :
    (packBaseRawWord0 t B).val=packedRawNat (fun r l => (t r l).val) B.val 0 := by
  have h00 : (t 0 0).val<B.val := hb 0 0
  have h01 : (t 0 1).val<B.val := hb 0 1
  have h02 : (t 0 2).val<B.val := hb 0 2
  have h03 : (t 0 3).val<B.val := hb 0 3
  have h10 : (t 1 0).val<B.val := hb 1 0
  have h11 : (t 1 1).val<B.val := hb 1 1
  have h12 : (t 1 2).val<B.val := hb 1 2
  have h13 : (t 1 3).val<B.val := hb 1 3
  have h20 : (t 2 0).val<B.val := hb 2 0
  have h21 : (t 2 1).val<B.val := hb 2 1
  have h22 : (t 2 2).val<B.val := hb 2 2
  have h23 : (t 2 3).val<B.val := hb 2 3
  have h30 : (t 3 0).val<B.val := hb 3 0
  have h31 : (t 3 1).val<B.val := hb 3 1
  have h32 : (t 3 2).val<B.val := hb 3 2
  have h33 : (t 3 3).val<B.val := hb 3 3
  let w0 := U64.wrapping_sub B (t 1 1)
  let w1 := U64.wrapping_add (t 0 0) w0
  let w2 := U64.wrapping_mul 2#u64 (t 2 2)
  let w3 := U64.wrapping_add w1 w2
  let w4 := U64.wrapping_sub B (t 2 3)
  let w5 := U64.wrapping_add w3 w4
  let w6 := U64.wrapping_sub B (t 3 2)
  let w7 := U64.wrapping_add w5 w6
  let w8 := U64.wrapping_mul 2#u64 B
  let w9 := U64.wrapping_mul 2#u64 (t 3 3)
  let w10 := U64.wrapping_sub w8 w9
  let w11 := U64.wrapping_add w7 w10
  have e0 : w0.val=(B.val-(t 1 1).val) := calc
    w0.val = B.val-(t 1 1).val := u64_wrap_sub_small B (t 1 1) (by (try simp only []) <;> omega)
    _ = (B.val-(t 1 1).val) := rfl
  have e1 : w1.val=((t 0 0).val+(B.val-(t 1 1).val)) := calc
    w1.val = (t 0 0).val+w0.val := u64_wrap_add_small (t 0 0) w0 (by (try simp only [e0]) <;> omega)
    _ = ((t 0 0).val+(B.val-(t 1 1).val)) := by simp only [e0]
  have e2 : w2.val=(2*(t 2 2).val) := calc
    w2.val = 2#u64.val*(t 2 2).val := u64_wrap_mul_small 2#u64 (t 2 2) (by (try simp only [show (2#u64).val=2 from rfl]) <;> omega)
    _ = (2*(t 2 2).val) := by simp only [show (2#u64).val=2 from rfl]
  have e3 : w3.val=(((t 0 0).val+(B.val-(t 1 1).val))+(2*(t 2 2).val)) := calc
    w3.val = w1.val+w2.val := u64_wrap_add_small w1 w2 (by (try simp only [e1,e2]) <;> omega)
    _ = (((t 0 0).val+(B.val-(t 1 1).val))+(2*(t 2 2).val)) := by simp only [e1,e2]
  have e4 : w4.val=(B.val-(t 2 3).val) := calc
    w4.val = B.val-(t 2 3).val := u64_wrap_sub_small B (t 2 3) (by (try simp only []) <;> omega)
    _ = (B.val-(t 2 3).val) := rfl
  have e5 : w5.val=((((t 0 0).val+(B.val-(t 1 1).val))+(2*(t 2 2).val))+(B.val-(t 2 3).val)) := calc
    w5.val = w3.val+w4.val := u64_wrap_add_small w3 w4 (by (try simp only [e3,e4]) <;> omega)
    _ = ((((t 0 0).val+(B.val-(t 1 1).val))+(2*(t 2 2).val))+(B.val-(t 2 3).val)) := by simp only [e3,e4]
  have e6 : w6.val=(B.val-(t 3 2).val) := calc
    w6.val = B.val-(t 3 2).val := u64_wrap_sub_small B (t 3 2) (by (try simp only []) <;> omega)
    _ = (B.val-(t 3 2).val) := rfl
  have e7 : w7.val=(((((t 0 0).val+(B.val-(t 1 1).val))+(2*(t 2 2).val))+(B.val-(t 2 3).val))+(B.val-(t 3 2).val)) := calc
    w7.val = w5.val+w6.val := u64_wrap_add_small w5 w6 (by (try simp only [e5,e6]) <;> omega)
    _ = (((((t 0 0).val+(B.val-(t 1 1).val))+(2*(t 2 2).val))+(B.val-(t 2 3).val))+(B.val-(t 3 2).val)) := by simp only [e5,e6]
  have e8 : w8.val=(2*B.val) := calc
    w8.val = 2#u64.val*B.val := u64_wrap_mul_small 2#u64 B (by (try simp only [show (2#u64).val=2 from rfl]) <;> omega)
    _ = (2*B.val) := by simp only [show (2#u64).val=2 from rfl]
  have e9 : w9.val=(2*(t 3 3).val) := calc
    w9.val = 2#u64.val*(t 3 3).val := u64_wrap_mul_small 2#u64 (t 3 3) (by (try simp only [show (2#u64).val=2 from rfl]) <;> omega)
    _ = (2*(t 3 3).val) := by simp only [show (2#u64).val=2 from rfl]
  have e10 : w10.val=((2*B.val)-(2*(t 3 3).val)) := calc
    w10.val = w8.val-w9.val := u64_wrap_sub_small w8 w9 (by (try simp only [e8,e9]) <;> omega)
    _ = ((2*B.val)-(2*(t 3 3).val)) := by simp only [e8,e9]
  have e11 : w11.val=((((((t 0 0).val+(B.val-(t 1 1).val))+(2*(t 2 2).val))+(B.val-(t 2 3).val))+(B.val-(t 3 2).val))+((2*B.val)-(2*(t 3 3).val))) := calc
    w11.val = w7.val+w10.val := u64_wrap_add_small w7 w10 (by (try simp only [e7,e10]) <;> omega)
    _ = ((((((t 0 0).val+(B.val-(t 1 1).val))+(2*(t 2 2).val))+(B.val-(t 2 3).val))+(B.val-(t 3 2).val))+((2*B.val)-(2*(t 3 3).val))) := by simp only [e7,e10]
  change w11.val=_
  rw [e11]
  simp only [packedRawNat]
  omega

#print axioms packBaseRawWord0_value
end I3
