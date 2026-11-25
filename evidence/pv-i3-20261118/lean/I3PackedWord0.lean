import I3PackedU64Small
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def packedRawWord0 (t : Nat → Nat → U64) (B : U64) : U64 :=
  let w0 := U64.wrapping_mul 5#u64 B
  let w1 := U64.wrapping_add (t 0 0) w0
  let w2 := U64.wrapping_sub w1 (t 1 1)
  let w3 := U64.wrapping_mul 2#u64 (t 2 2)
  let w4 := U64.wrapping_add w2 w3
  let w5 := U64.wrapping_sub w4 (t 2 3)
  let w6 := U64.wrapping_sub w5 (t 3 2)
  let w7 := U64.wrapping_mul 2#u64 (t 3 3)
  let w8 := U64.wrapping_sub w6 w7
  w8

theorem packedRawWord0_value (t : Nat → Nat → U64) (B : U64)
    (hB : B.val<2^60) (hb : ∀ r l : Fin 4, (t r.val l.val).val<B.val) :
    (packedRawWord0 t B).val=packedRawNat (fun r l => (t r l).val) B.val 0 := by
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
  let w0 := U64.wrapping_mul 5#u64 B
  let w1 := U64.wrapping_add (t 0 0) w0
  let w2 := U64.wrapping_sub w1 (t 1 1)
  let w3 := U64.wrapping_mul 2#u64 (t 2 2)
  let w4 := U64.wrapping_add w2 w3
  let w5 := U64.wrapping_sub w4 (t 2 3)
  let w6 := U64.wrapping_sub w5 (t 3 2)
  let w7 := U64.wrapping_mul 2#u64 (t 3 3)
  let w8 := U64.wrapping_sub w6 w7
  have e0 : w0.val=(5*B.val) := calc
    w0.val = 5#u64.val*B.val := u64_wrap_mul_small 5#u64 B (by (try simp only [show (5#u64).val=5 from rfl]) <;> omega)
    _ = (5*B.val) := by simp only [show (5#u64).val=5 from rfl]
  have e1 : w1.val=((t 0 0).val+(5*B.val)) := calc
    w1.val = (t 0 0).val+w0.val := u64_wrap_add_small (t 0 0) w0 (by (try simp only [e0]) <;> omega)
    _ = ((t 0 0).val+(5*B.val)) := by simp only [e0]
  have e2 : w2.val=(((t 0 0).val+(5*B.val))-(t 1 1).val) := calc
    w2.val = w1.val-(t 1 1).val := u64_wrap_sub_small w1 (t 1 1) (by (try simp only [e1]) <;> omega)
    _ = (((t 0 0).val+(5*B.val))-(t 1 1).val) := by simp only [e1]
  have e3 : w3.val=(2*(t 2 2).val) := calc
    w3.val = 2#u64.val*(t 2 2).val := u64_wrap_mul_small 2#u64 (t 2 2) (by (try simp only [show (2#u64).val=2 from rfl]) <;> omega)
    _ = (2*(t 2 2).val) := by simp only [show (2#u64).val=2 from rfl]
  have e4 : w4.val=((((t 0 0).val+(5*B.val))-(t 1 1).val)+(2*(t 2 2).val)) := calc
    w4.val = w2.val+w3.val := u64_wrap_add_small w2 w3 (by (try simp only [e2,e3]) <;> omega)
    _ = ((((t 0 0).val+(5*B.val))-(t 1 1).val)+(2*(t 2 2).val)) := by simp only [e2,e3]
  have e5 : w5.val=(((((t 0 0).val+(5*B.val))-(t 1 1).val)+(2*(t 2 2).val))-(t 2 3).val) := calc
    w5.val = w4.val-(t 2 3).val := u64_wrap_sub_small w4 (t 2 3) (by (try simp only [e4]) <;> omega)
    _ = (((((t 0 0).val+(5*B.val))-(t 1 1).val)+(2*(t 2 2).val))-(t 2 3).val) := by simp only [e4]
  have e6 : w6.val=((((((t 0 0).val+(5*B.val))-(t 1 1).val)+(2*(t 2 2).val))-(t 2 3).val)-(t 3 2).val) := calc
    w6.val = w5.val-(t 3 2).val := u64_wrap_sub_small w5 (t 3 2) (by (try simp only [e5]) <;> omega)
    _ = ((((((t 0 0).val+(5*B.val))-(t 1 1).val)+(2*(t 2 2).val))-(t 2 3).val)-(t 3 2).val) := by simp only [e5]
  have e7 : w7.val=(2*(t 3 3).val) := calc
    w7.val = 2#u64.val*(t 3 3).val := u64_wrap_mul_small 2#u64 (t 3 3) (by (try simp only [show (2#u64).val=2 from rfl]) <;> omega)
    _ = (2*(t 3 3).val) := by simp only [show (2#u64).val=2 from rfl]
  have e8 : w8.val=(((((((t 0 0).val+(5*B.val))-(t 1 1).val)+(2*(t 2 2).val))-(t 2 3).val)-(t 3 2).val)-(2*(t 3 3).val)) := calc
    w8.val = w6.val-w7.val := u64_wrap_sub_small w6 w7 (by (try simp only [e6,e7]) <;> omega)
    _ = (((((((t 0 0).val+(5*B.val))-(t 1 1).val)+(2*(t 2 2).val))-(t 2 3).val)-(t 3 2).val)-(2*(t 3 3).val)) := by simp only [e6,e7]
  change w8.val=_
  rw [e8]
  rfl

#print axioms packedRawWord0_value
end I3
