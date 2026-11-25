import I3PackedU64Small
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def packedRawWord2 (t : Nat → Nat → U64) (B : U64) : U64 :=
  let w0 := U64.wrapping_mul 2#u64 B
  let w1 := U64.wrapping_add (t 0 2) w0
  let w2 := U64.wrapping_sub w1 (t 1 3)
  let w3 := U64.wrapping_add w2 (t 2 0)
  let w4 := U64.wrapping_sub w3 (t 3 1)
  w4

theorem packedRawWord2_value (t : Nat → Nat → U64) (B : U64)
    (hB : B.val<2^60) (hb : ∀ r l : Fin 4, (t r.val l.val).val<B.val) :
    (packedRawWord2 t B).val=packedRawNat (fun r l => (t r l).val) B.val 2 := by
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
  let w0 := U64.wrapping_mul 2#u64 B
  let w1 := U64.wrapping_add (t 0 2) w0
  let w2 := U64.wrapping_sub w1 (t 1 3)
  let w3 := U64.wrapping_add w2 (t 2 0)
  let w4 := U64.wrapping_sub w3 (t 3 1)
  have e0 : w0.val=(2*B.val) := calc
    w0.val = 2#u64.val*B.val := u64_wrap_mul_small 2#u64 B (by (try simp only [show (2#u64).val=2 from rfl]) <;> omega)
    _ = (2*B.val) := by simp only [show (2#u64).val=2 from rfl]
  have e1 : w1.val=((t 0 2).val+(2*B.val)) := calc
    w1.val = (t 0 2).val+w0.val := u64_wrap_add_small (t 0 2) w0 (by (try simp only [e0]) <;> omega)
    _ = ((t 0 2).val+(2*B.val)) := by simp only [e0]
  have e2 : w2.val=(((t 0 2).val+(2*B.val))-(t 1 3).val) := calc
    w2.val = w1.val-(t 1 3).val := u64_wrap_sub_small w1 (t 1 3) (by (try simp only [e1]) <;> omega)
    _ = (((t 0 2).val+(2*B.val))-(t 1 3).val) := by simp only [e1]
  have e3 : w3.val=((((t 0 2).val+(2*B.val))-(t 1 3).val)+(t 2 0).val) := calc
    w3.val = w2.val+(t 2 0).val := u64_wrap_add_small w2 (t 2 0) (by (try simp only [e2]) <;> omega)
    _ = ((((t 0 2).val+(2*B.val))-(t 1 3).val)+(t 2 0).val) := by simp only [e2]
  have e4 : w4.val=(((((t 0 2).val+(2*B.val))-(t 1 3).val)+(t 2 0).val)-(t 3 1).val) := calc
    w4.val = w3.val-(t 3 1).val := u64_wrap_sub_small w3 (t 3 1) (by (try simp only [e3]) <;> omega)
    _ = (((((t 0 2).val+(2*B.val))-(t 1 3).val)+(t 2 0).val)-(t 3 1).val) := by simp only [e3]
  change w4.val=_
  rw [e4]
  rfl

#print axioms packedRawWord2_value
end I3
