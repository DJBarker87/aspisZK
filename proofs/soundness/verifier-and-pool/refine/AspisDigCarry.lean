import AspisDigSamplerValues
import AspisDigGammaArithmetic

set_option autoImplicit false
namespace AspisRefine.SamplerCarry
open Aeneas Aeneas.Std AspisX1
open SamplerDivision

def sum (d c : U32) : U64 := U64.wrapping_add
  (core.convert.num.FromU64U32.from d) (core.convert.num.FromU64U32.from c)
def digit (d c : U32) : U32 := UScalar.cast .U32
  (⟨BitVec.umod (sum d c).bv (2147483647#u64).bv⟩ : U64)
def next (d c : U32) : U32 := UScalar.cast .U32
  (⟨BitVec.udiv (sum d c).bv (2147483647#u64).bv⟩ : U64)

theorem digit_value (d c : U32) : (digit d c).val = (d.val+c.val)%P := by
  rw [digit, UScalar.cast_val_eq]
  change ((sum d c).val % P) % B = _
  rw [show (sum d c).val = d.val+c.val from carry_add_exact d c]
  apply Nat.mod_eq_of_lt
  have h := Nat.mod_lt (d.val+c.val) (by decide : 0<P)
  dsimp only [P,B] at *
  omega

theorem next_value (d c : U32) : (next d c).val = (d.val+c.val)/P := by
  rw [next, UScalar.cast_val_eq]
  change ((sum d c).val / P) % B = _
  rw [show (sum d c).val = d.val+c.val from carry_add_exact d c]
  apply Nat.mod_eq_of_lt
  have hd : d.val < B := d.bv.isLt
  have hc : c.val < B := c.bv.isLt
  have h : (d.val+c.val)/P < 5 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<P)).2
    dsimp only [P,B] at *
    omega
  dsimp only [B] at *
  omega

theorem digit_bound (d c : U32) : (digit d c).val < P := by
  rw [digit_value]; exact Nat.mod_lt _ (by decide)

theorem step_equation (d c : U32) : d.val+c.val = (digit d c).val+P*(next d c).val := by
  rw [digit_value, next_value]; exact (Nat.mod_add_div _ _).symm

def carry : Nat → Nat → Words → U32 → Words × U32
  | 0, _, a, c => (a,c)
  | n+1, i, a, c =>
    let d := a.val[i]?.getD 0#u32
    carry n (i+1) (Array.from (a.val.set i (digit d c)) (by simp)) (next d c)

theorem body (a : Words) (c : U32) (i : Usize) (hi : i.val < 8) :
    aspis_r1_cost_probe.sampler.add_small_base_p_loop.body a c i =
      .ok (.cont (Array.from (a.val.set i.val (digit (SamplerDecode.limb a ⟨i.val,hi⟩) c)) (by simp),
        next (SamplerDecode.limb a ⟨i.val,hi⟩) c, Usize.wrapping_add i 1#usize)) := by
  have hg : i < 8#usize := hi
  have hl : i.val < a.val.length := by simpa using hi
  simp only [aspis_r1_cost_probe.sampler.add_small_base_p_loop.body, if_pos hg,
    SamplerDecode.index8 a i hi, bind_ok, lift]
  rw [show core.convert.num.FromU64U32.from aspis_core.field.P = 2147483647#u64 from by
    unfold core.convert.num.FromU64U32.from aspis_core.field.P
    rfl]
  simp only [remP_eq, divP_eq, bind_ok, Array.update, Array.getElem?_Usize_eq,
    List.getElem?_eq_getElem hl]
  rfl

theorem loop_carry (n : Nat) (i : Usize) (h : i.val+n=8) (a : Words) (c : U32) :
    aspis_r1_cost_probe.sampler.add_small_base_p_loop a c i =
      .ok (carry n i.val a c) := by
  induction n generalizing i a c with
  | zero =>
    have hn : ¬i < 8#usize := by change ¬i.val < 8; omega
    rw [aspis_r1_cost_probe.sampler.add_small_base_p_loop, loop]
    simp only [aspis_r1_cost_probe.sampler.add_small_base_p_loop.body, if_neg hn,
      bind_ok, carry]
  | succ n ih =>
    have hi : i.val < 8 := by omega
    have hl : i.val < a.val.length := by simpa using hi
    have hs := SamplerBounds.small_increment i (by omega)
    rw [aspis_r1_cost_probe.sampler.add_small_base_p_loop, loop]
    dsimp only
    rw [body a c i hi]
    simp only [bind_ok]
    have hh := ih (Usize.wrapping_add i 1#usize) (by rw [hs]; omega)
      (Array.from (a.val.set i.val (digit (SamplerDecode.limb a ⟨i.val,hi⟩) c)) (by simp))
      (next (SamplerDecode.limb a ⟨i.val,hi⟩) c)
    simpa only [aspis_r1_cost_probe.sampler.add_small_base_p_loop, carry, hs,
      List.getElem?_eq_getElem hl, Option.getD_some, SamplerDecode.limb] using hh

def value : List U32 → Nat
  | [] => 0
  | w::ws => w.val+P*value ws

def rank (a : Words) : Nat := value a.val

theorem value_set (xs : List U32) (i : Nat) (hi : i < xs.length) (w : U32) :
    value (xs.set i w) + xs[i].val * P^i = value xs + w.val*P^i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, List.getElem_cons_zero, value, pow_zero, Nat.mul_one]; ring
    | succ i =>
      have hh := ih i (by simpa using hi)
      simp only [List.set_cons_succ, List.getElem_cons_succ, value, pow_succ]
      nlinarith [congrArg (fun x => P*x) hh]

theorem carry_equation (n i : Nat) (h : i+n=8) (a : Words) (c : U32) :
    rank (carry n i a c).1 + (carry n i a c).2.val*P^8 = rank a+c.val*P^i := by
  induction n generalizing i a c with
  | zero => simpa only [carry, Nat.add_zero] using congrArg (fun k => rank a+c.val*P^k) h.symm
  | succ n ih =>
    have hi : i < a.val.length := by have := a.property; change a.val.length=8 at this; omega
    let d := SamplerDecode.limb a ⟨i,by omega⟩
    let a' : Words := Array.from (a.val.set i (digit d c)) (by simp)
    have he := ih (i+1) (by omega) a' (next d c)
    have hs := value_set a.val i hi (digit d c)
    have hw := step_equation d c
    simp only [carry, List.getElem?_eq_getElem hi, Option.getD_some]
    change rank (carry n (i+1) a' (next d c)).1 +
      (carry n (i+1) a' (next d c)).2.val*P^8 = _
    rw [he, pow_succ]
    simp only [rank, a', Array.from_val]
    have hs' : value (a.val.set i (digit d c)) + d.val*P^i =
      rank a+(digit d c).val*P^i := hs
    unfold rank at hs'
    nlinarith [congrArg (fun x => x*P^i) hw]

#print axioms digit_value
#print axioms next_value
#print axioms digit_bound
#print axioms step_equation
#print axioms body
#print axioms loop_carry
#print axioms value_set
#print axioms carry_equation
end AspisRefine.SamplerCarry
