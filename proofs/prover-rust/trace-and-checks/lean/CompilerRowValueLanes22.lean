import CompilerRowValueAuxRange22
noncomputable section
open scoped BigOperators
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem sum_bits22 (x n : Nat) : ∑ k ∈ Finset.range n, ((x >>> k) &&& 1)*2^k=x % 2^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.mod_pow_succ]
    have : (x >>> n) &&& 1=x/2^n%2 := by
      rw [Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]
    rw [this]
    ring

theorem value_recompose22 (x : Nat) (hx : x<2^30) :
    x=(∑ i ∈ Finset.range 10, ((x >>> i) &&& 1)*2^i)+
      2^10*(∑ i ∈ Finset.range 10, ((x >>> (10+i)) &&& 1)*2^i)+
      2^20*(∑ i ∈ Finset.range 10, ((x >>> (20+i)) &&& 1)*2^i) := by
  have h := sum_bits22 x 30
  rw [Nat.mod_eq_of_lt hx] at h
  have e : (30:Nat)=10+(10+10) := by norm_num
  rw [e,Finset.sum_range_add,Finset.sum_range_add] at h
  conv_lhs => rw [← h]
  simp only [Finset.mul_sum]
  have e1 : ∀ i, ((x >>> (10+i)) &&& 1)*2^(10+i)=2^10*(((x >>> (10+i)) &&& 1)*2^i) := by
    intro i; rw [pow_add]; ring
  have e2 : ∀ i, ((x >>> (10+(10+i))) &&& 1)*2^(10+(10+i))=2^20*(((x >>> (20+i)) &&& 1)*2^i) := by
    intro i
    have : 10+(10+i)=20+i := by omega
    rw [this,pow_add]; ring
  simp only [e1,e2]
  ring

/-- Lane arithmetic of the value range rows over the base field. -/
theorem value_lanes22 (x : Nat) (hx : x<2^30) (zr : aspis_core.field.M31) (z s xr : Nat → aspis_core.field.M31)
    (hzr : zr.val=x)
    (hz : ∀ i, i<10 → (z i).val=(x >>> i) &&& 1) (hs : ∀ i, i<10 → (s i).val=(x >>> (10+i)) &&& 1)
    (hxr : ∀ i, i<10 → (xr i).val=(x >>> (20+i)) &&& 1) :
    (∀ i, i<10 → absM31 (z i)*absM31 (z i)-absM31 (z i)=0) ∧
    (∀ i, i<10 → absM31 (s i)*absM31 (s i)-absM31 (s i)=0) ∧
    (∀ i, i<10 → absM31 (xr i)*absM31 (xr i)-absM31 (xr i)=0) ∧
    absM31 zr-((∑ i ∈ Finset.range 10, absM31 (z i)*2^i)+
      (∑ i ∈ Finset.range 10, absM31 (s i)*2^i)*2^10+
      (∑ i ∈ Finset.range 10, absM31 (xr i)*2^i)*2^20)=0 := by
  have bit : ∀ (c : aspis_core.field.M31) (n : Nat), c.val=(x >>> n) &&& 1 → absM31 c*absM31 c-absM31 c=0 := by
    intro c n h
    have hm : (x >>> n) &&& 1=(x >>> n)%2 := Nat.and_one_is_mod _
    have h01 : c.val=0 ∨ c.val=1 := by rw [h,hm]; omega
    rcases h01 with h0 | h1
    · simp [absM31,h0]
    · simp [absM31,h1]
  refine ⟨fun i hi => bit _ i (hz i hi),fun i hi => bit _ (10+i) (hs i hi),fun i hi => bit _ (20+i) (hxr i hi),?_⟩
  have key := value_recompose22 x hx
  have hc := congrArg (fun n : Nat => (n : M31Exact)) key
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] at hc
  have e1 : ∀ i ∈ Finset.range 10, (((x >>> i) &&& 1 : Nat) : M31Exact)=absM31 (z i) := by
    intro i hi; rw [absM31,hz i (Finset.mem_range.mp hi)]
  have e2 : ∀ i ∈ Finset.range 10, (((x >>> (10+i)) &&& 1 : Nat) : M31Exact)=absM31 (s i) := by
    intro i hi; rw [absM31,hs i (Finset.mem_range.mp hi)]
  have e3 : ∀ i ∈ Finset.range 10, (((x >>> (20+i)) &&& 1 : Nat) : M31Exact)=absM31 (xr i) := by
    intro i hi; rw [absM31,hxr i (Finset.mem_range.mp hi)]
  have S1 : ∑ i ∈ Finset.range 10, (((x >>> i) &&& 1 : Nat) : M31Exact)*2^i=∑ i ∈ Finset.range 10, absM31 (z i)*2^i :=
    Finset.sum_congr rfl (fun i hi => by rw [e1 i hi])
  have S2 : ∑ i ∈ Finset.range 10, (((x >>> (10+i)) &&& 1 : Nat) : M31Exact)*2^i=∑ i ∈ Finset.range 10, absM31 (s i)*2^i :=
    Finset.sum_congr rfl (fun i hi => by rw [e2 i hi])
  have S3 : ∑ i ∈ Finset.range 10, (((x >>> (20+i)) &&& 1 : Nat) : M31Exact)*2^i=∑ i ∈ Finset.range 10, absM31 (xr i)*2^i :=
    Finset.sum_congr rfl (fun i hi => by rw [e3 i hi])
  rw [S1,S2,S3] at hc
  rw [absM31,hzr]
  rw [hc]
  ring

#print axioms sum_bits22
#print axioms value_recompose22
#print axioms value_lanes22
end I2
