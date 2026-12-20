import LeadingRounds
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem pack_coefficients (a b c d e f g h i j k l m n o p q r s t : M) :
    let u := j+n+r
    let v := o+s
    let x := AdjoinRoot.root V2.Sound.quintic
    eval5 (a+6*u) (b+f+u+6*v) (c+g+k+v+6*t) (d+h+l+p+t) (e+i+m+q) =
      eval5 a b c d e + x * eval5 f g h i j + x^2 * eval5 k l m n o + x^3 * eval5 p q r s t := by
  simp only [eval5,map_add,map_mul,map_ofNat]
  generalize hx : AdjoinRoot.root V2.Sound.quintic = x
  have eq := root5
  rw [hx] at eq
  let z := algebraMap M F
  linear_combination -(z j+z n+z r+(z o+z s)*x+z t*x^2) * eq

theorem pack_scale {x : U64} {a : M} {n : ℕ} (h : Fits x n a) (hn : n ≤ 10737418238) :
    Fits (U64.wrapping_mul 6#u64 x) 64424509428 (6*a) :=
  six_fit ⟨le_trans h.1 hn,h.2⟩

theorem pack_four (u : Slice Quintic) (a b c d : Quintic)
    (ea : Slice.index_usize u 0#usize = Result.ok a)
    (eb : Slice.index_usize u 1#usize = Result.ok b)
    (ec : Slice.index_usize u 2#usize = Result.ok c)
    (ed : Slice.index_usize u 3#usize = Result.ok d)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (hd : CanonF d) :
    ∃ z, pack_base4 u = Result.ok z ∧ CanonF z ∧
      let x := AdjoinRoot.root V2.Sound.quintic
      absF z = absF a + x * absF b + x^2 * absF c + x^3 * absF d := by
  obtain ⟨a0,a1,a2,a3,a4⟩ := ha
  obtain ⟨b0,b1,b2,b3,b4⟩ := hb
  obtain ⟨c0,c1,c2,c3,c4⟩ := hc
  obtain ⟨d0,d1,d2,d3,d4⟩ := hd
  have t0 := sum_fit (sum_fit (addend b4) (addend c3) (by decide)) (addend d2) (by decide)
  have t1 := sum_fit (addend c4) (addend d3) (by decide)
  have r0 := sum_fit (addend a0) (pack_scale t0 (by decide)) (by decide)
  have r1 := sum_fit (sum_fit (sum_fit (addend a1) (addend b0) (by decide)) t0 (by decide))
    (pack_scale t1 (by decide)) (by decide)
  have r2 := sum_fit (sum_fit (sum_fit (sum_fit (addend a2) (addend b1) (by decide))
    (addend c0) (by decide)) t1 (by decide)) (pack_scale (addend d4) (by decide)) (by decide)
  have r3 := sum_fit (sum_fit (sum_fit (sum_fit (addend a3) (addend b2) (by decide))
    (addend c1) (by decide)) (addend d0) (by decide)) (addend d4) (by decide)
  have r4 := sum_fit (sum_fit (sum_fit (addend a4) (addend b3) (by decide))
    (addend c2) (by decide)) (addend d1) (by decide)
  obtain ⟨z0,e0,h0,v0⟩ := reduce_fit r0 (by decide)
  obtain ⟨z1,e1,h1,v1⟩ := reduce_fit r1 (by decide)
  obtain ⟨z2,e2,h2,v2⟩ := reduce_fit r2 (by decide)
  obtain ⟨z3,e3,h3,v3⟩ := reduce_fit r3 (by decide)
  obtain ⟨z4,e4,h4,v4⟩ := reduce_fit r4 (by decide)
  refine ⟨five z0 z1 z2 z3 z4,?_,⟨h0,h1,h2,h3,h4⟩,?_⟩
  · simp only [pack_base4,ea,eb,ec,ed,idx0,idx1,idx2,idx3,idx4,e0,e1,e2,e3,e4,bind_ok,bind_lift,five]
  · rw [abs_five,v0,v1,v2,v3,v4]
    exact pack_coefficients _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms pack_coefficients
#print axioms pack_scale
#print axioms pack_four
end
end V2.Refine
