import DecicProduct
import Fold
import Reduction
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

theorem addend {x : U32} (h : CanonM31 x) :
    Fits (UScalar.cast .U64 x) 2147483647 (absM31 x) := by
  have e : (UScalar.cast .U64 x).val = x.val := core.convert.num.FromU64U32.from_val_eq x
  rw [Fits,e]
  exact ⟨Nat.le_of_lt h,rfl⟩

theorem f_mul_add (x y w : Quintic) (hx : CanonF x) (hy : CanonF y) (hw : CanonF w) :
    ∃ z, Quintic.mul_add x y w = Result.ok z ∧ CanonF z ∧ absF z = absF x * absF y + absF w := by
  obtain ⟨r,er,a,b,c,d,e,h0,h1,h2,h3,h4,eq⟩ := raw_product x y hx hy
  obtain ⟨a0,a1,a2,a3,a4⟩ := hw
  obtain ⟨z0,e0,c0,r0⟩ := reduce_fit (sum_fit h0 (addend a0) (by decide)) (by decide)
  obtain ⟨z1,e1,c1,r1⟩ := reduce_fit (sum_fit h1 (addend a1) (by decide)) (by decide)
  obtain ⟨z2,e2,c2,r2⟩ := reduce_fit (sum_fit h2 (addend a2) (by decide)) (by decide)
  obtain ⟨z3,e3,c3,r3⟩ := reduce_fit (sum_fit h3 (addend a3) (by decide)) (by decide)
  obtain ⟨z4,e4,c4,r4⟩ := reduce_fit (sum_fit h4 (addend a4) (by decide)) (by decide)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0,c1,c2,c3,c4⟩, ?_⟩
  · simp only [Quintic.mul_add,er,idx0,idx1,idx2,idx3,idx4,e0,e1,e2,e3,e4,bind_ok,bind_lift,five]
  · rw [abs_five,r0,r1,r2,r3,r4,eval5_add,eq]
    rfl

theorem g_scale_add (x w : Decic) (y : Quintic) (hx : CanonG x) (hw : CanonG w) (hy : CanonF y) :
    ∃ z, Decic.mul_f_add x y w = Result.ok z ∧ CanonG z ∧
      absG z = absG x * algebraMap F G (absF y) + absG w := by
  obtain ⟨a,ea,ca,ra⟩ := f_mul_add _ _ _ hx.1 hy hw.1
  obtain ⟨b,eb,cb,rb⟩ := f_mul_add _ _ _ hx.2 hy hw.2
  refine ⟨⟨a,b⟩, by simp only [Decic.mul_f_add,ea,eb,bind_ok], ⟨ca,cb⟩, ?_⟩
  simp only [absG,ra,rb,map_add,map_mul]
  ring

#print axioms addend
#print axioms f_mul_add
#print axioms g_scale_add
end
end V2.Refine
