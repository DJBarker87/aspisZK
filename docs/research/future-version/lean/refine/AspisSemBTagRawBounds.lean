import AspisSemBCopyTagBase
import AspisSemBScratchAdd
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- A four-term raw dot fits U64 for arbitrary canonical M31 factors.
This is the exact chunk-size bound used by copy_tag_coordinate_dot. -/
theorem semB_tag_raw_no_wrap (raw : U64) (x tag : aspis_core.field.M31) (n : Nat)
    (hn : n<4) (hr : raw.val≤n*2147483646^2) (cx : CanonM31 x) (ct : CanonM31 tag) :
    let product := U64.wrapping_mul (core.convert.num.FromU64U32.from x) (core.convert.num.FromU64U32.from tag)
    let out := U64.wrapping_add raw product
    product.val=x.val*tag.val ∧ out.val=raw.val+x.val*tag.val ∧
      out.val≤(n+1)*2147483646^2 := by
  dsimp only
  have bx : x.val≤2147483646 := by unfold CanonM31 P at cx; omega
  have bt : tag.val≤2147483646 := by unfold CanonM31 P at ct; omega
  have bm : x.val*tag.val≤2147483646^2 := by
    simpa only [pow_two] using Nat.mul_le_mul bx bt
  have em : (U64.wrapping_mul (core.convert.num.FromU64U32.from x) (core.convert.num.FromU64U32.from tag)).val=x.val*tag.val := by
    rw [U64.wrapping_mul_val_eq,core.convert.num.FromU64U32.from_val_eq,core.convert.num.FromU64U32.from_val_eq]
    exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; change x.val*tag.val<18446744073709551616; omega)
  have bn : n≤3 := by omega
  have br : raw.val+x.val*tag.val≤(n+1)*2147483646^2 := by
    calc raw.val+x.val*tag.val≤n*2147483646^2+2147483646^2 := Nat.add_le_add hr bm
         _=(n+1)*2147483646^2 := by omega
  have bound : (n+1)*2147483646^2≤4*2147483646^2 := Nat.mul_le_mul_right _ (by omega)
  have ea : (U64.wrapping_add raw (U64.wrapping_mul (core.convert.num.FromU64U32.from x) (core.convert.num.FromU64U32.from tag))).val=raw.val+x.val*tag.val := by
    rw [U64.wrapping_add_val_eq,em]
    exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; change raw.val+x.val*tag.val<18446744073709551616; omega)
  exact ⟨em,ea,by rw [ea]; exact br⟩

#check semB_tag_raw_no_wrap
#print axioms semB_tag_raw_no_wrap
end AspisRefine.Semantic
