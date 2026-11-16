import AspisSemBCopyWeightBits
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBNativeLink semBModelLink

/-- Binary source link weights, at every append index and both native variants.
The level bound proves the shift is unmasked; the one-bit bound proves the
subtraction does not wrap. -/
theorem SemBFact_link_weight (i : Fin 136) (index : U64)
    (variant : PoolV1PairForestCompiledVariantV1) :
    ∃ out, link_weight (semBNativeLink i) index variant=.ok out ∧ out.val≤1 ∧
      (out.val : QM31Exact)=R0P.copyLinkWeight (semBModelLink i) index.val (semBCopyVariant variant) := by
  let link := semBNativeLink i
  have hk : link.weight_kind.val<5 := (semB_copy_link_bounds i).2.1
  have hl : link.weight_level.val<64 := (semB_copy_link_bounds i).2.2.1
  have reg := semB_copy_link_registry i
  have em : (semBModelLink i).weightKind.val=link.weight_kind.val := reg.2.1.symm
  have el : (semBModelLink i).weightLevel=link.weight_level.val := reg.2.2.1.symm
  generalize ek : link.weight_kind.val=k at hk
  interval_cases k
  · have ew : link.weight_kind=0#u8 := by apply UScalar.val_eq_imp; exact ek
    dsimp only [link] at ew
    refine ⟨1#u32,?_,by decide,?_⟩
    · simp only [link_weight,ew,aspis_core.field.M31.ONE]
      rfl
    · simp only [R0P.copyLinkWeight,em,ek]
      simp
  · have ew : link.weight_kind=1#u8 := by apply UScalar.val_eq_imp; exact ek
    dsimp only [link] at ew
    cases variant
    · refine ⟨1#u32,?_,by decide,?_⟩
      · simp [link_weight,ew,semB_copy_variant_eq,semBCopyVariant,lift,bind_ok,core.convert.num.FromU32Bool.from]
        rfl
      · simp [R0P.copyLinkWeight,em,ek,semBCopyVariant]
    · refine ⟨0#u32,?_,by decide,?_⟩
      · simp [link_weight,ew,semB_copy_variant_eq,semBCopyVariant,lift,bind_ok,core.convert.num.FromU32Bool.from]
        rfl
      · simp [R0P.copyLinkWeight,em,ek,semBCopyVariant]
  · have ew : link.weight_kind=2#u8 := by apply UScalar.val_eq_imp; exact ek
    dsimp only [link] at ew
    cases variant
    · refine ⟨0#u32,?_,by decide,?_⟩
      · simp [link_weight,ew,semB_copy_variant_eq,semBCopyVariant,lift,bind_ok,core.convert.num.FromU32Bool.from]
        rfl
      · simp [R0P.copyLinkWeight,em,ek,semBCopyVariant]
    · refine ⟨1#u32,?_,by decide,?_⟩
      · simp [link_weight,ew,semB_copy_variant_eq,semBCopyVariant,lift,bind_ok,core.convert.num.FromU32Bool.from]
        rfl
      · simp [R0P.copyLinkWeight,em,ek,semBCopyVariant]
  · have ew : link.weight_kind=3#u8 := by apply UScalar.val_eq_imp; exact ek
    dsimp only [link] at ew
    let bit := UScalar.cast .U32 (U64.wrapping_shr index (core.convert.num.FromU32U8.from link.weight_level) &&& 1#u64)
    have hb := semB_copy_weight_bit index link.weight_level hl
    have eb : bit.val=(index.val >>> link.weight_level.val) &&& 1 := hb.1
    have bb : bit.val≤1 := hb.2
    have es : (U32.wrapping_sub 1#u32 bit).val=1-bit.val := by
      rw [u32_sub_no_wrap _ _ (by scalar_tac)]
      scalar_tac
    refine ⟨U32.wrapping_sub 1#u32 bit,?_,?_,?_⟩
    · simp only [link_weight,ew,lift,bind_ok]
      rfl
    · rw [es]; omega
    · simp only [R0P.copyLinkWeight,em,ek,el,es,eb]
  · have ew : link.weight_kind=4#u8 := by apply UScalar.val_eq_imp; exact ek
    dsimp only [link] at ew
    let bit := UScalar.cast .U32 (U64.wrapping_shr index (core.convert.num.FromU32U8.from link.weight_level) &&& 1#u64)
    have hb := semB_copy_weight_bit index link.weight_level hl
    refine ⟨bit,?_,hb.2,?_⟩
    · simp only [link_weight,ew,lift,bind_ok]
      rfl
    · simp only [R0P.copyLinkWeight,em,ek,el]
      convert congrArg (fun n : Nat => (n : QM31Exact)) hb.1 using 1 <;> rfl

#check SemBFact_link_weight
#print axioms SemBFact_link_weight
end AspisRefine.Semantic
