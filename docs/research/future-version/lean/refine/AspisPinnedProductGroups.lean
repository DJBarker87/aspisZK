import AspisPinnedProductChunk10
import AspisPinnedProductShape
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
theorem product_group_shape00 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨0,by omega⟩ = (e ⟨0,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape00
theorem product_group_shape01 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨1,by omega⟩ = (0 + (e ⟨1,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape01
theorem product_group_shape02 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨2,by omega⟩ = (0 + (0 + (e ⟨2,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨49,by omega⟩ + (e ⟨50,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape02
theorem product_group_shape03 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨3,by omega⟩ = (0 + (0 + (0 + (e ⟨3,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape03
theorem product_group_shape04 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨4,by omega⟩ = (0 + (0 + (0 + (0 + (e ⟨4,by omega⟩ + (0 + (0 + (0 + (e ⟨8,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨19,by omega⟩ + (e ⟨20,by omega⟩ + (0 + (0 + (0 + (e ⟨24,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨31,by omega⟩ + (0 + (0 + (0 + (0 + (e ⟨36,by omega⟩ + (0 + (0 + (0 + (e ⟨40,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨52,by omega⟩ + (0 + (0 + (0 + (e ⟨56,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape04
theorem product_group_shape05 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨5,by omega⟩ = (0 + (0 + (0 + (0 + (0 + (e ⟨5,by omega⟩ + (e ⟨6,by omega⟩ + (0 + (0 + (e ⟨9,by omega⟩ + (e ⟨10,by omega⟩ + (e ⟨11,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨21,by omega⟩ + (e ⟨22,by omega⟩ + (0 + (0 + (e ⟨25,by omega⟩ + (e ⟨26,by omega⟩ + (e ⟨27,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨37,by omega⟩ + (e ⟨38,by omega⟩ + (e ⟨39,by omega⟩ + (0 + (e ⟨41,by omega⟩ + (e ⟨42,by omega⟩ + (e ⟨43,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨53,by omega⟩ + (e ⟨54,by omega⟩ + (0 + (0 + (e ⟨57,by omega⟩ + (e ⟨58,by omega⟩ + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape05
theorem product_group_shape06 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨6,by omega⟩ = (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨7,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨23,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨55,by omega⟩ + (0 + (0 + (0 + (e ⟨59,by omega⟩ + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape06
theorem product_group_shape07 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨7,by omega⟩ = (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨12,by omega⟩ + (e ⟨13,by omega⟩ + (e ⟨14,by omega⟩ + (e ⟨15,by omega⟩ + (e ⟨16,by omega⟩ + (e ⟨17,by omega⟩ + (e ⟨18,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨28,by omega⟩ + (e ⟨29,by omega⟩ + (e ⟨30,by omega⟩ + (0 + (e ⟨32,by omega⟩ + (e ⟨33,by omega⟩ + (e ⟨34,by omega⟩ + (e ⟨35,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨60,by omega⟩ + (e ⟨61,by omega⟩ + (e ⟨62,by omega⟩ + (e ⟨63,by omega⟩ + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape07
theorem product_group_shape08 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨8,by omega⟩ = (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨44,by omega⟩ + (0 + (0 + (e ⟨47,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape08
theorem product_group_shape09 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨9,by omega⟩ = (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨45,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape09
theorem product_group_shape10 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨10,by omega⟩ = (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨46,by omega⟩ + (0 + (0 + (0 + (0 + (e ⟨51,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape10
theorem product_group_shape11 {E : Type} [Field E] (e : Fin 64 → E) :
    groupSum e ⟨11,by omega⟩ = (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (e ⟨48,by omega⟩ + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
#print axioms product_group_shape11
theorem ProductEq00Shape : eqw (RingHom.id WideExact) ProductRoundList 0 = ProductNode0011 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0002,ProductNode0003,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0008,ProductNode0009,ProductNode0010,ProductNode0011,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq00Shape
theorem ProductEq01Shape : eqw (RingHom.id WideExact) ProductRoundList 1 = ProductNode0012 := by
  simp only [ProductNode0001,ProductNode0002,ProductNode0003,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0008,ProductNode0009,ProductNode0010,ProductNode0012,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq01Shape
theorem ProductEq02Shape : eqw (RingHom.id WideExact) ProductRoundList 2 = ProductNode0014 := by
  simp only [ProductNode0000,ProductNode0002,ProductNode0003,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0008,ProductNode0009,ProductNode0013,ProductNode0014,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq02Shape
theorem ProductEq03Shape : eqw (RingHom.id WideExact) ProductRoundList 3 = ProductNode0015 := by
  simp only [ProductNode0002,ProductNode0003,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0008,ProductNode0009,ProductNode0013,ProductNode0015,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq03Shape
theorem ProductEq04Shape : eqw (RingHom.id WideExact) ProductRoundList 4 = ProductNode0018 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0003,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0008,ProductNode0016,ProductNode0017,ProductNode0018,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq04Shape
theorem ProductEq05Shape : eqw (RingHom.id WideExact) ProductRoundList 5 = ProductNode0019 := by
  simp only [ProductNode0001,ProductNode0003,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0008,ProductNode0016,ProductNode0017,ProductNode0019,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq05Shape
theorem ProductEq06Shape : eqw (RingHom.id WideExact) ProductRoundList 6 = ProductNode0021 := by
  simp only [ProductNode0000,ProductNode0003,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0008,ProductNode0016,ProductNode0020,ProductNode0021,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq06Shape
theorem ProductEq07Shape : eqw (RingHom.id WideExact) ProductRoundList 7 = ProductNode0022 := by
  simp only [ProductNode0003,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0008,ProductNode0016,ProductNode0020,ProductNode0022,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq07Shape
theorem ProductEq08Shape : eqw (RingHom.id WideExact) ProductRoundList 8 = ProductNode0026 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0002,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0023,ProductNode0024,ProductNode0025,ProductNode0026,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq08Shape
theorem ProductEq09Shape : eqw (RingHom.id WideExact) ProductRoundList 9 = ProductNode0027 := by
  simp only [ProductNode0001,ProductNode0002,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0023,ProductNode0024,ProductNode0025,ProductNode0027,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq09Shape
theorem ProductEq10Shape : eqw (RingHom.id WideExact) ProductRoundList 10 = ProductNode0029 := by
  simp only [ProductNode0000,ProductNode0002,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0023,ProductNode0024,ProductNode0028,ProductNode0029,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq10Shape
theorem ProductEq11Shape : eqw (RingHom.id WideExact) ProductRoundList 11 = ProductNode0030 := by
  simp only [ProductNode0002,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0023,ProductNode0024,ProductNode0028,ProductNode0030,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq11Shape
theorem ProductEq12Shape : eqw (RingHom.id WideExact) ProductRoundList 12 = ProductNode0033 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0023,ProductNode0031,ProductNode0032,ProductNode0033,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq12Shape
theorem ProductEq13Shape : eqw (RingHom.id WideExact) ProductRoundList 13 = ProductNode0034 := by
  simp only [ProductNode0001,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0023,ProductNode0031,ProductNode0032,ProductNode0034,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq13Shape
theorem ProductEq14Shape : eqw (RingHom.id WideExact) ProductRoundList 14 = ProductNode0036 := by
  simp only [ProductNode0000,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0023,ProductNode0031,ProductNode0035,ProductNode0036,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq14Shape
theorem ProductEq15Shape : eqw (RingHom.id WideExact) ProductRoundList 15 = ProductNode0037 := by
  simp only [ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0023,ProductNode0031,ProductNode0035,ProductNode0037,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq15Shape
theorem ProductEq16Shape : eqw (RingHom.id WideExact) ProductRoundList 16 = ProductNode0042 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0002,ProductNode0003,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0039,ProductNode0040,ProductNode0041,ProductNode0042,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq16Shape
theorem ProductEq17Shape : eqw (RingHom.id WideExact) ProductRoundList 17 = ProductNode0043 := by
  simp only [ProductNode0001,ProductNode0002,ProductNode0003,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0039,ProductNode0040,ProductNode0041,ProductNode0043,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq17Shape
theorem ProductEq18Shape : eqw (RingHom.id WideExact) ProductRoundList 18 = ProductNode0045 := by
  simp only [ProductNode0000,ProductNode0002,ProductNode0003,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0039,ProductNode0040,ProductNode0044,ProductNode0045,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq18Shape
theorem ProductEq19Shape : eqw (RingHom.id WideExact) ProductRoundList 19 = ProductNode0046 := by
  simp only [ProductNode0002,ProductNode0003,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0039,ProductNode0040,ProductNode0044,ProductNode0046,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq19Shape
theorem ProductEq20Shape : eqw (RingHom.id WideExact) ProductRoundList 20 = ProductNode0049 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0003,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0039,ProductNode0047,ProductNode0048,ProductNode0049,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq20Shape
theorem ProductEq21Shape : eqw (RingHom.id WideExact) ProductRoundList 21 = ProductNode0050 := by
  simp only [ProductNode0001,ProductNode0003,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0039,ProductNode0047,ProductNode0048,ProductNode0050,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq21Shape
theorem ProductEq22Shape : eqw (RingHom.id WideExact) ProductRoundList 22 = ProductNode0052 := by
  simp only [ProductNode0000,ProductNode0003,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0039,ProductNode0047,ProductNode0051,ProductNode0052,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq22Shape
theorem ProductEq23Shape : eqw (RingHom.id WideExact) ProductRoundList 23 = ProductNode0053 := by
  simp only [ProductNode0003,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0039,ProductNode0047,ProductNode0051,ProductNode0053,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq23Shape
theorem ProductEq24Shape : eqw (RingHom.id WideExact) ProductRoundList 24 = ProductNode0057 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0002,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0054,ProductNode0055,ProductNode0056,ProductNode0057,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq24Shape
theorem ProductEq25Shape : eqw (RingHom.id WideExact) ProductRoundList 25 = ProductNode0058 := by
  simp only [ProductNode0001,ProductNode0002,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0054,ProductNode0055,ProductNode0056,ProductNode0058,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq25Shape
theorem ProductEq26Shape : eqw (RingHom.id WideExact) ProductRoundList 26 = ProductNode0060 := by
  simp only [ProductNode0000,ProductNode0002,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0054,ProductNode0055,ProductNode0059,ProductNode0060,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq26Shape
theorem ProductEq27Shape : eqw (RingHom.id WideExact) ProductRoundList 27 = ProductNode0061 := by
  simp only [ProductNode0002,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0054,ProductNode0055,ProductNode0059,ProductNode0061,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq27Shape
theorem ProductEq28Shape : eqw (RingHom.id WideExact) ProductRoundList 28 = ProductNode0064 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0054,ProductNode0062,ProductNode0063,ProductNode0064,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq28Shape
theorem ProductEq29Shape : eqw (RingHom.id WideExact) ProductRoundList 29 = ProductNode0065 := by
  simp only [ProductNode0001,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0054,ProductNode0062,ProductNode0063,ProductNode0065,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq29Shape
theorem ProductEq30Shape : eqw (RingHom.id WideExact) ProductRoundList 30 = ProductNode0067 := by
  simp only [ProductNode0000,ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0054,ProductNode0062,ProductNode0066,ProductNode0067,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq30Shape
theorem ProductEq31Shape : eqw (RingHom.id WideExact) ProductRoundList 31 = ProductNode0068 := by
  simp only [ProductNode0005,ProductNode0006,ProductNode0038,ProductNode0054,ProductNode0062,ProductNode0066,ProductNode0068,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq31Shape
theorem ProductEq32Shape : eqw (RingHom.id WideExact) ProductRoundList 32 = ProductNode0074 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0002,ProductNode0003,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0071,ProductNode0072,ProductNode0073,ProductNode0074,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq32Shape
theorem ProductEq33Shape : eqw (RingHom.id WideExact) ProductRoundList 33 = ProductNode0075 := by
  simp only [ProductNode0001,ProductNode0002,ProductNode0003,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0071,ProductNode0072,ProductNode0073,ProductNode0075,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq33Shape
theorem ProductEq34Shape : eqw (RingHom.id WideExact) ProductRoundList 34 = ProductNode0077 := by
  simp only [ProductNode0000,ProductNode0002,ProductNode0003,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0071,ProductNode0072,ProductNode0076,ProductNode0077,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq34Shape
theorem ProductEq35Shape : eqw (RingHom.id WideExact) ProductRoundList 35 = ProductNode0078 := by
  simp only [ProductNode0002,ProductNode0003,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0071,ProductNode0072,ProductNode0076,ProductNode0078,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq35Shape
theorem ProductEq36Shape : eqw (RingHom.id WideExact) ProductRoundList 36 = ProductNode0081 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0003,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0071,ProductNode0079,ProductNode0080,ProductNode0081,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq36Shape
theorem ProductEq37Shape : eqw (RingHom.id WideExact) ProductRoundList 37 = ProductNode0082 := by
  simp only [ProductNode0001,ProductNode0003,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0071,ProductNode0079,ProductNode0080,ProductNode0082,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq37Shape
theorem ProductEq38Shape : eqw (RingHom.id WideExact) ProductRoundList 38 = ProductNode0084 := by
  simp only [ProductNode0000,ProductNode0003,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0071,ProductNode0079,ProductNode0083,ProductNode0084,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq38Shape
theorem ProductEq39Shape : eqw (RingHom.id WideExact) ProductRoundList 39 = ProductNode0085 := by
  simp only [ProductNode0003,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0071,ProductNode0079,ProductNode0083,ProductNode0085,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq39Shape
theorem ProductEq40Shape : eqw (RingHom.id WideExact) ProductRoundList 40 = ProductNode0089 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0002,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0086,ProductNode0087,ProductNode0088,ProductNode0089,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq40Shape
theorem ProductEq41Shape : eqw (RingHom.id WideExact) ProductRoundList 41 = ProductNode0090 := by
  simp only [ProductNode0001,ProductNode0002,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0086,ProductNode0087,ProductNode0088,ProductNode0090,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq41Shape
theorem ProductEq42Shape : eqw (RingHom.id WideExact) ProductRoundList 42 = ProductNode0092 := by
  simp only [ProductNode0000,ProductNode0002,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0086,ProductNode0087,ProductNode0091,ProductNode0092,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq42Shape
theorem ProductEq43Shape : eqw (RingHom.id WideExact) ProductRoundList 43 = ProductNode0093 := by
  simp only [ProductNode0002,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0086,ProductNode0087,ProductNode0091,ProductNode0093,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq43Shape
theorem ProductEq44Shape : eqw (RingHom.id WideExact) ProductRoundList 44 = ProductNode0096 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0086,ProductNode0094,ProductNode0095,ProductNode0096,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq44Shape
theorem ProductEq45Shape : eqw (RingHom.id WideExact) ProductRoundList 45 = ProductNode0097 := by
  simp only [ProductNode0001,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0086,ProductNode0094,ProductNode0095,ProductNode0097,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq45Shape
theorem ProductEq46Shape : eqw (RingHom.id WideExact) ProductRoundList 46 = ProductNode0099 := by
  simp only [ProductNode0000,ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0086,ProductNode0094,ProductNode0098,ProductNode0099,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq46Shape
theorem ProductEq47Shape : eqw (RingHom.id WideExact) ProductRoundList 47 = ProductNode0100 := by
  simp only [ProductNode0004,ProductNode0069,ProductNode0070,ProductNode0086,ProductNode0094,ProductNode0098,ProductNode0100,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq47Shape
theorem ProductEq48Shape : eqw (RingHom.id WideExact) ProductRoundList 48 = ProductNode0105 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0002,ProductNode0003,ProductNode0069,ProductNode0101,ProductNode0102,ProductNode0103,ProductNode0104,ProductNode0105,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq48Shape
theorem ProductEq49Shape : eqw (RingHom.id WideExact) ProductRoundList 49 = ProductNode0106 := by
  simp only [ProductNode0001,ProductNode0002,ProductNode0003,ProductNode0069,ProductNode0101,ProductNode0102,ProductNode0103,ProductNode0104,ProductNode0106,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq49Shape
theorem ProductEq50Shape : eqw (RingHom.id WideExact) ProductRoundList 50 = ProductNode0108 := by
  simp only [ProductNode0000,ProductNode0002,ProductNode0003,ProductNode0069,ProductNode0101,ProductNode0102,ProductNode0103,ProductNode0107,ProductNode0108,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq50Shape
theorem ProductEq51Shape : eqw (RingHom.id WideExact) ProductRoundList 51 = ProductNode0109 := by
  simp only [ProductNode0002,ProductNode0003,ProductNode0069,ProductNode0101,ProductNode0102,ProductNode0103,ProductNode0107,ProductNode0109,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq51Shape
theorem ProductEq52Shape : eqw (RingHom.id WideExact) ProductRoundList 52 = ProductNode0112 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0003,ProductNode0069,ProductNode0101,ProductNode0102,ProductNode0110,ProductNode0111,ProductNode0112,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq52Shape
theorem ProductEq53Shape : eqw (RingHom.id WideExact) ProductRoundList 53 = ProductNode0113 := by
  simp only [ProductNode0001,ProductNode0003,ProductNode0069,ProductNode0101,ProductNode0102,ProductNode0110,ProductNode0111,ProductNode0113,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq53Shape
theorem ProductEq54Shape : eqw (RingHom.id WideExact) ProductRoundList 54 = ProductNode0115 := by
  simp only [ProductNode0000,ProductNode0003,ProductNode0069,ProductNode0101,ProductNode0102,ProductNode0110,ProductNode0114,ProductNode0115,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq54Shape
theorem ProductEq55Shape : eqw (RingHom.id WideExact) ProductRoundList 55 = ProductNode0116 := by
  simp only [ProductNode0003,ProductNode0069,ProductNode0101,ProductNode0102,ProductNode0110,ProductNode0114,ProductNode0116,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq55Shape
theorem ProductEq56Shape : eqw (RingHom.id WideExact) ProductRoundList 56 = ProductNode0120 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0002,ProductNode0069,ProductNode0101,ProductNode0117,ProductNode0118,ProductNode0119,ProductNode0120,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq56Shape
theorem ProductEq57Shape : eqw (RingHom.id WideExact) ProductRoundList 57 = ProductNode0121 := by
  simp only [ProductNode0001,ProductNode0002,ProductNode0069,ProductNode0101,ProductNode0117,ProductNode0118,ProductNode0119,ProductNode0121,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq57Shape
theorem ProductEq58Shape : eqw (RingHom.id WideExact) ProductRoundList 58 = ProductNode0123 := by
  simp only [ProductNode0000,ProductNode0002,ProductNode0069,ProductNode0101,ProductNode0117,ProductNode0118,ProductNode0122,ProductNode0123,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq58Shape
theorem ProductEq59Shape : eqw (RingHom.id WideExact) ProductRoundList 59 = ProductNode0124 := by
  simp only [ProductNode0002,ProductNode0069,ProductNode0101,ProductNode0117,ProductNode0118,ProductNode0122,ProductNode0124,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq59Shape
theorem ProductEq60Shape : eqw (RingHom.id WideExact) ProductRoundList 60 = ProductNode0127 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0069,ProductNode0101,ProductNode0117,ProductNode0125,ProductNode0126,ProductNode0127,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq60Shape
theorem ProductEq61Shape : eqw (RingHom.id WideExact) ProductRoundList 61 = ProductNode0128 := by
  simp only [ProductNode0001,ProductNode0069,ProductNode0101,ProductNode0117,ProductNode0125,ProductNode0126,ProductNode0128,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq61Shape
theorem ProductEq62Shape : eqw (RingHom.id WideExact) ProductRoundList 62 = ProductNode0130 := by
  simp only [ProductNode0000,ProductNode0069,ProductNode0101,ProductNode0117,ProductNode0125,ProductNode0129,ProductNode0130,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq62Shape
theorem ProductEq63Shape : eqw (RingHom.id WideExact) ProductRoundList 63 = ProductNode0131 := by
  simp only [ProductNode0069,ProductNode0101,ProductNode0117,ProductNode0125,ProductNode0129,ProductNode0131,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  rfl
#print axioms ProductEq63Shape
def ProductEqs : Fin 64 → WideExact := ![ProductNode0011,ProductNode0012,ProductNode0014,ProductNode0015,ProductNode0018,ProductNode0019,ProductNode0021,ProductNode0022,ProductNode0026,ProductNode0027,ProductNode0029,ProductNode0030,ProductNode0033,ProductNode0034,ProductNode0036,ProductNode0037,ProductNode0042,ProductNode0043,ProductNode0045,ProductNode0046,ProductNode0049,ProductNode0050,ProductNode0052,ProductNode0053,ProductNode0057,ProductNode0058,ProductNode0060,ProductNode0061,ProductNode0064,ProductNode0065,ProductNode0067,ProductNode0068,ProductNode0074,ProductNode0075,ProductNode0077,ProductNode0078,ProductNode0081,ProductNode0082,ProductNode0084,ProductNode0085,ProductNode0089,ProductNode0090,ProductNode0092,ProductNode0093,ProductNode0096,ProductNode0097,ProductNode0099,ProductNode0100,ProductNode0105,ProductNode0106,ProductNode0108,ProductNode0109,ProductNode0112,ProductNode0113,ProductNode0115,ProductNode0116,ProductNode0120,ProductNode0121,ProductNode0123,ProductNode0124,ProductNode0127,ProductNode0128,ProductNode0130,ProductNode0131]
theorem ProductEqsShape : (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val) = ProductEqs := by
  funext j
  fin_cases j
  · exact ProductEq00Shape
  · exact ProductEq01Shape
  · exact ProductEq02Shape
  · exact ProductEq03Shape
  · exact ProductEq04Shape
  · exact ProductEq05Shape
  · exact ProductEq06Shape
  · exact ProductEq07Shape
  · exact ProductEq08Shape
  · exact ProductEq09Shape
  · exact ProductEq10Shape
  · exact ProductEq11Shape
  · exact ProductEq12Shape
  · exact ProductEq13Shape
  · exact ProductEq14Shape
  · exact ProductEq15Shape
  · exact ProductEq16Shape
  · exact ProductEq17Shape
  · exact ProductEq18Shape
  · exact ProductEq19Shape
  · exact ProductEq20Shape
  · exact ProductEq21Shape
  · exact ProductEq22Shape
  · exact ProductEq23Shape
  · exact ProductEq24Shape
  · exact ProductEq25Shape
  · exact ProductEq26Shape
  · exact ProductEq27Shape
  · exact ProductEq28Shape
  · exact ProductEq29Shape
  · exact ProductEq30Shape
  · exact ProductEq31Shape
  · exact ProductEq32Shape
  · exact ProductEq33Shape
  · exact ProductEq34Shape
  · exact ProductEq35Shape
  · exact ProductEq36Shape
  · exact ProductEq37Shape
  · exact ProductEq38Shape
  · exact ProductEq39Shape
  · exact ProductEq40Shape
  · exact ProductEq41Shape
  · exact ProductEq42Shape
  · exact ProductEq43Shape
  · exact ProductEq44Shape
  · exact ProductEq45Shape
  · exact ProductEq46Shape
  · exact ProductEq47Shape
  · exact ProductEq48Shape
  · exact ProductEq49Shape
  · exact ProductEq50Shape
  · exact ProductEq51Shape
  · exact ProductEq52Shape
  · exact ProductEq53Shape
  · exact ProductEq54Shape
  · exact ProductEq55Shape
  · exact ProductEq56Shape
  · exact ProductEq57Shape
  · exact ProductEq58Shape
  · exact ProductEq59Shape
  · exact ProductEq60Shape
  · exact ProductEq61Shape
  · exact ProductEq62Shape
  · exact ProductEq63Shape
attribute [local irreducible] ProductNode0011 ProductNode0012 ProductNode0014 ProductNode0015 ProductNode0018 ProductNode0019 ProductNode0021 ProductNode0022 ProductNode0026 ProductNode0027 ProductNode0029 ProductNode0030 ProductNode0033 ProductNode0034 ProductNode0036 ProductNode0037 ProductNode0042 ProductNode0043 ProductNode0045 ProductNode0046 ProductNode0049 ProductNode0050 ProductNode0052 ProductNode0053 ProductNode0057 ProductNode0058 ProductNode0060 ProductNode0061 ProductNode0064 ProductNode0065 ProductNode0067 ProductNode0068 ProductNode0074 ProductNode0075 ProductNode0077 ProductNode0078 ProductNode0081 ProductNode0082 ProductNode0084 ProductNode0085 ProductNode0089 ProductNode0090 ProductNode0092 ProductNode0093 ProductNode0096 ProductNode0097 ProductNode0099 ProductNode0100 ProductNode0105 ProductNode0106 ProductNode0108 ProductNode0109 ProductNode0112 ProductNode0113 ProductNode0115 ProductNode0116 ProductNode0120 ProductNode0121 ProductNode0123 ProductNode0124 ProductNode0127 ProductNode0128 ProductNode0130 ProductNode0131
def ProductGroups : Fin 12 → WideExact := ![ProductNode0195,ProductNode0197,ProductNode0248,ProductNode0252,ProductNode0309,ProductNode0368,ProductNode0428,ProductNode0492,ProductNode0540,ProductNode0586,ProductNode0638,ProductNode0687]
theorem ProductGroupsShape : groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val) = ProductGroups := by
  rw [ProductEqsShape]
  funext g
  fin_cases g
  · rw [product_group_shape00]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0137,ProductNode0138,ProductNode0139,ProductNode0140,ProductNode0141,ProductNode0142,ProductNode0143,ProductNode0144,ProductNode0145,ProductNode0146,ProductNode0147,ProductNode0148,ProductNode0149,ProductNode0150,ProductNode0151,ProductNode0152,ProductNode0153,ProductNode0154,ProductNode0155,ProductNode0156,ProductNode0157,ProductNode0158,ProductNode0159,ProductNode0160,ProductNode0161,ProductNode0162,ProductNode0163,ProductNode0164,ProductNode0165,ProductNode0166,ProductNode0167,ProductNode0168,ProductNode0169,ProductNode0170,ProductNode0171,ProductNode0172,ProductNode0173,ProductNode0174,ProductNode0175,ProductNode0176,ProductNode0177,ProductNode0178,ProductNode0179,ProductNode0180,ProductNode0181,ProductNode0182,ProductNode0183,ProductNode0184,ProductNode0185,ProductNode0186,ProductNode0187,ProductNode0188,ProductNode0189,ProductNode0190,ProductNode0191,ProductNode0192,ProductNode0193,ProductNode0194,ProductNode0195,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape01]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0137,ProductNode0138,ProductNode0139,ProductNode0140,ProductNode0141,ProductNode0142,ProductNode0143,ProductNode0144,ProductNode0145,ProductNode0146,ProductNode0147,ProductNode0148,ProductNode0149,ProductNode0150,ProductNode0151,ProductNode0152,ProductNode0153,ProductNode0154,ProductNode0155,ProductNode0156,ProductNode0157,ProductNode0158,ProductNode0159,ProductNode0160,ProductNode0161,ProductNode0162,ProductNode0163,ProductNode0164,ProductNode0165,ProductNode0166,ProductNode0167,ProductNode0168,ProductNode0169,ProductNode0170,ProductNode0171,ProductNode0172,ProductNode0173,ProductNode0174,ProductNode0175,ProductNode0176,ProductNode0177,ProductNode0178,ProductNode0179,ProductNode0180,ProductNode0181,ProductNode0182,ProductNode0183,ProductNode0184,ProductNode0185,ProductNode0186,ProductNode0187,ProductNode0188,ProductNode0189,ProductNode0190,ProductNode0191,ProductNode0192,ProductNode0193,ProductNode0196,ProductNode0197,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape02]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0137,ProductNode0138,ProductNode0139,ProductNode0140,ProductNode0141,ProductNode0142,ProductNode0143,ProductNode0144,ProductNode0198,ProductNode0199,ProductNode0200,ProductNode0201,ProductNode0202,ProductNode0203,ProductNode0204,ProductNode0205,ProductNode0206,ProductNode0207,ProductNode0208,ProductNode0209,ProductNode0210,ProductNode0211,ProductNode0212,ProductNode0213,ProductNode0214,ProductNode0215,ProductNode0216,ProductNode0217,ProductNode0218,ProductNode0219,ProductNode0220,ProductNode0221,ProductNode0222,ProductNode0223,ProductNode0224,ProductNode0225,ProductNode0226,ProductNode0227,ProductNode0228,ProductNode0229,ProductNode0230,ProductNode0231,ProductNode0232,ProductNode0233,ProductNode0234,ProductNode0235,ProductNode0236,ProductNode0237,ProductNode0238,ProductNode0239,ProductNode0240,ProductNode0241,ProductNode0242,ProductNode0243,ProductNode0244,ProductNode0245,ProductNode0246,ProductNode0247,ProductNode0248,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape03]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0137,ProductNode0138,ProductNode0139,ProductNode0140,ProductNode0141,ProductNode0142,ProductNode0143,ProductNode0144,ProductNode0145,ProductNode0146,ProductNode0147,ProductNode0148,ProductNode0149,ProductNode0150,ProductNode0151,ProductNode0152,ProductNode0153,ProductNode0154,ProductNode0155,ProductNode0156,ProductNode0157,ProductNode0158,ProductNode0159,ProductNode0160,ProductNode0161,ProductNode0162,ProductNode0163,ProductNode0164,ProductNode0165,ProductNode0166,ProductNode0167,ProductNode0168,ProductNode0169,ProductNode0170,ProductNode0171,ProductNode0172,ProductNode0173,ProductNode0174,ProductNode0175,ProductNode0176,ProductNode0177,ProductNode0178,ProductNode0179,ProductNode0180,ProductNode0181,ProductNode0182,ProductNode0183,ProductNode0184,ProductNode0185,ProductNode0186,ProductNode0187,ProductNode0188,ProductNode0189,ProductNode0190,ProductNode0191,ProductNode0249,ProductNode0250,ProductNode0251,ProductNode0252,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape04]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0137,ProductNode0138,ProductNode0253,ProductNode0254,ProductNode0255,ProductNode0256,ProductNode0257,ProductNode0258,ProductNode0259,ProductNode0260,ProductNode0261,ProductNode0262,ProductNode0263,ProductNode0264,ProductNode0265,ProductNode0266,ProductNode0267,ProductNode0268,ProductNode0269,ProductNode0270,ProductNode0271,ProductNode0272,ProductNode0273,ProductNode0274,ProductNode0275,ProductNode0276,ProductNode0277,ProductNode0278,ProductNode0279,ProductNode0280,ProductNode0281,ProductNode0282,ProductNode0283,ProductNode0284,ProductNode0285,ProductNode0286,ProductNode0287,ProductNode0288,ProductNode0289,ProductNode0290,ProductNode0291,ProductNode0292,ProductNode0293,ProductNode0294,ProductNode0295,ProductNode0296,ProductNode0297,ProductNode0298,ProductNode0299,ProductNode0300,ProductNode0301,ProductNode0302,ProductNode0303,ProductNode0304,ProductNode0305,ProductNode0306,ProductNode0307,ProductNode0308,ProductNode0309,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape05]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0310,ProductNode0311,ProductNode0312,ProductNode0313,ProductNode0314,ProductNode0315,ProductNode0316,ProductNode0317,ProductNode0318,ProductNode0319,ProductNode0320,ProductNode0321,ProductNode0322,ProductNode0323,ProductNode0324,ProductNode0325,ProductNode0326,ProductNode0327,ProductNode0328,ProductNode0329,ProductNode0330,ProductNode0331,ProductNode0332,ProductNode0333,ProductNode0334,ProductNode0335,ProductNode0336,ProductNode0337,ProductNode0338,ProductNode0339,ProductNode0340,ProductNode0341,ProductNode0342,ProductNode0343,ProductNode0344,ProductNode0345,ProductNode0346,ProductNode0347,ProductNode0348,ProductNode0349,ProductNode0350,ProductNode0351,ProductNode0352,ProductNode0353,ProductNode0354,ProductNode0355,ProductNode0356,ProductNode0357,ProductNode0358,ProductNode0359,ProductNode0360,ProductNode0361,ProductNode0362,ProductNode0363,ProductNode0364,ProductNode0365,ProductNode0366,ProductNode0367,ProductNode0368,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape06]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0369,ProductNode0370,ProductNode0371,ProductNode0372,ProductNode0373,ProductNode0374,ProductNode0375,ProductNode0376,ProductNode0377,ProductNode0378,ProductNode0379,ProductNode0380,ProductNode0381,ProductNode0382,ProductNode0383,ProductNode0384,ProductNode0385,ProductNode0386,ProductNode0387,ProductNode0388,ProductNode0389,ProductNode0390,ProductNode0391,ProductNode0392,ProductNode0393,ProductNode0394,ProductNode0395,ProductNode0396,ProductNode0397,ProductNode0398,ProductNode0399,ProductNode0400,ProductNode0401,ProductNode0402,ProductNode0403,ProductNode0404,ProductNode0405,ProductNode0406,ProductNode0407,ProductNode0408,ProductNode0409,ProductNode0410,ProductNode0411,ProductNode0412,ProductNode0413,ProductNode0414,ProductNode0415,ProductNode0416,ProductNode0417,ProductNode0418,ProductNode0419,ProductNode0420,ProductNode0421,ProductNode0422,ProductNode0423,ProductNode0424,ProductNode0425,ProductNode0426,ProductNode0427,ProductNode0428,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape07]
    simp only [ProductNode0429,ProductNode0430,ProductNode0431,ProductNode0432,ProductNode0433,ProductNode0434,ProductNode0435,ProductNode0436,ProductNode0437,ProductNode0438,ProductNode0439,ProductNode0440,ProductNode0441,ProductNode0442,ProductNode0443,ProductNode0444,ProductNode0445,ProductNode0446,ProductNode0447,ProductNode0448,ProductNode0449,ProductNode0450,ProductNode0451,ProductNode0452,ProductNode0453,ProductNode0454,ProductNode0455,ProductNode0456,ProductNode0457,ProductNode0458,ProductNode0459,ProductNode0460,ProductNode0461,ProductNode0462,ProductNode0463,ProductNode0464,ProductNode0465,ProductNode0466,ProductNode0467,ProductNode0468,ProductNode0469,ProductNode0470,ProductNode0471,ProductNode0472,ProductNode0473,ProductNode0474,ProductNode0475,ProductNode0476,ProductNode0477,ProductNode0478,ProductNode0479,ProductNode0480,ProductNode0481,ProductNode0482,ProductNode0483,ProductNode0484,ProductNode0485,ProductNode0486,ProductNode0487,ProductNode0488,ProductNode0489,ProductNode0490,ProductNode0491,ProductNode0492,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape08]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0137,ProductNode0138,ProductNode0139,ProductNode0140,ProductNode0141,ProductNode0142,ProductNode0143,ProductNode0144,ProductNode0145,ProductNode0146,ProductNode0147,ProductNode0493,ProductNode0494,ProductNode0495,ProductNode0496,ProductNode0497,ProductNode0498,ProductNode0499,ProductNode0500,ProductNode0501,ProductNode0502,ProductNode0503,ProductNode0504,ProductNode0505,ProductNode0506,ProductNode0507,ProductNode0508,ProductNode0509,ProductNode0510,ProductNode0511,ProductNode0512,ProductNode0513,ProductNode0514,ProductNode0515,ProductNode0516,ProductNode0517,ProductNode0518,ProductNode0519,ProductNode0520,ProductNode0521,ProductNode0522,ProductNode0523,ProductNode0524,ProductNode0525,ProductNode0526,ProductNode0527,ProductNode0528,ProductNode0529,ProductNode0530,ProductNode0531,ProductNode0532,ProductNode0533,ProductNode0534,ProductNode0535,ProductNode0536,ProductNode0537,ProductNode0538,ProductNode0539,ProductNode0540,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape09]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0137,ProductNode0138,ProductNode0139,ProductNode0140,ProductNode0141,ProductNode0142,ProductNode0143,ProductNode0144,ProductNode0145,ProductNode0146,ProductNode0147,ProductNode0148,ProductNode0149,ProductNode0541,ProductNode0542,ProductNode0543,ProductNode0544,ProductNode0545,ProductNode0546,ProductNode0547,ProductNode0548,ProductNode0549,ProductNode0550,ProductNode0551,ProductNode0552,ProductNode0553,ProductNode0554,ProductNode0555,ProductNode0556,ProductNode0557,ProductNode0558,ProductNode0559,ProductNode0560,ProductNode0561,ProductNode0562,ProductNode0563,ProductNode0564,ProductNode0565,ProductNode0566,ProductNode0567,ProductNode0568,ProductNode0569,ProductNode0570,ProductNode0571,ProductNode0572,ProductNode0573,ProductNode0574,ProductNode0575,ProductNode0576,ProductNode0577,ProductNode0578,ProductNode0579,ProductNode0580,ProductNode0581,ProductNode0582,ProductNode0583,ProductNode0584,ProductNode0585,ProductNode0586,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape10]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0137,ProductNode0138,ProductNode0139,ProductNode0140,ProductNode0141,ProductNode0142,ProductNode0143,ProductNode0587,ProductNode0588,ProductNode0589,ProductNode0590,ProductNode0591,ProductNode0592,ProductNode0593,ProductNode0594,ProductNode0595,ProductNode0596,ProductNode0597,ProductNode0598,ProductNode0599,ProductNode0600,ProductNode0601,ProductNode0602,ProductNode0603,ProductNode0604,ProductNode0605,ProductNode0606,ProductNode0607,ProductNode0608,ProductNode0609,ProductNode0610,ProductNode0611,ProductNode0612,ProductNode0613,ProductNode0614,ProductNode0615,ProductNode0616,ProductNode0617,ProductNode0618,ProductNode0619,ProductNode0620,ProductNode0621,ProductNode0622,ProductNode0623,ProductNode0624,ProductNode0625,ProductNode0626,ProductNode0627,ProductNode0628,ProductNode0629,ProductNode0630,ProductNode0631,ProductNode0632,ProductNode0633,ProductNode0634,ProductNode0635,ProductNode0636,ProductNode0637,ProductNode0638,ProductEqs,ProductGroups,product_word_zero]
    rfl
  · rw [product_group_shape11]
    simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0136,ProductNode0137,ProductNode0138,ProductNode0139,ProductNode0140,ProductNode0141,ProductNode0142,ProductNode0143,ProductNode0144,ProductNode0145,ProductNode0146,ProductNode0639,ProductNode0640,ProductNode0641,ProductNode0642,ProductNode0643,ProductNode0644,ProductNode0645,ProductNode0646,ProductNode0647,ProductNode0648,ProductNode0649,ProductNode0650,ProductNode0651,ProductNode0652,ProductNode0653,ProductNode0654,ProductNode0655,ProductNode0656,ProductNode0657,ProductNode0658,ProductNode0659,ProductNode0660,ProductNode0661,ProductNode0662,ProductNode0663,ProductNode0664,ProductNode0665,ProductNode0666,ProductNode0667,ProductNode0668,ProductNode0669,ProductNode0670,ProductNode0671,ProductNode0672,ProductNode0673,ProductNode0674,ProductNode0675,ProductNode0676,ProductNode0677,ProductNode0678,ProductNode0679,ProductNode0680,ProductNode0681,ProductNode0682,ProductNode0683,ProductNode0684,ProductNode0685,ProductNode0686,ProductNode0687,ProductEqs,ProductGroups,product_word_zero]
    rfl
def ProductColumns : Fin 16 → WideExact := ![ProductNode0695,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0708,ProductNode0711,ProductNode0723,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0733,ProductNode0743,ProductNode0754]
attribute [local irreducible] ProductNode0195 ProductNode0197 ProductNode0248 ProductNode0252 ProductNode0309 ProductNode0368 ProductNode0428 ProductNode0492 ProductNode0540 ProductNode0586 ProductNode0638 ProductNode0687
theorem ProductColumnsShape : (fun s => maskColumn (groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val)) s) = ProductColumns := by
  rw [ProductGroupsShape]
  funext t
  fin_cases t
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0694,ProductNode0695,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0698,ProductNode0699,ProductNode0700,ProductNode0701,ProductNode0702,ProductNode0703,ProductNode0704,ProductNode0705,ProductNode0706,ProductNode0707,ProductNode0708,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0709,ProductNode0710,ProductNode0711,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0712,ProductNode0713,ProductNode0714,ProductNode0715,ProductNode0716,ProductNode0717,ProductNode0718,ProductNode0719,ProductNode0720,ProductNode0721,ProductNode0722,ProductNode0723,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0724,ProductNode0725,ProductNode0726,ProductNode0727,ProductNode0728,ProductNode0729,ProductNode0730,ProductNode0731,ProductNode0732,ProductNode0733,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0132,ProductNode0698,ProductNode0734,ProductNode0735,ProductNode0736,ProductNode0737,ProductNode0738,ProductNode0739,ProductNode0740,ProductNode0741,ProductNode0742,ProductNode0743,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
  · simp only [ProductNode0712,ProductNode0744,ProductNode0745,ProductNode0746,ProductNode0747,ProductNode0748,ProductNode0749,ProductNode0750,ProductNode0751,ProductNode0752,ProductNode0753,ProductNode0754,maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]
    rfl
#print axioms ProductEqsShape
#print axioms ProductGroupsShape
#print axioms ProductColumnsShape
end AspisRefine.PinnedArithmetic
