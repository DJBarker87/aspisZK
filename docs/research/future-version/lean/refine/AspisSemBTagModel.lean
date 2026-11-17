import AspisSemBRangeSum
import AspisSemBTagDot
import AspisSemBCopyTagData
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
open scoped BigOperators
attribute [local irreducible] semBNativeLink semBTagHigh semBTagLink semBTagSide

def semBPackWords (f : Fin 4 → Nat) : QM31Exact :=
  ⟨⟨(f 0 : M31Exact),(f 1 : M31Exact)⟩,⟨(f 2 : M31Exact),(f 3 : M31Exact)⟩⟩

theorem semB_pack_words_sum {α : Type} (xs : List α) (f : α → Fin 4 → Nat) :
    semBPackWords (fun j => (xs.map (fun x => f x j)).sum)=
      (xs.map (fun x => semBPackWords (f x))).sum := by
  induction xs with
  | nil => ext <;> simp [semBPackWords]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [←ih]
    ext <;> simp [semBPackWords,Nat.cast_add]

theorem semB_pack_words_mul (x : aspis_core.field.QM31) (tag : Nat) :
    semBPackWords (fun j => (semBQMWord x j).val*tag)=absQM31 x*(tag : QM31Exact) := by
  ext <;> simp [semBPackWords,semBQMWord,absQM31,absCM31,absM31,Nat.cast_mul]

noncomputable def semBTagModelTerm (s : Selectors) (k : Nat) : QM31Exact :=
  if h : k<272 then
    absQM31 (arrayAt s.high (semBTagHigh ⟨k,h⟩))*((semBNativeLink (semBTagLink ⟨k,h⟩)).tag.val : QM31Exact)
  else 0

theorem semB_pack_raw_term (s : Selectors) (k : Nat) :
    semBPackWords (fun j => semBTagRawTerm s j k)=semBTagModelTerm s k := by
  by_cases h : k<272
  · have reg := semB_tag_registry ⟨k,h⟩
    unfold semBTagRawTerm semBTagModelTerm
    simp only [dif_pos h]
    have hi : (core.convert.num.FromUsizeU8.from
        (arrayAt COPY_TAG_TERMS.1 ⟨k,by scalar_tac⟩)).val = (semBTagHigh ⟨k,h⟩).val := by
      rw [core.convert.num.FromUsizeU8.from_val_eq]; exact reg.1
    have ie : (⟨(core.convert.num.FromUsizeU8.from
        (arrayAt COPY_TAG_TERMS.1 ⟨k,by scalar_tac⟩)).val,by
          have := (semB_tag_word_bounds ⟨k,h⟩).1
          rw [core.convert.num.FromUsizeU8.from_val_eq]; scalar_tac⟩ : Fin (64#usize).val)=semBTagHigh ⟨k,h⟩ := Fin.ext hi
    simp only [ie,reg.2.1]
    exact semB_pack_words_mul _ _
  · simp only [semBTagRawTerm,semBTagModelTerm,dif_neg h]
    ext <;> simp [semBPackWords]

/-- Raw scalar-channel arithmetic is the ordinary tower-valued registry sum. -/
theorem semB_tag_dot_range (s : Selectors) (c : Fin 30) :
    semBTagDotValue s c=semBRange (semBTagModelTerm s)
      (semBTagOffset ⟨c.val,by omega⟩) (semBTagOffset ⟨c.val+1,by omega⟩) := by
  unfold semBTagDotValue semBTagRawSuffix semBRange
  change semBPackWords (fun j => ((List.range'
    (semBTagOffset ⟨c.val,by omega⟩)
    (semBTagOffset ⟨c.val+1,by omega⟩-semBTagOffset ⟨c.val,by omega⟩)).map
    (fun k => semBTagRawTerm s j k)).sum)=_
  rw [semB_pack_words_sum]
  simp only [semB_pack_raw_term]

#check semB_pack_words_sum
#print axioms semB_pack_words_sum
#check semB_pack_words_mul
#print axioms semB_pack_words_mul
#check semB_pack_raw_term
#print axioms semB_pack_raw_term
#check semB_tag_dot_range
#print axioms semB_tag_dot_range
end AspisRefine.Semantic
