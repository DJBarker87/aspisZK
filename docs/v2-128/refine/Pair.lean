import Decode

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

open scoped Classical
open core.option.Option.Insts

def OptionLaws : Prop :=
  (∀ x : Quintic, CoreOpsTry_traitTry.branch (some x) =
    Result.ok (core.ops.control_flow.ControlFlow.Continue x)) ∧
  CoreOpsTry_traitTry.branch (none : Option Quintic) =
    Result.ok (core.ops.control_flow.ControlFlow.Break none) ∧
  CoreOpsTry_traitFromResidualOptionNever.from_residual Decic none = Result.ok none

theorem halves (b : Slice U8) (h : b.val.length = 40) :
    ∃ l r : Slice U8, l.val = b.val.take 20 ∧ r.val = b.val.drop 20 ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      b { «end» := 20#usize } = Result.ok l ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := 20#usize, «end» := 40#usize } = Result.ok r := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,Slice.length,h,List.slice,
    List.take_of_length_le]

theorem read_pair (x : Bytes) :
    readG x 0 = algebraMap F G (readF (x.take 20) 0) +
      AdjoinRoot.root (quadratic F) * algebraMap F G (readF (x.drop 20) 0) := by
  rw [readG,basis2,readF,readF]
  congr 3
  · funext k
    have hk := k.isLt
    simp only [Payload.word,Fin.val_zero,mul_zero,zero_add,List.getElem?_take]
    simp [show 4*k.val < 20 by omega,show 4*k.val+1 < 20 by omega,
      show 4*k.val+2 < 20 by omega,show 4*k.val+3 < 20 by omega]
  · congr 1
    funext k
    simp only [Payload.word,Fin.val_one,mul_one,mul_zero,zero_add,List.getElem?_drop,
      Nat.add_assoc]

def validPair (x : Bytes) := x.length = 40 ∧ wordsOK (x.take 20) 20 ∧ wordsOK (x.drop 20) 20

theorem g_decode (laws : OptionLaws) (b : Slice U8) :
    ∃ r, Decic.from_le_bytes b = Result.ok r ∧
      r.map absG = (if validPair (bytes b.val) then some (readG (bytes b.val) 0) else none) ∧
      ∀ x, r = some x → CanonG x := by
  by_cases h : b.val.length = 40
  · obtain ⟨l,r,hl,hr,el,er⟩ := halves b h
    have len : Slice.len b = 40#usize := by apply UScalar.val_eq_imp; exact h
    have ll : l.val.length = 20 := by simp [hl,h]
    have lr : r.val.length = 20 := by simp [hr,h]
    have bl : (bytes b.val).take 20 = bytes l.val := by simp [bytes,hl,List.map_take]
    have br : (bytes b.val).drop 20 = bytes r.val := by simp [bytes,hr,List.map_drop]
    have hv : validPair (bytes b.val) ↔ CanonF (unpack l) ∧ CanonF (unpack r) := by
      rw [validPair,bl,br,unpack_ok,unpack_ok]
      simp only [wordsOK,show (bytes l.val).length = 20 by simp [bytes,ll],
        show (bytes r.val).length = 20 by simp [bytes,lr],
        show (bytes b.val).length = 40 by simp [bytes,h],true_and]
    rw [read_pair,bl,br,← unpack_value,← unpack_value]
    simp only [Decic.from_le_bytes,len,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      el,er,bind_ok,f_parse l ll,f_parse r lr,hv]
    by_cases a : CanonF (unpack l) <;> by_cases c : CanonF (unpack r) <;>
      simp [a,c,laws.1,laws.2.1,laws.2.2,CanonG,absG]
  · have hw : ¬ validPair (bytes b.val) := fun w => h (by simpa [bytes] using w.1)
    have hn : Slice.len b ≠ 40#usize := fun eq => h (congrArg UScalar.val eq)
    exact ⟨none,by simp [Decic.from_le_bytes,hn],by simp [hw],by simp⟩

#print axioms halves
#print axioms read_pair
#print axioms g_decode
end
end V2.Refine
