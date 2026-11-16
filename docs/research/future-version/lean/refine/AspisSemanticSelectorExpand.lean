import AspisSemanticSelectorSplit
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Symbolic binary split of a bounded coordinate vector. -/
def selectorSplit {n : Nat} (f : Fin n → QM31Exact) (x : QM31Exact) (count : Nat)
    (j : Fin n) : QM31Exact :=
  if j.val<2*count then f ⟨j.val/2,by have := j.isLt; omega⟩ *
    (if j.val%2=0 then 1-x else x) else f j

/-- Symbolic coordinate expansion, retaining the native coordinate order. -/
def selectorExpandValue {n : Nat} (xs : List aspis_core.field.QM31)
    (count : Nat) (f : Fin n → QM31Exact) : Fin n → QM31Exact :=
  match xs with
  | [] => f
  | x::xs => selectorExpandValue xs (2*count) (selectorSplit f (absQM31 x) count)

/-- Complete iterator expansion on the bounded native caller domain. -/
theorem selector_expand_loop_refines {N : Usize}
    (it : core.slice.iter.Iter aspis_core.field.QM31)
    (a : Array aspis_core.field.QM31 N) (len : Usize)
    (hc : ∀ x ∈ it.slice.val, CanonQM31 x)
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (hn : N.val≤64)
    (hb : len.val*2^(it.slice.val.length-it.i)≤N.val) :
    ∃ out, Selectors.expand_loop0 it a len=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=selectorExpandValue (it.slice.val.drop it.i) len.val
        (fun j => absQM31 (arrayAt a j)) j) := by
  by_cases hi : it.i < it.slice.val.length
  · let x := it.slice.val[it.i]'hi
    obtain ⟨p,hp,cp⟩ := prepared_new_invariant x (hc _ (List.getElem_mem hi))
    have hex : it.slice.val.length-it.i=(it.slice.val.length-(it.i+1))+1 := by omega
    have hb' : (2*len.val)*2^(it.slice.val.length-(it.i+1))≤N.val := by
      rw [hex,pow_succ] at hb
      nlinarith
    have hl : 2*len.val≤N.val := by
      have hpow : 1≤2^(it.slice.val.length-(it.i+1)) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    obtain ⟨a1,h1,c1,e1⟩ := selector_split_refines a p x len cp ca hn hl
    let nextLen := Usize.wrapping_mul len 2#usize
    have en : nextLen.val=2*len.val := by
      have hw : 128 < UScalar.size UScalarTy.Usize := by
        rw [UScalar.size_def]; change 128<2^System.Platform.numBits
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      simp only [nextLen,Usize.wrapping_mul_val_eq,show (2#usize).val=2 from by scalar_tac]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    let it1 : core.slice.iter.Iter aspis_core.field.QM31 := {it with i:=it.i+1}
    obtain ⟨out,ho,co,eo⟩ := selector_expand_loop_refines it1 a1 nextLen hc c1 hn
      (by simpa only [it1,en] using hb')
    refine ⟨out,?_,co,?_⟩
    · have body : Selectors.expand_loop0.body it a len=.ok (.cont (it1,a1,nextLen)) := by
        simp [Selectors.expand_loop0.body,core.slice.iter.IteratorSliceIter.next,
          Slice.len,hi,ite_true,Slice.getElem_Nat_eq,hp,h1,lift,bind_ok,x,it1,nextLen]
      unfold Selectors.expand_loop0
      rw [loop.eq_1]
      simp only [uncurry,body,bind_ok]
      exact ho
    · intro j
      rw [eo,List.drop_eq_getElem_cons hi]
      simp only [selectorExpandValue,en,it1,x]
      have values : (fun j => absQM31 (arrayAt a1 j))=
          selectorSplit (fun j => absQM31 (arrayAt a j)) (absQM31 x) len.val := by
        funext j
        rw [e1]
        unfold selectorSplitValue selectorSplit
        split_ifs <;> rfl
      rw [values]
  · refine ⟨a,?_,ca,?_⟩
    · unfold Selectors.expand_loop0
      rw [loop.eq_1]
      simp [uncurry,Selectors.expand_loop0.body,core.slice.iter.IteratorSliceIter.next,
        Slice.len,hi,ite_false,bind_ok]
    · intro j
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl
termination_by it.slice.val.length-it.i

#print axioms selectorSplit
#print axioms selectorExpandValue
#print axioms selector_expand_loop_refines
end AspisRefine.Semantic
