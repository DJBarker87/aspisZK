import Plan13
import Split13
import Interval

noncomputable section
namespace V2.KeysProof.R13.Split
open Aeneas Aeneas.Std Result AspisPlan13
open V2.ClientProof.Interval (inc number more ended)
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

abbrev Notes := Slice (String × U32)
abbrev Indices := alloc.vec.Vec Usize
abbrev Parts := alloc.vec.Vec SplitPart

def part (p : SplitPart) : Part := ⟨⟨p.note_cm,p.note_value.val⟩,p.amount.val⟩

/-- The selected indices address the given sequence of notes. -/
inductive Selection (notes : Notes) (chosen : Indices) : Nat → List Note → Prop
  | nil (j) : Selection notes chosen j []
  | cons {j i cm v ns}
      (pick : chosen.val[j]? = some i)
      (note : Slice.index_usize notes i = .ok (cm,v))
      (rest : Selection notes chosen (j+1) ns) :
      Selection notes chosen j (⟨cm,v.val⟩ :: ns)

private theorem push (v : Parts) (p : SplitPart) (fits : v.val.length < Usize.max) :
    ∃ w : Parts, alloc.vec.Vec.push v p = .ok w ∧ w.val = v.val ++ [p] := by
  unfold alloc.vec.Vec.push
  simp [show v.val.length + 1 ≤ Usize.max from fits,alloc.vec.Vec.from_val]

private theorem narrow (x : U64) (h : x.val < 4294967296) :
    (UScalar.cast .U32 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  scalar_tac

theorem writeParts (notes : Notes) (fee : U32) (k : Usize) (chosen : Indices)
    (rem : U64) (j : Usize) (out : Parts) (ns : List Note) (need : Nat)
    (size : j.val + ns.length = k.val) (len : out.val.length = j.val)
    (access : Selection notes chosen j.val ns)
    (ok : Minimal fee.val need ns) (usable : ∀ n ∈ ns, fee.val < n.value)
    (last : ns ≠ [] → rem.val = need - total fee.val ns.dropLast) :
    ∃ v : Parts, plan_split_loop3 ⟨j,k⟩ notes fee k chosen rem out = .ok v ∧
      v.val.map part = out.val.map part ++ allocate fee.val need ns := by
  induction ns generalizing j out need with
  | nil =>
    have e : j = k := UScalar.val_eq_imp _ _ (by simpa using size)
    subst j
    refine ⟨out,?_,by simp [allocate]⟩
    unfold plan_split_loop3
    rw [loop.eq_1]
    simp only [plan_split_loop3.body, ended, uncurry, bind_ok]
  | cons n ns ih =>
    cases access with
    | @cons _ i cm v _ pick note rest =>
      have u := usable ⟨cm,v.val⟩ (by simp)
      dsimp only at u
      obtain ⟨c,hc,vc,pos⟩ := capacity notes fee i cm v note u
      have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) chosen j =
          .ok i := by simp [alloc.vec.Vec.index_usize,pick]
      simp only [List.length_cons] at size
      have lt : j.val < k.val := by omega
      have ninc := number j k lt
      have maxk : k.val ≤ Usize.max := by scalar_tac
      have fit : out.val.length < Usize.max := by omega
      have small : v.val < 4294967296 := by scalar_tac
      have remEq := last (by simp)
      have sub : room fee.val ⟨cm,v.val⟩ = c.val := by simp only [room]; omega
      unfold plan_split_loop3
      rw [loop.eq_1]
      simp only [plan_split_loop3.body, more j k lt, read, note, lift, bind_ok, uncurry]
      by_cases nil : ns = []
      · subst ns
        have f := ok.1
        simp [total, sub] at f remEq
        have top : Usize.wrapping_add j 1#usize = k :=
          UScalar.val_eq_imp _ _ (by unfold inc at ninc; simp only [List.length_nil] at size; omega)
        obtain ⟨w,hw,d⟩ := push out ⟨cm,v,UScalar.cast .U32 rem⟩ fit
        refine ⟨w, ?_, ?_⟩
        · simp only [inc, top, ↓reduceIte, hw, bind_ok]
          rw [loop.eq_1]
          simp only [ended, uncurry, bind_ok]
        · simp [d, part, allocate, narrow rem (by omega), remEq]
      have top : Usize.wrapping_add j 1#usize ≠ k := by
        intro e
        have ne : 0 < ns.length := List.length_pos_iff.mpr nil
        change inc j = k at e
        rw [e] at ninc
        omega
      obtain ⟨w,hw,d⟩ := push out ⟨cm,v,UScalar.cast .U32 c⟩ fit
      have next : Minimal fee.val (need-c.val) ns := by
        obtain ⟨fits,minimal⟩ := ok
        simp only [total,List.map_cons,List.sum_cons,sub] at fits
        refine ⟨by unfold total; omega, ?_⟩
        intro xs ys eq h
        have a := minimal (⟨cm,v.val⟩::xs) ys (by simp [eq]) h
        simp only [total,List.map_cons,List.sum_cons,sub] at a ⊢
        omega
      have tail : rem.val = need - c.val - total fee.val ns.dropLast := by
        rw [List.dropLast_cons_of_ne_nil nil] at remEq
        simp only [total, List.map_cons, List.sum_cons, sub, Nat.sub_sub] at remEq ⊢
        exact remEq
      rw [← ninc] at rest
      obtain ⟨result,run,e⟩ := ih (inc j) w (need-c.val) (by omega)
        (by simp [d,ninc,len]) rest next (fun a ha => usable a (by simp [ha])) (fun _ => tail)
      refine ⟨result,?_,?_⟩
      · simp only [ite_eq_right top, hc, bind_ok, hw]
        unfold plan_split_loop3 at run
        simp only [plan_split_loop3.body,lift,bind_ok] at run
        exact run
      · simp [e,d,part,allocate,nil,sub,narrow c (by omega)]

#print axioms writeParts
end V2.KeysProof.R13.Split
