import VectorOps
noncomputable section
namespace V2.ClientProof.Buffer
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (inc number more ended returned Channels Pack reversals)
open V2.ClientProof.Matrix (pick Range plus)
open Domain (both Shape)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option pp.maxSteps 200
-- Slice specifications from prover-refine5/BlockDomainRefine.
theorem slice_update_ok {T : Type} (s : Slice T) (i : Usize) (v : T) (hi : i.val < s.val.length) :
    ∃ s' : Slice T, Slice.update s i v = Result.ok s' ∧ s'.val = s.val.set i.val v := by
  simp [Slice.update, hi]

theorem slice_subslice_ok {T : Type} (s : Slice T) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    ∃ sub : Slice T,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b } =
        Result.ok sub ∧
      sub.val = s.val.slice a.val b.val := by
  simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.length, hab, hb]

theorem slice_subslice_mut_ok {T : Type} (s : Slice T) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    ∃ sub : Slice T, ∃ back : Slice T → Slice T,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b } =
        Result.ok (sub, back) ∧
      sub.val = s.val.slice a.val b.val ∧
      ∀ sub' : Slice T, sub'.val.length = b.val - a.val →
        (back sub').val = s.val.take a.val ++ sub'.val ++ s.val.drop b.val := by
  simp [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Slice.length, hab, hb]
  intro sub' hsub'
  have hle : sub'.val.length ≤ s.val.length - a.val := by omega
  have heq : a.val + sub'.val.length = b.val := by omega
  simp [List.setSlice!, List.append_assoc, hle, heq]

theorem list_length_slice {T : Type} (l : List T) (a b : ℕ)
    (_hab : a ≤ b) (hb : b ≤ l.length) :
    (l.slice a b).length = b - a := by
  simp [List.slice, List.length_take, List.length_drop]; omega


theorem load {T : Type} (s : Slice T) (i : Usize) (lt : i.val < s.val.length) :
    ∃ x, Slice.index_usize s i = .ok x := by
  exact ⟨s.val[i.val],by simp [Slice.index_usize,List.getElem?_eq_getElem lt]⟩

theorem mul {x y : Usize} (h : x.val*y.val ≤ 1024) :
    (Usize.wrapping_mul x y).val = x.val*y.val := by
  have sz : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
  rw [Usize.wrapping_mul_val_eq,Nat.mod_eq_of_lt (by omega)]

structure EqualOn {T : Type} (n : Nat) (P : Nat → Prop) (x y : Slice T) : Prop where
  left : x.val.length = n
  right : y.val.length = n
  agree : ∀ j < n, P j → x.val[j]? = y.val[j]?

variable {T : Type} {x y : Slice T} {n : Nat} {P : Nat → Prop}

theorem identical (h : EqualOn n P x y) (all : ∀ j < n, P j) : x = y := by
  apply (Slice.eq_iff _ _).mpr
  apply List.ext_getElem?
  intro j
  by_cases lt : j < n
  · exact h.agree j lt (all j lt)
  rw [List.getElem?_eq_none (by rw [h.left]; omega),List.getElem?_eq_none (by rw [h.right]; omega)]

abbrev Prefix {T : Type} (n k : Nat) (x y : Slice T) := EqualOn n (· < k) x y

theorem push {i : Usize} (p : Prefix n i.val x y) (hi : i.val < n) (v : T) :
    ∃ u w, Slice.update x i v = .ok u ∧ Slice.update y i v = .ok w ∧ Prefix n (i.val+1) u w := by
  have a : i.val < x.val.length := p.left.symm ▸ hi
  have b : i.val < y.val.length := p.right.symm ▸ hi
  obtain ⟨u,hu,eu⟩ := slice_update_ok x i v a
  obtain ⟨w,hw,ew⟩ := slice_update_ok y i v b
  refine ⟨u,w,hu,hw,by rw [eu,List.length_set,p.left],by rw [ew,List.length_set,p.right],?_⟩
  intro j hj h
  change j < i.val+1 at h
  rw [eu,ew]
  by_cases e : i.val = j
  · subst j; simp [a,b]
  simp [e,p.agree j hj (show j < i.val by omega)]

def Overwrites (n : Nat) (op : Slice T → Result (Slice T)) :=
  ∀ x y : Slice T, x.val.length = n → y.val.length = n →
    ∃ z, op x = .ok z ∧ op y = .ok z ∧ z.val.length = n

abbrev mutablePart (s : Slice T) (a b : Usize) :=
  core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a,b⟩

theorem splice (p : EqualOn n P x y) (a b : Usize) (ab : a.val ≤ b.val) (bn : b.val ≤ n)
    (op : Slice T → Result (Slice T)) (ok : Overwrites (b.val-a.val) op) :
    ∃ u v f g z, mutablePart x a b = .ok (u,f) ∧ mutablePart y a b = .ok (v,g) ∧
      op u = .ok z ∧ op v = .ok z ∧
      EqualOn n (fun j => P j ∨ a.val ≤ j ∧ j < b.val) (f z) (g z) := by
  have bx : b.val ≤ x.val.length := p.left.symm ▸ bn
  have by' : b.val ≤ y.val.length := p.right.symm ▸ bn
  obtain ⟨u,f,hx,ex,fx⟩ := slice_subslice_mut_ok x a b ab bx
  obtain ⟨v,g,hy,ey,gy⟩ := slice_subslice_mut_ok y a b ab by'
  obtain ⟨z,hz,hz',len⟩ := ok u v (by rw [ex,list_length_slice _ _ _ ab bx])
    (by rw [ey,list_length_slice _ _ _ ab by'])
  have lx : (x.val.take a.val).length = a.val := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have ly : (y.val.take a.val).length = a.val := by rw [List.length_take,Nat.min_eq_left (by omega)]
  refine ⟨u,v,f,g,z,hx,hy,hz,hz',?_,?_,?_⟩
  · rw [fx z len,List.length_append,List.length_append,lx,len,List.length_drop,p.left]; omega
  · rw [gy z len,List.length_append,List.length_append,ly,len,List.length_drop,p.right]; omega
  intro j hj h
  rw [fx z len,gy z len,List.append_assoc,List.append_assoc]
  by_cases l : j < a.val
  · rw [List.getElem?_append_left (by rw [lx]; exact l),List.getElem?_append_left (by rw [ly]; exact l)]
    simp [l,p.agree j hj (h.resolve_right (by omega))]
  conv => lhs; rw [List.getElem?_append_right (by rw [lx]; omega),lx]
  conv => rhs; rw [List.getElem?_append_right (by rw [ly]; omega),ly]
  by_cases m : j < b.val
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
    List.getElem?_drop,List.getElem?_drop,show b.val+(j-a.val-z.val.length) = j by omega]
  exact p.agree j hj (h.resolve_right (by omega))

theorem segment {a b : Usize} (p : Prefix n a.val x y) (ab : a.val ≤ b.val) (bn : b.val ≤ n)
    (op : Slice T → Result (Slice T)) (ok : Overwrites (b.val-a.val) op) :
    ∃ u v f g z, mutablePart x a b = .ok (u,f) ∧ mutablePart y a b = .ok (v,g) ∧
      op u = .ok z ∧ op v = .ok z ∧ Prefix n b.val (f z) (g z) := by
  obtain ⟨u,v,f,g,z,h,k,r,s,e⟩ := splice p a b ab bn op ok
  exact ⟨u,v,f,g,z,h,k,r,s,e.left,e.right,fun j hj lt => e.agree j hj (by omega)⟩

end V2.ClientProof.Buffer
