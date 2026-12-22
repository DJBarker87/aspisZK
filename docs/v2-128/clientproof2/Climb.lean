import Parents
noncomputable section
namespace V2.ClientProof.Path
open Aeneas Aeneas.Std Result AspisV2Client aspis_statement.poseidon24
open f5w24_prover.client_wallet
open V2.ClientProof.Interval (number inc more ended)
open Funds5P.InitState (array_index_usize_eq)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def sibling (xs : List Words) (i : Nat) (j : Usize) :=
  let k := (j ^^^ 1#usize).val
  if k < xs.length then get xs k else empty i

def up (xs : List Words) (i : Nat) :=
  if xs.length = 0 then [empty (i+1)] else level (pad xs i)

def climb : Nat → Nat → List Words → List Words → Usize → List Words × List Words
  | 0,_,xs,path,_ => (xs,path)
  | n+1,i,xs,path,j =>
    climb n (i+1) (up xs i) (path.set i (sibling xs i j)) (Usize.wrapping_shr j 1#u32)

theorem count (xs : List Words) (i : Nat) :
    (up xs i).length = max 1 ((xs.length+1)/2) := by
  unfold up level pad
  split
  · simp only [List.length_singleton]; omega
  rw [List.length_map,List.length_range]
  split
  · rw [List.length_append,List.length_singleton]; omega
  omega

private theorem fromSpec {α : Type} {x : Result α} {P : α → Prop} (h : WP.spec x P) :
    ∃ v, x = .ok v ∧ P v := by
  cases x with
  | div => simp at h
  | vis => simp at h
  | ret v => exact ⟨v,rfl,(WP.spec_ok _).mp h⟩

theorem nextLevel (i : Usize) (hi : i.val < 20) (xs : Nodes) (size : xs.val.length ≤ 1048576)
    (p : ProofPath) (j : Usize) :
    ∃ ys, root_and_path_24_loop1.body ⟨i,20#usize⟩ xs p j =
      .ok (.cont (⟨inc i,20#usize⟩,ys,p.set i (sibling xs.val i.val j),Usize.wrapping_shr j 1#u32)) ∧
      ys.val = up xs.val i.val := by
  let k := j ^^^ 1#usize
  have take : (if k < xs.len then
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Words) xs k
    else Array.index_usize PAIR_EMPTY_ROOTS_24 i) = .ok (sibling xs.val i.val j) := by
    unfold sibling
    change _ = Result.ok (if k.val < xs.val.length then get xs.val k.val else empty i.val)
    have eq : k < xs.len ↔ k.val < xs.val.length := by rw [UScalar.lt_equiv,alloc.vec.Vec.len_val]
    simp only [eq]
    split
    · exact read _ _ (by assumption)
    exact readEmpty i (by omega)
  have lt : i.val < p.val.length := by rw [p.property]; exact hi
  have old : Array.index_usize p i = .ok p.val[i.val] :=
    array_index_usize_eq _ _ _ (List.getElem?_eq_getElem lt)
  have ne : xs.is_empty = .ok (decide (xs.val.length = 0)) := by
    unfold alloc.vec.Vec.is_empty; rfl
  have next := number i 20#usize hi
  have n : xs.len.val = xs.val.length := alloc.vec.Vec.len_val _
  unfold k at take
  simp only [root_and_path_24_loop1.body,more i 20#usize hi,uncurry,lift,bind_ok,take,
    Array.index_mut_usize,old,bind_tc_ok,ne,decide_eq_true_eq]
  by_cases z : xs.val.length = 0
  · obtain ⟨ys,hy,ey⟩ := push xs (empty (inc i).val) size
    have v := readEmpty (inc i) (by omega)
    unfold inc at v hy
    refine ⟨ys,?_,?_⟩
    · rw [ite_eq_left z,v,bind_ok,hy,bind_ok]
    rw [ey,up,ite_eq_left z,next,List.length_eq_zero_iff.mp z,List.nil_append]
  obtain ⟨r,hr,er⟩ := fromSpec (UScalar.rem_spec xs.len (y := 2#usize) (by decide))
  rw [n,UScalar.ofNatCore_val_eq] at er
  obtain ⟨u,hu,eu,su⟩ := padded xs i hi size r er
  obtain ⟨q,hq,eq⟩ := UScalar.div_spec u.len (y := 2#usize) (by decide)
  rw [alloc.vec.Vec.len_val,UScalar.ofNatCore_val_eq] at eq
  obtain ⟨ys,hy,ey⟩ := parents u q su eq
  refine ⟨ys,?_,?_⟩
  · rw [ite_eq_right z,hr,bind_ok,hu,bind_ok,hq,bind_ok,hy,bind_ok]
  rw [ey,eu,up,ite_eq_right z]

theorem ascend (n : Nat) (i : Usize) (e : i.val+n = 20) (xs : Nodes)
    (size : xs.val.length ≤ 2^n) (live : 0 < n ∨ 0 < xs.val.length)
    (p : ProofPath) (j : Usize) :
    ∃ ys path, root_and_path_24_loop1 ⟨i,20#usize⟩ xs p j = .ok (ys,path) ∧
      ys.val.length = 1 ∧ (ys.val,path.val) = climb n i.val xs.val p.val j := by
  induction n generalizing i xs p j with
  | zero =>
    have same := UScalar.val_eq_imp i 20#usize e
    subst i
    refine ⟨xs,p,?_,by rw [pow_zero] at size; omega,rfl⟩
    unfold root_and_path_24_loop1
    rw [loop.eq_1]
    simp only [root_and_path_24_loop1.body,ended,uncurry,bind_ok]
  | succ n ih =>
    have lt : i.val < 20 := by omega
    have bound : xs.val.length ≤ 1048576 :=
      size.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ 20 by omega))
    obtain ⟨ys,hy,ey⟩ := nextLevel i lt xs bound p j
    have eq : ys.val.length = max 1 ((xs.val.length+1)/2) := by rw [ey,count]
    have next := number i 20#usize lt
    have bound' : ys.val.length ≤ 2^n := by
      rw [pow_succ] at size
      have : 0 < (2:Nat)^n := by positivity
      omega
    obtain ⟨zs,q,hz,sz,ez⟩ := ih (inc i) (by omega) ys bound' (by omega)
      (p.set i (sibling xs.val i.val j)) (Usize.wrapping_shr j 1#u32)
    refine ⟨zs,q,?_,sz,?_⟩
    · unfold root_and_path_24_loop1
      rw [loop.eq_1]
      simp only [hy,bind_ok]
      exact hz
    rw [ez,next,ey,Array.set_val_eq,climb]

def model (s : Slice Leaf) (j : Usize) :=
  climb 20 0 (s.val.map leaf) (List.replicate 20 (empty 0)) j

theorem rootPath (s : Slice Leaf) (j : Usize) (size : s.val.length ≤ 1048576) :
    ∃ root path, root_and_path_24 s j = .ok (root,path) ∧
      model s j = ([root],path.val) := by
  obtain ⟨xs,hx,ex⟩ := leaves s size
  let p := Array.repeat 20#usize (empty 0)
  obtain ⟨ys,path,hy,sz,ey⟩ := ascend 20 0#usize rfl xs
    (by rw [ex,List.length_map]; exact size) (.inl (by decide)) p j
  have ht := read ys 0#usize (by rw [sz]; decide)
  refine ⟨get ys.val 0,path,?_,?_⟩
  · unfold p at hy
    simp only [root_and_path_24,hx,bind_ok,readEmpty 0#usize (by decide),UScalar.ofNatCore_val_eq,hy,uncurry,ht]
  have hp : p.val = List.replicate 20 (empty 0) := by simp [p,Array.repeat,Array.from_val]
  rw [ex,hp,UScalar.ofNatCore_val_eq] at ey
  rw [model,← ey]
  obtain ⟨a,h⟩ := List.length_eq_one_iff.mp sz
  rw [h]; rfl

#print axioms rootPath
end V2.ClientProof.Path
