import Calculations
import Prepare
noncomputable section
namespace V2.ClientProof.Path
open Aeneas Aeneas.Std Result AspisV2Client aspis_statement.poseidon24
open aspis_statement.pool_v1.f5w24_types f5w24_prover.client_wallet
open V2.Funds.BoundedCollision
open Perm (StateCanonical State24 state24OfArray digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Interval (number inc more ended)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

abbrev Nodes := alloc.vec.Vec Words
abbrev Leaf := PairLeafWitness24
abbrev ProofPath := Array Words 20#usize
def pairInput (l r : Words) (b : Bool) :=
  l.val ++ r.val ++ [0#u32,0#u32,if b then 1#u32 else 0#u32,1095962630#u32]
def pairModel (l r : Words) (b : Bool) :=
  digestOfState24 (Perm.permute24 (fun i => wordAt (pairInput l r b) i.val))

theorem pairHash (l r : Words) (b : Bool) :
    ∃ d, pair_leaf_compress_24 l r b = .ok d ∧ DigestCanonical d ∧
      digest24OfArray d = pairModel l r b := by
  obtain ⟨x,ex,run⟩ := pack24 l r
  let pre := l.val ++ r.val ++ [0#u32,0#u32]
  have n : pre.length = 22 := by simp [pre,l.property,r.property]
  have ex' : x.val = pre ++ [0#u32,0#u32] := by
    unfold aspis_core.field.M31.ZERO at ex
    rw [ex]
    simp [pre,List.append_assoc]
  obtain ⟨y,z,hy,hz,ez⟩ := lastTwo x pre 22#usize 23#usize
    (if b then aspis_core.field.M31.ONE else aspis_core.field.M31.ZERO)
    PAIR_LEAF_COMPRESSION_TWEAK ex' (by rw [n]; rfl) (by rw [n]; rfl)
  have data : z.val = pairInput l r b := by
    rw [ez]
    simp only [pre,List.append_assoc,pairInput,aspis_core.field.M31.ONE,aspis_core.field.M31.ZERO,
      PAIR_LEAF_COMPRESSION_TWEAK,List.cons_append,List.nil_append]
  obtain ⟨t,ht,ct,et⟩ := permutation z
  obtain ⟨d,hd,ed,cd⟩ := firstTen_spec t
  refine ⟨d,?_,cd ct,?_⟩
  · rw [run,hy,bind_ok,hz,bind_ok,ht,bind_ok,hd]
  rw [ed,et,pairModel,← data]
  have e : state24OfArray z = fun i => wordAt z.val i.val := by
    funext i
    simp [state24OfArray,wordAt]
  rw [e]

theorem leafHash (x : Leaf) :
    ∃ d, x.leaf_digest = .ok d ∧ DigestCanonical d ∧
      digest24OfArray d = pairModel x.first_commitment x.second_commitment
        (decide (x.second_occupied ≠ 0#u32)) := by
  have eq : core.cmp.PartialEq.ne.trait_default
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x.second_occupied aspis_core.field.M31.ZERO =
      .ok (decide (x.second_occupied ≠ 0#u32)) := by
    unfold core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
    simp [aspis_core.field.M31.ZERO]
    exact ⟨fun e => congrArg UScalar.val e,fun e => UScalar.val_eq_imp _ _ e⟩
  rw [PairLeafWitness24.leaf_digest,eq,bind_ok]
  exact pairHash _ _ _

def leaf (x : Leaf) := (leafHash x).choose
def parent (x y : Words) := (node x y).choose
def zero : Words := Array.repeat 10#usize 0#u32
def get (xs : List Words) (i : Nat) := xs[i]?.getD zero
def combine (xs : List Words) (i : Nat) := parent (get xs (2*i)) (get xs (2*i+1))
def level (xs : List Words) := (List.range (xs.length/2)).map (combine xs)

theorem push (xs : Nodes) (x : Words) (n : xs.val.length ≤ 1048576) :
    ∃ ys, alloc.vec.Vec.push xs x = .ok ys ∧ ys.val = xs.val ++ [x] := by
  have big : 1048576 < Usize.max := by scalar_tac
  unfold alloc.vec.Vec.push
  simp [show xs.val.length + 1 ≤ Usize.max by omega,alloc.vec.Vec.from_val]

theorem leaves (s : Slice Leaf) (size : s.val.length ≤ 1048576) :
    ∃ xs, root_and_path_24_loop0 ⟨0#usize,s.len⟩ s (alloc.vec.Vec.new Words) = .ok xs ∧
      xs.val = s.val.map leaf := by
  let inv := fun n (p : core.ops.range.Range Usize × Nodes) =>
    p.1.«end» = s.len ∧ p.1.start.val+n = s.val.length ∧
    p.2.val = (s.val.take p.1.start.val).map leaf
  unfold root_and_path_24_loop0
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ s.val.length _ ?_
  · rintro n ⟨⟨i,e⟩,xs⟩ ⟨rfl,h,hx⟩
    dsimp only at h hx
    have lt : i.val < s.val.length := by omega
    have read : Slice.index_usize s i = .ok s.val[i.val] := by
      simp [Slice.index_usize,List.getElem?_eq_getElem lt]
    have hl : s.val[i.val].leaf_digest = .ok (leaf s.val[i.val]) := (leafHash _).choose_spec.1
    obtain ⟨ys,hy,ey⟩ := push xs (leaf s.val[i.val]) (by rw [hx,List.length_map,List.length_take]; omega)
    have next := number i s.len lt
    refine ⟨(⟨inc i,s.len⟩,ys),?_,rfl,by dsimp only; omega,?_⟩
    · simp only [root_and_path_24_loop0.body,more i s.len lt,uncurry,bind_ok,read,hl,hy]
    dsimp only
    rw [ey,hx,next,List.take_succ_eq_append_getElem lt,List.map_append]; rfl
  · rintro ⟨⟨i,e⟩,xs⟩ ⟨rfl,h,hx⟩
    dsimp only at h hx
    have eq : i = s.len := UScalar.val_eq_imp _ _ h
    subst i
    refine ⟨xs,?_,?_⟩
    · simp only [root_and_path_24_loop0.body,ended,uncurry,bind_ok]
    rw [hx,List.take_of_length_le (by omega)]
  exact ⟨rfl,by simp,by simp [alloc.vec.Vec.new]⟩

#print axioms leafHash
#print axioms leaves
end V2.ClientProof.Path
