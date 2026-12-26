import Prepare
import Output

namespace V2.ClientProof.Forest
open Aeneas Aeneas.Std Result AspisV2Client aspis_statement.pool_v1.f5w24_types
open f5w24_prover.client_wallet aspis_statement.poseidon24
open V2.Funds5P.InitState (array_index_usize_eq)
open V2.ClientProof.Interval (number inc returned)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem eqWords (a b : Words) :
    core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a = b)) := by
  have h := compareRoots a b
  unfold core.array.equality.PartialEqArray.ne at h
  obtain ⟨v,hv,neg⟩ := returned h
  rw [hv]
  cases v <;> by_cases eq : a = b <;> simp_all

theorem owner (nk expected actual : Words) (h : derive_owner_key_24 nk = .ok actual) :
    owner_matches nk expected = .ok (decide (actual = expected)) := by
  rw [owner_matches,h,bind_ok,eqWords]

theorem live (tree : IncrementalMerkleTree24) (leaves : Slice PairLeafWitness24)
    (root : Words) (path : Array Words 20#usize)
    (h : root_and_path_24 leaves 0#usize = .ok (root,path)) :
    live_matches tree leaves = .ok (decide (tree.root = root ∧
      tree.next_leaf_index = UScalar.cast .U64 leaves.len)) := by
  by_cases eq : tree.root = root <;>
    simp [live_matches,h,uncurry,eqWords,eq,lift]

theorem route (nk salt nf : Words) (m : U32)
    (h : derive_nullifier_24 nk salt = .ok nf) (ok : clean nf) (head : nf.val[0]? = some m) :
    output nk salt = .ok (.Ok (nf,lane m)) := by
  simp only [output,h,bind_ok,routing nf m ok head,core.result.Result.Insts.CoreOpsTry.branch]

abbrev Hit := Option (Usize × Usize × Bool)

def seek (cm : Words) (l : Usize) : List PairLeafWitness24 → Usize → Hit
  | [],_ => none
  | x::xs,i =>
    if x.first_commitment = cm then some (l,i,false)
    else if x.second_commitment = cm then some (l,i,true)
    else seek cm l xs (inc i)

def search (cm : Words) : List Lane → Usize → Hit
  | [],_ => none
  | v::vs,l => match seek cm l v.val 0#usize with
    | some hit => some hit
    | none => search cm vs (inc l)

private theorem found (t : Tree) (cm : Words) (l i : Usize) (v : Lane)
    (hv : t.val[l.val]? = some v) (hit : Usize × Usize × Bool) :
    find_input_loop0_loop0 t cm (some hit) l i = .ok (some hit) := by
  unfold find_input_loop0_loop0
  rw [loop.eq_1]
  simp [find_input_loop0_loop0.body,array_index_usize_eq t _ v hv,core.option.Option.is_none]

private theorem inner (t : Tree) (cm : Words) (l : Usize) (v : Lane)
    (hv : t.val[l.val]? = some v) (xs : List PairLeafWitness24) (i : Usize)
    (suffix : v.val.drop i.val = xs) :
    find_input_loop0_loop0 t cm none l i = .ok (seek cm l xs i) := by
  have len : v.len.val = v.val.length := alloc.vec.Vec.len_val v
  induction xs generalizing i with
  | nil =>
    have neg : ¬i < v.len := Nat.not_lt.mpr (by rw [len]; exact List.drop_eq_nil_iff.mp suffix)
    unfold find_input_loop0_loop0
    rw [loop.eq_1]
    simp only [find_input_loop0_loop0.body,array_index_usize_eq t _ v hv,bind_ok,neg,ite_false,seek]
  | cons x xs ih =>
    have index : v.val[i.val]? = some x := by
      simpa using congrArg List.head? suffix
    have lt : i.val < v.len.val := by
      rw [len]
      exact List.getElem?_eq_some_iff.mp index |>.choose
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PairLeafWitness24) v i =
        .ok x := by simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,index]
    have next : v.val.drop (inc i).val = xs := by
      rw [number i v.len lt,← List.drop_drop,suffix]
      rfl
    unfold find_input_loop0_loop0
    rw [loop.eq_1]
    dsimp only
    rw [find_input_loop0_loop0.body]
    have yes : i < v.len := lt
    by_cases f : x.first_commitment = cm
    · simp only [array_index_usize_eq t _ v hv,bind_ok,yes,Option.isNone_none,
        core.option.Option.is_none,ite_true,idx,eqWords,f,decide_true,lift,seek]
      exact found t cm l (inc i) v hv _
    by_cases s : x.second_commitment = cm
    · simp only [array_index_usize_eq t _ v hv,bind_ok,yes,Option.isNone_none,
        core.option.Option.is_none,ite_true,idx,eqWords,f,s,decide_true,decide_false,lift,seek,
        Bool.false_eq_true,ite_false]
      exact found t cm l (inc i) v hv _
    simp only [array_index_usize_eq t _ v hv,bind_ok,yes,Option.isNone_none,
      core.option.Option.is_none,ite_true,idx,eqWords,f,s,decide_false,lift,seek,
      Bool.false_eq_true,ite_false]
    exact ih _ next

private theorem outer (t : Tree) (cm : Words) (xs : List Lane) (l : Usize)
    (suffix : t.val.drop l.val = xs) :
    find_input_loop0 t cm none l = .ok (search cm xs l) := by
  have len : t.val.length = 8 := t.property
  induction xs generalizing l with
  | nil =>
    have neg : ¬l < 8#usize := Nat.not_lt.mpr (by
      change 8 ≤ l.val
      rw [← len]
      exact List.drop_eq_nil_iff.mp suffix)
    unfold find_input_loop0
    rw [loop.eq_1]
    simp only [find_input_loop0.body,bind_ok,neg,ite_false,search]
  | cons v vs ih =>
    have hv : t.val[l.val]? = some v := by simpa using congrArg List.head? suffix
    have lt : l.val < 8 := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hv).choose
    have next : t.val.drop (inc l).val = vs := by
      rw [number l 8#usize lt,← List.drop_drop,suffix]
      rfl
    unfold find_input_loop0
    rw [loop.eq_1]
    dsimp only
    rw [find_input_loop0.body]
    simp only [ite_eq_left (show l < 8#usize from lt),core.option.Option.is_none,
      Option.isNone_none,ite_true,inner t cm l v hv v.val 0#usize rfl,bind_ok,lift,search]
    cases foundAt : seek cm l v.val 0#usize with
    | none => exact ih _ next
    | some hit =>
      change find_input_loop0 t cm (some hit) (inc l) = .ok (some hit)
      unfold find_input_loop0
      rw [loop.eq_1]
      simp [find_input_loop0.body,core.option.Option.is_none]

theorem locate_first (t : Tree) (owner cm salt : Words) (value asset : U32)
    (hc : note_commitment_24 owner value asset salt = .ok cm) :
    locate t owner value asset salt = .ok (search cm t.val 0#usize) := by
  rw [locate,hc,bind_ok]
  exact outer t cm _ _ rfl

#print axioms locate_first
#print axioms owner
#print axioms live
#print axioms route
end V2.ClientProof.Forest
