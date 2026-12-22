import UpperPath
import Search
noncomputable section
namespace V2.ClientProof.Path
open Aeneas Aeneas.Std Result AspisV2Client aspis_statement.poseidon24
open f5w24_prover.client_wallet aspis_statement.pool_v1.f5w24_types
open Forest (Lane Tree Roots)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def rootOf (v : Lane) := get (model v.deref 0#usize).1 0
def rootsOf (t : Tree) : Roots := Array.from (t.val.map rootOf) (by rw [List.length_map,t.property])
def bounded (t : Tree) := ∀ v ∈ t.val, v.val.length ≤ 1048576
def globalOf (t : Tree) := combine (level (level (rootsOf t).val)) 0

theorem sameRoot (n i : Nat) (xs p q : List Words) (j k : Usize) :
    (climb n i xs p j).1 = (climb n i xs q k).1 := by
  induction n generalizing i xs p q j k with
  | zero => rfl
  | succ n ih =>
    rw [climb,climb]
    exact ih _ _ _ _ _ _

theorem laneRoot (v : Lane) (j : Usize) (size : v.val.length ≤ 1048576) :
    ∃ p, root_and_path_24 v.deref j = .ok (rootOf v,p) ∧
      model v.deref j = ([rootOf v],p.val) := by
  obtain ⟨r,p,h,e⟩ := rootPath v.deref j (by simpa [alloc.vec.Vec.deref] using size)
  have eq : (model v.deref 0#usize).1 = (model v.deref j).1 := sameRoot _ _ _ _ _ _ _
  have f : rootOf v = r := by rw [rootOf,eq,e]; rfl
  rw [f]
  exact ⟨p,h,e⟩

theorem allRoots (t : Tree) (h : bounded t) : Forest.computed t (rootsOf t) := by
  intro j hj
  have lt : j < t.val.length := by rw [t.property]; exact hj
  let v := t.val[j]
  obtain ⟨r,p,e,f⟩ := rootPath v.deref 0#usize (by simpa [alloc.vec.Vec.deref] using h v (List.getElem_mem lt))
  refine ⟨v,r,p,List.getElem?_eq_getElem lt,e,?_⟩
  have g : rootOf v = r := by rw [rootOf,f]; rfl
  simp only [rootsOf,Array.from_val,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some]
  exact congrArg some g

theorem preparePath (t : Tree) (ck : PairForestCheckpoint24) (seq : U64)
    (i j : Usize) (second : Bool) (nk : Words) (val : U32) (salt : Words)
    (pool domain : Array U8 32#usize) (live : PairForestLaneState24) (h : bounded t)
    (v : Lane) (hv : t.val[i.val]? = some v)
    (note : PairLeafWitness24) (hl : v.val[j.val]? = some note) :
    ∃ mem : ProofPath, ∃ top : Group 3#usize,
      (model v.deref j).2 = mem.val ∧
      top.val = [get (rootsOf t).val (i.val ^^^ 1),get (level (rootsOf t).val) ((i.val/2) ^^^ 1),
        get (level (level (rootsOf t).val)) ((i.val/4) ^^^ 1)] ∧
      prepare_24 t ck seq i j second nk val salt pool domain live =
        if ck.global_root = globalOf t ∧ ck.sequence = seq then
          .ok (.Ok (⟨nk,val,salt,note,second,mem,UScalar.cast .U32 j,UScalar.cast .U8 i,top⟩,
            ⟨pool,domain,live.tree.next_leaf_index,live.tree.next_leaf_index,
              live.tree.root,live.tree.frontier⟩))
        else .ok (.Err ()) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hv
  have mem : v ∈ t.val := eq ▸ List.getElem_mem lt
  obtain ⟨p,hp,ep⟩ := laneRoot v j (h v mem)
  obtain ⟨u,hu,eu⟩ := upper (rootsOf t) i (by rw [t.property] at lt; exact lt)
  exact ⟨p,u,congrArg Prod.snd ep,eu,
    Forest.prepare t (rootsOf t) ck seq i j second nk val salt pool domain live (allRoots t h)
      (globalOf t) (globalRoot _) v hv note hl (rootOf v) p u hp hu⟩

theorem route (k s : Words) (hk : Clean k.val) (hs : Clean s.val) :
    ∃ d m, output k s = .ok (.Ok (d,Forest.lane m)) ∧ d.val[0]? = some m ∧
      Perm.DigestCanonical d ∧ Perm.digest24OfArray d = Perm.digestOfState24 (nf k s) := by
  obtain ⟨t,ht,ct,et⟩ := nullifierState k s hk hs
  obtain ⟨d,hd,ed,cd⟩ := firstTen_spec t
  have eq : derive_nullifier_24 k s = .ok d := by
    rw [derive_nullifier_24,ht,bind_ok]
    exact hd
  have clean : Forest.clean d := by
    intro j _ m h
    exact cleanOfCanonical d (cd ct) m (List.mem_of_getElem? h)
  have first : 0 < d.val.length := by rw [d.property]; decide
  have head := List.getElem?_eq_getElem first
  exact ⟨d,_,Forest.route k s d _ eq clean head,head,cd ct,by rw [ed,et]⟩

#print axioms allRoots
#print axioms preparePath
#print axioms route
end V2.ClientProof.Path
