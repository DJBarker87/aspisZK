import SplitInput
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.poseidon24
open V2.Funds.BoundedCollision
open Perm (StateCanonical state24OfArray digest24OfArray DigestCanonical digestOfState24)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem appendClean {xs ys : List U32} (l : Clean xs) (r : Clean ys) : Clean (xs ++ ys) :=
  fun x h => (List.mem_append.mp h).elim (l x) (r x)

theorem merge (s : State) (a : Rate) (l : Words) (tail : List U32)
    (hs : s.val = zeros ++ tail) (ha : a.val = l.val ++ List.replicate 4 (0#u32)) :
    absorb (state24OfArray s) a.val 0 14 = fun i => wordAt (l.val ++ tail) i.val := by
  funext i
  have n : l.val.length = 10 := l.property
  have eq : state24OfArray s i = wordAt s.val i.val := by simp [state24OfArray,wordAt]
  simp only [absorb,eq,hs,ha,Nat.zero_add,wordAt]
  by_cases h : i.val < 10
  · have hi : i.val < zeros.length := by simpa [zeros] using h
    rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
    simp only [List.getElem?_append_left (l₁ := l.val) (by omega : i.val < l.val.length),
      Option.getD_some,zeros,
      List.getElem_replicate,show i.val < 14 by omega,ite_true,UScalar.ofNatCore_val_eq,
      Nat.cast_zero,zero_add]
  have hi : zeros.length ≤ i.val := by simp only [zeros,List.length_replicate]; omega
  rw [List.getElem?_append_right hi]
  simp only [List.getElem?_append_right (l₁ := l.val) (by omega : l.val.length ≤ i.val),
    zeros,List.length_replicate,n]
  split
  · have small : i.val - 10 < (List.replicate 4 (0#u32)).length := by rw [List.length_replicate]; omega
    rw [List.getElem?_eq_getElem small,List.getElem_replicate,Option.getD_some,
      UScalar.ofNatCore_val_eq,Nat.cast_zero,add_zero]
  rfl

theorem finishHash (t : CTrace) (k : Usize) (s : State) (a : Rate) (l : Words) (tail : List U32)
    (ht : Good t) (hk : k.val < 57) (hl : Clean l.val) (hc : Clean tail)
    (hs : s.val = zeros ++ tail) (ha : a.val = l.val ++ List.replicate 4 (0#u32)) :
    ∃ d u, finishBlock t k s a = .ok (d,u) ∧ Good u ∧ DigestCanonical d ∧
      digest24OfArray d = digestOfState24 (Perm.permute24 (fun i => wordAt (l.val ++ tail) i.val)) := by
  have cs : Clean s.val := by rw [hs]; exact appendClean (by simp [Clean,zeros,P24]) hc
  have ca : Clean a.val := by rw [ha]; exact appendClean hl (by simp [Clean,P24])
  obtain ⟨v,u,e,g,c,f⟩ := block t k s a ht hk (fun _ => cs _ (List.getElem_mem _)) ca
  obtain ⟨d,hd,ed,cd⟩ := firstTen_spec v
  refine ⟨d,u,by simp only [finishBlock,e,bind_ok,uncurry,hd],g,cd c,?_⟩
  rw [ed,f,merge s a l tail hs ha]

theorem leaf (t : CTrace) (k : Usize) (l r : Words) (b : Bool)
    (ht : Good t) (hk : k.val < 57) (hl : Clean l.val) (hr : Clean r.val) :
    ∃ d u, write_pair_leaf_24 t k l r b = .ok (d,u) ∧ Good u ∧ DigestCanonical d ∧
      digest24OfArray d = Path.pairModel l r b := by
  obtain ⟨s,a,es,ea,_,e⟩ := splitInput l r t k
  let pre := zeros ++ r.val ++ [0#u32,0#u32]
  have n : pre.length = 22 := by simp [pre,zeros,r.property]
  have data : s.val = pre ++ [0#u32,0#u32] := by
    rw [es]; simp [pre,List.append_assoc,List.replicate]
  obtain ⟨_,w,h1,h2,ew⟩ := lastTwo s pre 22#usize 23#usize
    (if b then aspis_core.field.M31.ONE else aspis_core.field.M31.ZERO)
    PAIR_LEAF_COMPRESSION_TWEAK data (by rw [n]; rfl) (by rw [n]; rfl)
  let tail := r.val ++ [0#u32,0#u32,if b then 1#u32 else 0#u32,1095962630#u32]
  have c : Clean tail := appendClean hr (by cases b <;> simp [Clean,P24])
  have enc : w.val = zeros ++ tail := by
    rw [ew]; simp [pre,tail,PAIR_LEAF_COMPRESSION_TWEAK,aspis_core.field.M31.ONE,aspis_core.field.M31.ZERO]
  simp only [e,h1,h2,bind_ok]
  simpa only [Path.pairModel,Path.pairInput,List.append_assoc,tail] using
    finishHash t k w a l tail ht hk hl c enc ea

theorem nodeState (l r : Words) :
    digestOfState24 (Perm.permute24 (fun i =>
      wordAt (l.val ++ (r.val ++ [0#u32,0#u32,0#u32,1095962629#u32])) i.val)) =
      Perm.nodeCompress (digest24OfArray l) (digest24OfArray r) := by
  unfold Perm.nodeCompress
  congr 2
  funext i
  have m : l.val.length = 10 := l.property
  have n : r.val.length = 10 := r.property
  unfold wordAt
  split
  · next h =>
      have lt : i.val < l.val.length := by omega
      rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
      rfl
  rw [List.getElem?_append_right (by omega),m]
  split
  · next h =>
      have lt : i.val - 10 < r.val.length := by omega
      rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
      rfl
  rw [List.getElem?_append_right (by omega),n]
  have high := i.isLt
  have low : 20 ≤ i.val := by omega
  interval_cases e : i.val <;> simp

theorem nodeWrite (t : CTrace) (k : Usize) (l r : Words)
    (ht : Good t) (hk : k.val < 57) (hl : Clean l.val) (hr : Clean r.val) :
    ∃ d u, write_node_24 t k l r = .ok (d,u) ∧ Good u ∧ DigestCanonical d ∧
      digest24OfArray d = Perm.nodeCompress (digest24OfArray l) (digest24OfArray r) := by
  obtain ⟨s,a,es,ea,e,_⟩ := splitInput l r t k
  let pre := zeros ++ r.val ++ [0#u32,0#u32,0#u32]
  have n : pre.length = 23 := by simp [pre,zeros,r.property]
  have data : s.val = pre ++ [0#u32] := by rw [es]; simp [pre,List.replicate]
  have upd : ∃ w, Array.update s 23#usize aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK =
      .ok w ∧ w.val = s.val.set 23 (1095962629#u32) := by
    simp [Array.update,s.property,Array.from_val,aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK]
  obtain ⟨w,hw,ew⟩ := upd
  let tail := r.val ++ [0#u32,0#u32,0#u32,1095962629#u32]
  have c : Clean tail := appendClean hr (by simp [Clean,P24])
  have enc : w.val = zeros ++ tail := by
    rw [ew,data,← n,List.set_append_right _ _ (le_refl pre.length)]
    simp [pre,tail]
  rw [e,hw,bind_ok,← nodeState]
  exact finishHash t k w a l tail ht hk hl c enc ea

#print axioms leaf
#print axioms nodeWrite
end V2.ClientProof.Matrix
