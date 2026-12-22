import ClientReduce
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels speed_kernels.sha256_fast
open V2.ClientProof.Decoding (count put)
open V2.Prover8.Encoding (slice_subslice_mut_ok list_length_slice)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem levels (hash : Total) (a : Hashes) (k : Usize) :
    ∃ b, reduce_subtree_root_fast_loop ⟨0#usize,k⟩ a 2#usize a.len = .ok b ∧
      b.val.length = a.val.length := by
  suffices ∃ v : Hashes × Usize,
      reduce_subtree_root_fast_loop ⟨0#usize,k⟩ a 2#usize a.len = .ok v.1 ∧
        v.1.val.length = a.val.length ∧ v.2.val ≤ a.val.length by
    obtain ⟨v,h,l,_⟩ := this
    exact ⟨_,h,l⟩
  apply count k (fun _ v => v.1.val.length = a.val.length ∧ v.2.val ≤ a.val.length) Prod.fst
    (fun (r,b,n) => reduce_subtree_root_fast_loop.body 2#usize r b n) (a,a.len) ⟨rfl,le_rfl⟩
  · rintro i hi ⟨b,n⟩ ⟨len,small⟩
    change b.val.length = a.val.length at len
    change n.val ≤ a.val.length at small
    obtain ⟨q,hq,eq⟩ := UScalar.div_spec n (y := 2#usize) (by decide)
    change q.val = n.val / 2 at eq
    obtain ⟨v,hv,lv⟩ := binary hash b q (by omega)
    simp only [reduce_subtree_root_fast_loop.body,more i k hi,uncurry,bind_ok,ite_true,hq,hv]
    exact ⟨(v,q),rfl,lv.trans len,show q.val ≤ a.val.length by omega⟩
  · rintro ⟨b,t⟩
    simp only [reduce_subtree_root_fast_loop.body,ended,bind_ok,uncurry]

theorem reduced (hash : Total) (a : Hashes) (pos : 0 < a.val.length) :
    ∃ root b, reduce_subtree_root Host.Insts.Aspis_coreDigestDigest32 () a true = .ok (root,b) ∧
      b.val.length = a.val.length := by
  obtain ⟨b,h,l⟩ := levels hash a KEEP_LEVEL
  have lt : (0#usize).val < b.val.length := l.symm ▸ pos
  refine ⟨b.val[(0#usize).val]'lt,b,?_,l⟩
  have get : Slice.index_usize b 0#usize = .ok (b.val[(0#usize).val]'lt) := by
    change 0 < b.val.length at lt
    simp [Slice.index_usize,List.getElem?_eq_getElem lt]
  simp only [reduce_subtree_root,ite_true,reduce_subtree_root_fast,TREE_ARITY_LOCAL,h,
    bind_ok,get]
#print axioms reduced
end V2.ClientProof.Interval
