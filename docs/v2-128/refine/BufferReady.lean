import BufferPrefix
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

def treeCheck (d : Bool) (s : SolanaDigest) (b : Slice U8) (r t : Block) (x : RowKeys) :=
  if d then merged_tree_pair_f5 sha b x r t s else merged_tree_f5 sha b x r 2#usize s

theorem walk_start (d : Bool) (H : Bytes → Block) (s : SolanaDigest) (b : Slice U8) (r t : Block)
    (x : RowKeys) (p : Fin 21 ≃ Fin 21) (run : treeCheck d s b r t x = Result.ok (.Ok ())) :
    reached d H s b r t x p 0 := by
  obtain ⟨z,init,hz⟩ := new_node
  let buf := Array.repeat 21#usize z
  have tags : Tagged d (buf,buf) := by
    intro i hi
    have e : get21 buf i = z := by
      change (List.replicate 21 z)[i.val]?.getD default = z
      rw [List.getElem?_replicate,ite_eq_left hi]; rfl
    exact ⟨e.symm ▸ hz,fun _ => e.symm ▸ hz⟩
  have it : SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter x =
      Result.ok (keyIter x 0) := rfl
  refine ⟨Array.repeat 21#usize 0#u32,(buf,buf),Array.repeat 32#usize 0#u8,0#usize,[],
    tags,le_rfl,id,rfl,⟨by simp,by simp⟩,?_⟩
  cases d <;> simp only [treeCheck,walk,Bool.false_eq_true,↓reduceIte,merged_tree_f5,
    merged_tree_pair_f5,init,it,bind_ok,buf] at run ⊢ <;> exact run

theorem buffer_ready (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t : Block)
    (x : RowKeys) (p : Fin 21 ≃ Fin 21) (d : Bool)
    (rows : ∀ j, (rowNumber (at21 x j)).val = (p j).val)
    (run : treeCheck d s b r t x = Result.ok (.Ok ())) :
    reached d H s b r t x p 21 := by
  suffices ∀ m ≤ 21, reached d H s b r t x p m from this 21 le_rfl
  intro m hm
  induction m with
  | zero => exact walk_start d H s b r t x p run
  | succ m ih => exact reach_next h s len r t hm (rows _) (ih (by omega))

theorem both_buffers (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t u : Block) (q : Keys) :
    ∃ x y, ∃ p : Fin 21 ≃ Fin 21,
      merged_keys_f5 q = Result.ok x ∧ merged_merkle_f5_loop (openRange 0#usize) x = Result.ok y ∧
      (∀ j, (rowIndex (at21 x j)).val = (at21 q (p j)).val ∧
        (rowIndex (at21 y j)).val = (at21 q (p j)).val/4) ∧
      (merged_tree_pair_f5 sha b x r t s = Result.ok (.Ok ()) → reached true H s b r t x p 21) ∧
      (merged_tree_f5 sha b y u 2#usize s = Result.ok (.Ok ()) → reached false H s b u u y p 21) := by
  obtain ⟨x,y,p,ex,ey,ok⟩ := opening_permutation q
  exact ⟨x,y,p,ex,ey,fun j => ⟨(ok j).1.1,(ok j).2.1⟩,
    buffer_ready H h s b len r t x p true (fun j => (ok j).1.2),
    buffer_ready H h s b len u u y p false (fun j => (ok j).2.2)⟩

#print axioms walk_start
#print axioms buffer_ready
#print axioms both_buffers
end
end V2.Refine
