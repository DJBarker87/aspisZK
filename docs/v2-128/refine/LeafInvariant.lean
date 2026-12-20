import LeafTransition
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
variable {d : Bool} {H : Bytes → Block} {b : Slice U8} {keys : RowKeys}
    {p : Fin 21 ≃ Fin 21} {m : ℕ} {xs : List Cell}

def recordedPrefix (d : Bool) (H : Bytes → Block) (s : SolanaDigest) (b : Slice U8) (r t : Block)
    (keys : RowKeys) (p : Fin 21 ≃ Fin 21) (m : ℕ) (ks : List Bytes) :=
  ∃ ix buf tmp n xs post, ks = leafRequests d b p m ++ post ∧ Tagged d buf ∧ n.val ≤ m ∧ (0 < m → 0 < n.val) ∧
    Span d ix buf n 0#usize xs ∧ LeafPrefix d H b keys p m xs ∧
    Returns H (leafWalk d s b r t (keyIter keys m) ix buf tmp n) (.Ok ()) post

theorem record_next (h : SHA H) (s : SolanaDigest) (len : 32440 ≤ b.val.length)
    (r t : Block) (lt : m < 21) (hj : (rowNumber (at21 keys ⟨m,lt⟩)).val = (p ⟨m,lt⟩).val)
    {ks} (start : recordedPrefix d H s b r t keys p m ks) : recordedPrefix d H s b r t keys p (m+1) ks := by
  obtain ⟨ix,buf,tmp,n,l,post,rfl,tags,le,pos,span,pre,run⟩ := start
  have hn : n.val < 21 := by omega
  let j : Fin 21 := ⟨m,lt⟩
  let k := at21 keys j
  have next := key_next keys j
  have add (rest : List Bytes) (eq : post = calls d (leafA d b (p j)) (leafB b (p j)) ++ rest) :
      leafRequests d b p m ++ post = leafRequests d b p (m+1) ++ rest := by
    have e : (List.finRange 21)[m]? = some j := by
      simp [List.getElem?_eq_getElem (show m < (List.finRange 21).length by simpa),j]
    cases d <;> simp [leafRequests,List.take_add_one,e,eq,calls]
  by_cases same : 0 < n.val ∧ get21 ix (predIx n) = rowIndex k
  · obtain ⟨x,mem,eq,cell⟩ := last_span span same.1
    obtain ⟨hit,v,rest,eq',more⟩ := exact_same h d s b len r t _ _ _ next _ hj ix buf tmp n
      same.1 hn.le same.2 x cell run
    exact ⟨ix,buf,v,n,l,rest,add rest eq',tags,by omega,fun _ => same.1,span,
      cover_one pre lt x (eq.symm.trans same.2) hit l (by simp) mem (fun y hy => Or.inl hy),more⟩
  · let a := H (leafA d b (p j))
    let c := H (leafB b (p j))
    let x : Cell := ⟨rowIndex k,value a,value c⟩
    obtain ⟨rest,eq',more⟩ := exact_new h d s b len r t _ _ _ next _ hj ix buf tmp n hn
      (fun hp e => same ⟨hp,e⟩) run
    have en := opening_inc n hn
    refine ⟨_,_,_,_,_,rest,add rest eq',store_tag tags n hn a c,by omega,fun _ => by omega,
      append_span tags span hn (rowIndex k) a c,?_,more⟩
    exact cover_one pre lt x rfl ⟨rfl,fun _ => rfl⟩ (l++[x]) (by simp) (by simp) (by simp)

theorem record_start (d : Bool) (H : Bytes → Block) (s : SolanaDigest) (b : Slice U8) (r t : Block)
    (x : RowKeys) (p : Fin 21 ≃ Fin 21) {ks} (run : Returns H (treePlan d s b r t x) (.Ok ()) ks) :
    recordedPrefix d H s b r t x p 0 ks := by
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
  refine ⟨Array.repeat 21#usize 0#u32,(buf,buf),Array.repeat 32#usize 0#u8,0#usize,[],ks,rfl,
    tags,le_rfl,id,rfl,⟨by simp,by simp⟩,?_⟩
  cases d <;> simp only [treePlan,leafWalk,Bool.false_eq_true,↓reduceIte,Observed.merged_tree_f5,
    Observed.merged_tree_pair_f5,init,it,returns_ok,buf] at run ⊢ <;> exact run

theorem record_buffer (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t : Block)
    (x : RowKeys) (p : Fin 21 ≃ Fin 21) (d : Bool)
    (rows : ∀ j, (rowNumber (at21 x j)).val = (p j).val)
    {ks} (run : Returns H (treePlan d s b r t x) (.Ok ()) ks) :
    recordedPrefix d H s b r t x p 21 ks := by
  suffices ∀ m ≤ 21, recordedPrefix d H s b r t x p m ks from this 21 le_rfl
  intro m hm
  induction m with
  | zero => exact record_start d H s b r t x p run
  | succ m ih => exact record_next h s len r t hm (rows _) (ih (by omega))

#print axioms record_next
#print axioms record_start
#print axioms record_buffer
end
end V2.Refine
