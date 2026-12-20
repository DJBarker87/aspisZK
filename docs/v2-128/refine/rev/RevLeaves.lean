import rev.RevParents
import rev.RevSort

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private theorem walk_duplicate (H : Bytes → Block) (h : SHA H) (d : Bool) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t : Block) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (buf : Bank) (tmp : Block)
    (n : Usize) (pos : 0 < n.val) (hi : n.val ≤ 21) (same : get21 ix (predIx n) = Refine.rowIndex k)
    (x : Cell) (cell : Holds d buf (predIx n) x) (hit : matchesLeaf d H b j x) :
    ∃ v, walk d s b r t it ix buf tmp n = walk d s b r t next ix buf v n := by
  cases d
  · have step := single_duplicate H h b len r tmp s it next k ev j hj ix buf.1 n pos hi same x.a cell.1
    refine ⟨H (leafA false b j),?_⟩
    simp only [walk,Bool.false_eq_true,↓reduceIte,merged_tree_f5_loop]
    rw [loop]
    dsimp only at step
    rw [ite_eq_left (show x.a = value (H (openingsAt (bytes b.val) j).2.2) from hit.1)] at step
    simp only [step,bind_ok]
    rfl
  · have step := pair_duplicate H h b len r t tmp s it next k ev j hj ix buf.1 buf.2 n pos hi same
      x.a cell.1 x.b (cell.2 rfl)
    refine ⟨H (leafB b j),?_⟩
    simp only [walk,↓reduceIte,merged_tree_pair_f5_loop]
    rw [loop]
    dsimp only at step
    rw [ite_eq_left ⟨hit.1,hit.2 rfl⟩] at step
    simp only [step,bind_ok]
    rfl

/-- The two lanes share the same positions. The folded tree needs only the first lane. -/
structure LeafRows (H : Bytes → Block) (d : Bool) (b : Slice U8) (keys : RowKeys)
    (p : Rows) (u : Locations) (a c : Layers) : Prop where
  row : ∀ j, (rowNumber (at21 keys j)).val = (p j).val
  index : ∀ j, (Refine.rowIndex (at21 keys j)).val = u j
  small : ∀ j, u j < 2^21
  order : Monotone u
  left : ∀ j, a 0 (u j) = value (H (leafA d b (p j)))
  right : d → ∀ j, c 0 (u j) = value (H (leafB b (p j)))

variable {H : Bytes → Block} {d : Bool} {b : Slice U8} {keys : RowKeys}
  {p : Rows} {u : Locations} {a c : Layers}

theorem fill_leaves (h : SHA H) (s : SolanaDigest) (len : 32440 ≤ b.val.length)
    (r t : Block) (rows : LeafRows H d b keys p u a c) (m : ℕ) (hm : m ≤ 21) :
    ∃ ix buf tmp n xs, Tagged d buf ∧ n.val ≤ m ∧ (0 < m → 0 < n.val) ∧
    Span d ix buf n 0#usize xs ∧ LeafPrefix d H b keys p m xs ∧ Sorted xs ∧
    FitsLayer xs false (a 0) ∧ (d → FitsLayer xs true (c 0)) ∧
    (∀ x ∈ xs, 0 < n.val ∧ x.key.val ≤ (get21 ix (predIx n)).val) ∧
    treeCheck d s b r t keys = walk d s b r t (keyIter keys m) ix buf tmp n := by
  induction m with
  | zero =>
    obtain ⟨z,init,hz⟩ := new_node
    let buf := Array.repeat 21#usize z
    have tags : Tagged d (buf,buf) := by
      intro i hi
      have e : get21 buf i = z := by
        change (List.replicate 21 z)[i.val]?.getD default = z
        rw [List.getElem?_replicate,ite_eq_left hi]; rfl
      exact ⟨e.symm ▸ hz,fun _ => e.symm ▸ hz⟩
    have it : SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter keys =
        Result.ok (keyIter keys 0) := rfl
    refine ⟨Array.repeat 21#usize 0#u32,(buf,buf),Array.repeat 32#usize 0#u8,0#usize,[],
      tags,le_rfl,id,rfl,⟨by simp,by simp⟩,List.Pairwise.nil,by simp [FitsLayer],
      by simp [FitsLayer],by simp,?_⟩
    cases d <;> simp only [treeCheck,walk,Bool.false_eq_true,↓reduceIte,merged_tree_f5,
      merged_tree_pair_f5,init,it,bind_ok,buf]
  | succ m ih =>
    obtain ⟨ix,buf,tmp,n,xs,tags,le,pos,span,pre,ord,fa,fc,last,run⟩ := ih (by omega)
    have hn : n.val < 21 := by omega
    let j : Fin 21 := ⟨m,hm⟩
    let k := at21 keys j
    have next := key_next keys j
    have uk : (Refine.rowIndex k).val = u j := rows.index j
    by_cases same : 0 < n.val ∧ get21 ix (predIx n) = Refine.rowIndex k
    · obtain ⟨x,mem,eq,cell⟩ := last_span span same.1
      have key := eq.symm.trans same.2
      have hit : matchesLeaf d H b (p j) x := by
        refine ⟨?_,fun hd => ?_⟩
        · change lane x false = _
          rw [← fa x mem,key,uk,rows.left]
        · change lane x true = _
          rw [← fc hd x mem,key,uk,rows.right hd]
      obtain ⟨v,more⟩ := walk_duplicate H h d s b len r t _ _ _ next _ (rows.row j) ix buf tmp n
        same.1 hn.le same.2 x cell hit
      exact ⟨ix,buf,v,n,xs,tags,by omega,fun _ => same.1,span,
        cover_one pre hm x key hit xs (by simp) mem (fun y hy => Or.inl hy),ord,fa,fc,last,run.trans more⟩
    · let l := H (leafA d b (p j))
      let g := H (leafB b (p j))
      let z : Cell := ⟨Refine.rowIndex k,value l,value g⟩
      have more := walk_new H h d s b len r t _ _ _ next _ (rows.row j) ix buf tmp n hn
        (fun hp e => same ⟨hp,e⟩)
      have en := opening_inc n hn
      have lt (x) (hx : x ∈ xs) : x.key.val < z.key.val := by
        obtain ⟨hp,bound⟩ := last x hx
        obtain ⟨y,hy,ey,_⟩ := last_span span hp
        obtain ⟨i,hi,ei⟩ := pre.used y hy
        have le' : (get21 ix (predIx n)).val ≤ (Refine.rowIndex k).val := by
          rw [ey,ei,rows.index,uk]
          exact rows.order (show i ≤ j from Nat.le_of_lt hi)
        have ne := fun e => same ⟨hp,e⟩
        exact lt_of_le_of_lt bound (lt_of_le_of_ne le' (fun e => ne (UScalar.val_eq_imp _ _ e)))
      refine ⟨_,_,_,_,xs++[z],store_tag tags n hn l g,by omega,fun _ => by omega,
        append_span tags span hn (Refine.rowIndex k) l g,
        cover_one pre hm z rfl ⟨rfl,fun _ => rfl⟩ _ (by simp) (by simp) (by simp),
        ?_,?_,?_,?_,run.trans more⟩
      · exact List.pairwise_append.mpr ⟨ord,by simp,by simpa using lt⟩
      · intro x hx
        rcases List.mem_append.mp hx with mem|mem
        · exact fa _ mem
        obtain rfl := List.mem_singleton.mp mem
        change a 0 (Refine.rowIndex k).val = value l
        rw [uk]; exact rows.left j
      · intro hd x hx
        rcases List.mem_append.mp hx with mem|mem
        · exact fc hd _ mem
        obtain rfl := List.mem_singleton.mp mem
        change c 0 (Refine.rowIndex k).val = value g
        rw [uk]; exact rows.right hd j
      · intro x hx
        have prev : predIx (inc n) = n := UScalar.val_eq_imp _ _ (by rw [pred_val _ (by omega),en]; omega)
        rw [prev,get_after_put _ _ _ hn]
        refine ⟨by omega,?_⟩
        rcases List.mem_append.mp hx with mem|mem
        · exact (lt x mem).le
        obtain rfl := List.mem_singleton.mp mem
        exact le_rfl

#print axioms fill_leaves
end
end V2.Refine.Rev
