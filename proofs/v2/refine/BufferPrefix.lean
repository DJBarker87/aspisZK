import BufferWalk
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

structure LeafPrefix (d : Bool) (H : Bytes → Block) (b : Slice U8) (keys : RowKeys)
    (p : Fin 21 ≃ Fin 21) (m : ℕ) (xs : List Cell) : Prop where
  used : ∀ x ∈ xs, ∃ j : Fin 21, j.val < m ∧ x.key = rowIndex (at21 keys j)
  covers : ∀ j : Fin 21, j.val < m → ∃ x ∈ xs, x.key = rowIndex (at21 keys j) ∧
    matchesLeaf d H b (p j) x

variable {d : Bool} {H : Bytes → Block} {b : Slice U8} {keys : RowKeys}
    {p : Fin 21 ≃ Fin 21} {m : ℕ} {xs : List Cell}

theorem cover_one (h : LeafPrefix d H b keys p m xs) (lt : m < 21)
    (x : Cell) (key : x.key = rowIndex (at21 keys ⟨m,lt⟩))
    (leaf : matchesLeaf d H b (p ⟨m,lt⟩) x)
    (ys : List Cell) (sub : xs ⊆ ys) (has : x ∈ ys) (origin : ∀ y ∈ ys, y ∈ xs ∨ y = x) :
    LeafPrefix d H b keys p (m+1) ys := by
  constructor
  · intro y hy
    rcases origin y hy with old | rfl
    · obtain ⟨j,le,eq⟩ := h.used y old
      exact ⟨j,by omega,eq⟩
    · exact ⟨⟨m,lt⟩,Nat.lt_succ_self m,key⟩
  · intro j hj
    by_cases a : j.val < m
    · obtain ⟨u,mem,eq,ok⟩ := h.covers j a
      exact ⟨u,sub mem,eq,ok⟩
    · rw [show j = ⟨m,lt⟩ from Fin.ext (by simp; omega)]
      exact ⟨x,has,key,leaf⟩

def reached (d : Bool) (H : Bytes → Block) (s : SolanaDigest) (b : Slice U8) (r t : Block)
    (keys : RowKeys) (p : Fin 21 ≃ Fin 21) (m : ℕ) :=
  ∃ ix buf tmp n xs, Tagged d buf ∧ n.val ≤ m ∧ (0 < m → 0 < n.val) ∧
    Span d ix buf n 0#usize xs ∧ LeafPrefix d H b keys p m xs ∧
    walk d s b r t (keyIter keys m) ix buf tmp n = Result.ok (.Ok ())

theorem reach_next (h : SHA H) (s : SolanaDigest) (len : 32440 ≤ b.val.length)
    (r t : Block) (lt : m < 21) (hj : (rowNumber (at21 keys ⟨m,lt⟩)).val = (p ⟨m,lt⟩).val)
    (start : reached d H s b r t keys p m) : reached d H s b r t keys p (m+1) := by
  obtain ⟨ix,buf,tmp,n,l,tags,le,pos,span,pre,run⟩ := start
  have hn : n.val < 21 := by omega
  let j : Fin 21 := ⟨m,lt⟩
  let k := at21 keys j
  have next := key_next keys j
  by_cases same : 0 < n.val ∧ get21 ix (predIx n) = rowIndex k
  · obtain ⟨x,mem,eq,cell⟩ := last_span span same.1
    obtain ⟨hit,v,more⟩ := walk_same H h d s b len r t _ _ _ next _ hj ix buf tmp n
      same.1 hn.le same.2 x cell run
    exact ⟨ix,buf,v,n,l,tags,by omega,fun _ => same.1,span,
      cover_one pre lt x (eq.symm.trans same.2) hit l (by simp) mem (fun y hy => Or.inl hy),more⟩
  · let a := H (leafA d b (p j))
    let c := H (leafB b (p j))
    let x : Cell := ⟨rowIndex k,value a,value c⟩
    have more := walk_new H h d s b len r t _ _ _ next _ hj ix buf tmp n hn
      (fun hp e => same ⟨hp,e⟩)
    rw [more] at run
    have en := opening_inc n hn
    refine ⟨_,_,_,_,_,store_tag tags n hn a c,by omega,fun _ => by omega,
      append_span tags span hn (rowIndex k) a c,?_,run⟩
    exact cover_one pre lt x rfl ⟨rfl,fun _ => rfl⟩ (l++[x]) (by simp) (by simp) (by simp)

#print axioms cover_one
#print axioms reach_next
end
end V2.Refine
