import LeafParents
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open V2.Sound.RO.Exchange.Strict.Run

theorem exact_bound_pair (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 64472 ≤ b.val.length) (r t : Block) (keys : RowKeys)
    (p : Rows) (u : Locations) (eq : ∀ j, (rowIndex (at21 keys j)).val = u j)
    (small : ∀ j, u j < 2^21) {log} (done : recordedPrefix true H s b r t keys p 21 log) :
    ∃ nodes xs ks, log = leafRequests true b p 21 ++ ks ∧ Report H true nodes xs r t ks (.Ok ()) ∧ Sorted xs ∧ Bounded xs ∧
      slice (bytes b.val) 32440 (32*347) = slotBytes nodes false ∧
      slice (bytes b.val) 43544 (32*347) = slotBytes nodes true ∧
      BoundLeaves H xs false u (leafA true b ∘ p) ∧ BoundLeaves H xs true u (leafB b ∘ p) := by
  obtain ⟨ix,buf,tmp,n,xs,post,order,tags,hn,hp,sp,pre,run⟩ := done
  have pos := hp (by decide)
  obtain ⟨range,a,c⟩ := bind_prefix pre u eq small
  obtain ⟨v,left,lv,ev⟩ := region b 32440#usize 43544#usize 11104 (by simp) (by simp; omega)
  obtain ⟨w,right,lw,ew⟩ := region b 43544#usize 54648#usize 11104 (by simp) (by simp; omega)
  have safe : Safe (v,w) := ⟨lv.trans lw.symm,by change v.val.length + 32 < _; rw [lv,← UScalar.size_def]; exact UScalar.hSize 11136#usize⟩
  have pr := pair_parent_run h run v w left right
  have ok : parentsOK true s r t ix buf n (v,w) := by
    obtain ⟨i,u,y,e,_⟩ := pr
    rw [Observed.back_verify_parents_pair_prefixed_f5] at e
    exact ⟨i,u,y,e⟩
  have ord := enforced_order sp hn pos s r t _ safe ok
  have ready : Prepared true ix buf n (v,w) xs :=
    ⟨sp,ord,range,tags,pos,hn,safe,by change 32 ∣ v.val.length; rw [lv]; decide⟩
  obtain ⟨ks,result,j,x,y,e,rep⟩ := pair_verdict_library H h s r t ix buf n (v,w) xs ready
  obtain ⟨i,k,l,ex⟩ := ok
  rw [ex] at e
  have good : result = .Ok () := by simp at e; exact e.1.symm
  subst result
  rw [parent_agreement h ready rep pr] at order
  exact ⟨(v,w),xs,ks,order,rep,ord,range,ev.symm,ew.symm,a,c rfl⟩

theorem exact_bound_single (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 64472 ≤ b.val.length) (r : Block) (keys : RowKeys)
    (p : Rows) (u : Locations) (eq : ∀ j, (rowIndex (at21 keys j)).val = u j)
    (small : ∀ j, u j < 2^21) {log} (done : recordedPrefix false H s b r r keys p 21 log) :
    ∃ nodes xs ks, log = leafRequests false b p 21 ++ ks ∧ Report H false nodes xs r r ks (.Ok ()) ∧ Sorted xs ∧ Bounded xs ∧
      slice (bytes b.val) 54648 (32*307) = slotBytes nodes false ∧
      BoundLeaves H xs false u (leafA false b ∘ p) := by
  obtain ⟨ix,buf,tmp,n,xs,post,order,tags,hn,hp,sp,pre,run⟩ := done
  have pos := hp (by decide)
  obtain ⟨range,a,_⟩ := bind_prefix pre u eq small
  obtain ⟨v,left,lv,ev⟩ := region b 54648#usize 64472#usize 9824 (by simp) (by simpa using len)
  have safe : Safe (v,v) := ⟨rfl,by change v.val.length + 32 < _; rw [lv,← UScalar.size_def]; exact UScalar.hSize 9856#usize⟩
  have pr := single_parent_run h run v left
  have ok : parentsOK false s r r ix buf n (v,v) := by
    obtain ⟨i,u,e,_⟩ := pr
    rw [Observed.back_verify_parents_prefixed_f5] at e
    exact ⟨i,u,e⟩
  have ord := enforced_order sp hn pos s r r _ safe ok
  have ready : Prepared false ix buf n (v,v) xs :=
    ⟨sp,ord,range,tags,pos,hn,safe,by change 32 ∣ v.val.length; rw [lv]; decide⟩
  obtain ⟨ks,result,j,x,e,rep⟩ := single_verdict_library H h s r ix buf n (v,v) xs ready
  obtain ⟨i,k,ex⟩ := ok
  rw [ex] at e
  have good : result = .Ok () := by simp at e; exact e.1.symm
  subst result
  rw [parent_agreement h ready rep pr] at order
  exact ⟨(v,v),xs,ks,order,rep,ord,range,ev.symm,a⟩

#print axioms exact_bound_pair
#print axioms exact_bound_single
end
end V2.Refine
