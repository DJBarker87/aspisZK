import SlotFinish
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run

theorem bound_pair (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 64472 ≤ b.val.length) (r t : Block) (keys : RowKeys)
    (p : Rows) (u : Locations) (eq : ∀ j, (rowIndex (at21 keys j)).val = u j)
    (small : ∀ j, u j < 2^21) (done : reached true H s b r t keys p 21) :
    ∃ nodes xs ks, Report H true nodes xs r t ks (.Ok ()) ∧ Sorted xs ∧ Bounded xs ∧
      slice (bytes b.val) 32440 (32*347) = slotBytes nodes false ∧
      slice (bytes b.val) 43544 (32*347) = slotBytes nodes true ∧
      BoundLeaves H xs false u (leafA true b ∘ p) ∧ BoundLeaves H xs true u (leafB b ∘ p) := by
  obtain ⟨ix,buf,tmp,n,xs,tags,hn,hp,sp,pre,run⟩ := done
  have pos := hp (by decide)
  obtain ⟨range,a,c⟩ := bind_prefix pre u eq small
  obtain ⟨v,left,lv,ev⟩ := region b 32440#usize 43544#usize 11104 (by simp) (by simp; omega)
  obtain ⟨w,right,lw,ew⟩ := region b 43544#usize 54648#usize 11104 (by simp) (by simp; omega)
  have safe : Safe (v,w) := ⟨lv.trans lw.symm,by change v.val.length + 32 < _; rw [lv,← UScalar.size_def]; exact UScalar.hSize 11136#usize⟩
  have ok := finish_pair s b r t keys ix buf tmp n v w left right run
  have ord := enforced_order sp hn pos s r t _ safe ok
  obtain ⟨ks,result,j,x,y,e,rep⟩ := pair_verdict_library H h s r t ix buf n (v,w) xs
    ⟨sp,ord,range,tags,pos,hn,safe,by change 32 ∣ v.val.length; rw [lv]; decide⟩
  obtain ⟨i,k,l,ex⟩ := ok
  rw [ex] at e
  have good : result = .Ok () := by simp at e; exact e.1.symm
  subst result
  exact ⟨(v,w),xs,ks,rep,ord,range,ev.symm,ew.symm,a,c rfl⟩

theorem bound_single (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 64472 ≤ b.val.length) (r : Block) (keys : RowKeys)
    (p : Rows) (u : Locations) (eq : ∀ j, (rowIndex (at21 keys j)).val = u j)
    (small : ∀ j, u j < 2^21) (done : reached false H s b r r keys p 21) :
    ∃ nodes xs ks, Report H false nodes xs r r ks (.Ok ()) ∧ Sorted xs ∧ Bounded xs ∧
      slice (bytes b.val) 54648 (32*307) = slotBytes nodes false ∧
      BoundLeaves H xs false u (leafA false b ∘ p) := by
  obtain ⟨ix,buf,tmp,n,xs,tags,hn,hp,sp,pre,run⟩ := done
  have pos := hp (by decide)
  obtain ⟨range,a,_⟩ := bind_prefix pre u eq small
  obtain ⟨v,left,lv,ev⟩ := region b 54648#usize 64472#usize 9824 (by simp) (by simpa using len)
  have safe : Safe (v,v) := ⟨rfl,by change v.val.length + 32 < _; rw [lv,← UScalar.size_def]; exact UScalar.hSize 9856#usize⟩
  have ok := finish_single s b r keys ix buf tmp n v left run
  have ord := enforced_order sp hn pos s r r _ safe ok
  obtain ⟨ks,result,j,x,e,rep⟩ := single_verdict_library H h s r ix buf n (v,v) xs
    ⟨sp,ord,range,tags,pos,hn,safe,by change 32 ∣ v.val.length; rw [lv]; decide⟩
  obtain ⟨i,k,ex⟩ := ok
  rw [ex] at e
  have good : result = .Ok () := by simp at e; exact e.1.symm
  subst result
  exact ⟨(v,v),xs,ks,rep,ord,range,ev.symm,a⟩

#print axioms bound_pair
#print axioms bound_single
end
end V2.Refine
