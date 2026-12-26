import MeterSteps

namespace V2.Campaign.Meter
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.Explicit
open AspisV2.aspis_r1_cost_probe f5w24_format
open ControlFlow
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

set_option maxHeartbeats 3000000

/-- A parent either consumes 32 bytes of sibling data or reduces the
frontier by one. Each unit of 32 pays for one or two digest calls. -/
def Front (unit : ℕ) (lim n pos : Usize) (k : ℕ) :=
  1 ≤ n.val ∧ n.val ≤ 21 ∧ pos.val ≤ lim.val ∧ lim.val ≤ 11104 ∧
  lim.val + 32*n.val ≤ pos.val + 32 + unit*k

theorem singleLevel : ∀ s ix n pos sib lim a b c k,
    Front 32 lim n pos k →
    Pays (parent_level s ix n pos sib lim a b c) k
      (fun x r => ∀ w p, x.1 = some (w,p) → Front 32 lim w p r) := by
  intro s ix n pos sib lim a b c k h
  obtain ⟨hn,hmax,hpos,hl,hbudget⟩ := h
  unfold parent_level
  apply V2.Campaign.Meter.seq
  unfold parent_level_loop
  apply iterate (fun (_,p,_,_,i,w) r =>
    p.val ≤ lim.val ∧ w.val ≤ i.val ∧ i.val ≤ n.val ∧ (i.val = 0 ∨ 0 < w.val) ∧
    lim.val + 32*(n.val+w.val) ≤ p.val + 32*(i.val+1) + 32*r)
  · simp [hpos,hbudget]
  rintro ⟨ix',p,buf,dst,i,w⟩ r ⟨hp,hw,hi,hw0,hr⟩
  have i1 := addSmall i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have i2 := addSmall i 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have w1 := addSmall w 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have p1 := addSmall p 32#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  dsimp only [parent_level_loop_body, hostInto, Aeneas.Std.lift]
  simp only [gt_iff_lt, UScalar.lt_equiv]
  simp only [UScalar.ofNatCore_val_eq] at i1 i2 w1 p1
  walk
  all_goals dsimp only [step]
  all_goals first | omega | (walk; all_goals rintro _ _ hret; cases hret; all_goals subst_vars; unfold Front; omega)


theorem dualLevel : ∀ s ix n pos sib lim a b c d e f k,
    Front 16 lim n pos k →
    Pays (parent_pair_level s ix n pos sib lim a b c d e f) k
      (fun x r => ∀ w p, x.1 = some (w,p) → Front 16 lim w p r) := by
  intro s ix n pos sib lim a b c d e f k h
  obtain ⟨hn,hmax,hpos,hl,hbudget⟩ := h
  unfold parent_pair_level
  apply V2.Campaign.Meter.seq
  unfold parent_pair_level_loop
  apply iterate (fun (_,p,_,_,_,i,w) r =>
    p.val ≤ lim.val ∧ w.val ≤ i.val ∧ i.val ≤ n.val ∧ (i.val = 0 ∨ 0 < w.val) ∧
    lim.val + 32*(n.val+w.val) ≤ p.val + 32*(i.val+1) + 16*r)
  · simp [hpos,hbudget]
  rintro ⟨ix',p,buf,dst,other,i,w⟩ r ⟨hp,hw,hi,hw0,hr⟩
  have i1 := addSmall i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have i2 := addSmall i 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have w1 := addSmall w 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have p1 := addSmall p 32#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  dsimp only [parent_pair_level_loop_body, hostInto, Aeneas.Std.lift]
  simp only [gt_iff_lt, UScalar.lt_equiv]
  simp only [UScalar.ofNatCore_val_eq] at i1 i2 w1 p1
  walk
  all_goals dsimp only [step]
  all_goals first | omega | (walk; all_goals rintro _ _ hret; cases hret; all_goals subst_vars; unfold Front; omega)

theorem chain {α : Type} {x : Program α} {n} {P Q : α → ℕ → Prop} (h : Pays x n P)
    (next : ∀ a k, P a k → Q a k) : Pays x n Q := by
  intro l o t
  refine ⟨(h t).1,fun a ha => ?_⟩
  obtain ⟨k,hk,hp⟩ := (h t).2 _ ha
  exact ⟨k,hk,next a k hp⟩

theorem singleTree : ∀ s ix a n nodes b sib pos lim l k,
    Front 32 lim n pos k →
    Cost (verify_parents_prefixed_f5_loop s ix a n nodes b sib pos lim l) k := by
  intro s ix a n nodes b sib pos lim l k h
  unfold Cost verify_parents_prefixed_f5_loop
  apply iterate (fun (_,_,w,_,_,p,_) r => Front 32 lim w p r) h
  rintro ⟨x,y,w,z,d,p,j⟩ r hw
  dsimp only [verify_parents_prefixed_f5_loop_body]
  walk
  all_goals
    refine chain (singleLevel s x w p d lim _ _ _ r hw) ?_
    rintro ⟨_|⟨count,off⟩,rest⟩ credit ok <;> walk
    exact ok count off rfl

theorem dualTree : ∀ s ix a a₁ n nodes nodes₁ b b₁ sib pos lim l k,
    Front 16 lim n pos k →
    Cost (verify_parents_pair_prefixed_f5_loop s ix a a₁ n nodes nodes₁ b b₁ sib pos lim l) k := by
  intro s ix a a₁ n nodes nodes₁ b b₁ sib pos lim l k h
  unfold Cost verify_parents_pair_prefixed_f5_loop
  apply iterate (fun (_,_,_,w,_,_,_,p,_) r => Front 16 lim w p r) h
  rintro ⟨x,y,y₁,w,z,z₁,d,p,j⟩ r hw
  dsimp only [verify_parents_pair_prefixed_f5_loop_body]
  walk
  all_goals
    refine chain (dualLevel s x w p d lim _ _ _ _ _ _ r hw) ?_
    rintro ⟨_|⟨count,off⟩,rest⟩ credit ok <;> walk
    exact ok count off rfl

theorem singleParents : ∀ s r ix b n nodes , nodes.val.length ≤ 9824 →
    Cost (verify_parents_prefixed_f5 s r ix b n nodes ) 327 := by
  intro s r ix b n nodes hlen
  unfold Cost verify_parents_prefixed_f5
  split
  · walk
  rename_i ne
  split
  · walk
  rename_i small
  have pos : 1 ≤ n.val := Nat.pos_of_ne_zero fun h => ne (UScalar.val_eq_imp _ _ h)
  have upper : n.val ≤ 21 := by rw [QUERIES] at small; exact Nat.le_of_not_lt small
  walk
  refine spend (singleTree s ix b n nodes _ _ _ _ _ _ ?_) le_rfl ?_
  · unfold Front
    have len : nodes.len.val = nodes.val.length := by simp
    simp only [len,UScalar.ofNatCore_val_eq]
    omega
  · intro
    walk

theorem dualParents : ∀ s r r₁ ix b b₁ n nodes nodes₁ , nodes.val.length ≤ 11104 →
    Cost (verify_parents_pair_prefixed_f5 s r r₁ ix b b₁ n nodes nodes₁ ) 734 := by
  intro s r r₁ ix b b₁ n nodes nodes₁ hlen
  unfold Cost verify_parents_pair_prefixed_f5
  split
  · walk
  rename_i ne
  split
  · walk
  rename_i small
  have pos : 1 ≤ n.val := Nat.pos_of_ne_zero fun h => ne (UScalar.val_eq_imp _ _ h)
  have upper : n.val ≤ 21 := by rw [QUERIES] at small; exact Nat.le_of_not_lt small
  walk
  dsimp only
  walk
  refine spend (dualTree s ix b b₁ n nodes nodes₁ _ _ _ _ _ _ _ ?_) le_rfl ?_
  · unfold Front
    have len : nodes.len.val = nodes.val.length := by simp
    simp only [len,UScalar.ofNatCore_val_eq]
    omega
  · intro
    walk

#print axioms singleParents
#print axioms dualParents

end
end V2.Campaign.Meter
