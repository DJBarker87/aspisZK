import TraceReadsModelImportsP
/- Pass 36 pivot port of lean/TraceReadCounts.lean (sha256 ad5c17f8a7cfdc3a): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Symbolic layout count:57 blocks of3 cells,24 pairs,24 optional
cells, then one16-row tail. No1024-row reduction. -/
noncomputable section
namespace PTOP.TraceReadCountsP
variable (pivot : Fin 10 → Bool)
open TraceModelP
set_option maxRecDepth 2048
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Tail (l : Fin 16) := {t : Fin 16 // TraceLinkP.eligible (1008+t.val) l.val}
abbrev Parts (l : Fin 16) := (Fin 57 × Fin 3) ⊕
  ((Fin 24 × Fin 2) ⊕ ({j : Fin 24 // 8<l.val} ⊕ Tail l))

def partsTo (l : Fin 16) (x : Parts l) : {b : Fin 1024 // TraceLinkP.eligible b.val l.val} :=
  match x with
  | .inl (h,k) => ⟨⟨16*h.val+13+k.val,by omega⟩,by
      have he : 16*h.val+13+k.val<912 := by omega
      simp only [TraceLinkP.eligible, if_pos he]
      omega⟩
  | .inr (.inl (h,k)) => ⟨⟨912+4*h.val+3*k.val,by omega⟩,by
      have he : ¬ 912+4*h.val+3*k.val<912 := by omega
      have hf : 912+4*h.val+3*k.val<1008 := by omega
      simp only [TraceLinkP.eligible, if_neg he,if_pos hf]
      have hk : k.val=0 ∨ k.val=1 := by omega
      rcases hk with hk | hk <;> rw [hk] <;> omega⟩
  | .inr (.inr (.inl h)) => ⟨⟨913+4*h.val.val,by have := h.val.isLt; omega⟩,by
      have he : ¬ 913+4*h.val.val<912 := by omega
      have hf : 913+4*h.val.val<1008 := by have := h.val.isLt; omega
      simp only [TraceLinkP.eligible, if_neg he,if_pos hf]
      have := h.property
      omega⟩
  | .inr (.inr (.inr t)) => ⟨⟨1008+t.val.val,by have := t.val.isLt; omega⟩,t.property⟩

def partsFrom (l : Fin 16) (b : {b : Fin 1024 // TraceLinkP.eligible b.val l.val}) : Parts l :=
  if h : b.val.val<912 then
    .inl (⟨b.val.val/16,by omega⟩,⟨b.val.val%16-13,by
      have hb := b.property
      simp only [TraceLinkP.eligible,if_pos h] at hb
      omega⟩)
  else if h2 : b.val.val<1008 then
    if h3 : b.val.val%4=1 then
      .inr (.inr (.inl ⟨⟨(b.val.val-912)/4,by omega⟩,by
        have hb := b.property
        simp only [TraceLinkP.eligible,if_neg h,if_pos h2] at hb
        omega⟩))
    else .inr (.inl (⟨(b.val.val-912)/4,by omega⟩,
      ⟨if b.val.val%4=0 then 0 else 1,by split_ifs <;> omega⟩))
  else .inr (.inr (.inr ⟨⟨b.val.val-1008,by have := b.val.isLt; omega⟩,by
    have he : 1008+(b.val.val-1008)=b.val.val := by omega
    simpa only [he] using b.property⟩))

theorem parts_left (l : Fin 16) (b : {b : Fin 1024 // TraceLinkP.eligible b.val l.val}) :
    partsTo l (partsFrom l b) = b := by
  apply Subtype.ext
  apply Fin.ext
  have hb := b.property
  unfold partsFrom
  split_ifs with h h2 h3 h4
  all_goals simp only [partsTo]
  all_goals unfold TraceLinkP.eligible at hb
  all_goals split_ifs at hb <;> omega

theorem parts_injective (l : Fin 16) : Function.Injective (partsTo l) := by
  intro x y he
  have hv := congrArg (fun z => z.val.val) he
  rcases x with ⟨h,k⟩ | (⟨h,k⟩ | (h | t)) <;>
    rcases y with ⟨h',k'⟩ | (⟨h',k'⟩ | (h' | t'))
  all_goals simp only [partsTo] at hv
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
    Prod.mk.injEq,Subtype.ext_iff,Fin.ext_iff]
  all_goals omega

theorem parts_right (l : Fin 16) (x : Parts l) : partsFrom l (partsTo l x) = x := by
  apply parts_injective l
  exact parts_left l (partsTo l x)

def partsEquiv (l : Fin 16) : _root_.Equiv (Parts l) {b : Fin 1024 // TraceLinkP.eligible b.val l.val} where
  toFun := partsTo l
  invFun := partsFrom l
  left_inv := parts_right l
  right_inv := parts_left l

-- The sixteen small tail proofs share one elaboration budget (256 cells).
set_option maxHeartbeats 800000 in
/-- Only the16 tail cells are reduced in each lane. -/
theorem tail_count (l : Fin 16) : Fintype.card (Tail l) =
    if l.val<2 then 3 else if l.val=2 then 4 else if l.val<10 then 5
    else if l.val=10 then 6 else 16 := by
  fin_cases l
  all_goals rw [Fintype.card_subtype]
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 0).card = 3
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 0) = {11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 1).card = 3
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 1) = {11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 2).card = 4
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 2) = {7,11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 3).card = 5
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 3) = {6,7,11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 4).card = 5
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 4) = {6,7,11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 5).card = 5
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 5) = {6,7,11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 6).card = 5
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 6) = {6,7,11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 7).card = 5
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 7) = {6,7,11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 8).card = 5
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 8) = {6,7,11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 9).card = 5
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 9) = {6,7,11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 10).card = 6
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 10) = {6,7,10,11,13,15} := by
      ext t
      fin_cases t <;> norm_num [TraceLinkP.eligible]
    rw [he]
    norm_num
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 11).card = 16
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 11) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simp only [TraceLinkP.eligible]
      split_ifs <;> norm_num at * <;> omega
    rw [he,Finset.card_univ,Fintype.card_fin]
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 12).card = 16
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 12) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simp only [TraceLinkP.eligible]
      split_ifs <;> norm_num at * <;> omega
    rw [he,Finset.card_univ,Fintype.card_fin]
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 13).card = 16
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 13) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simp only [TraceLinkP.eligible]
      split_ifs <;> norm_num at * <;> omega
    rw [he,Finset.card_univ,Fintype.card_fin]
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 14).card = 16
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 14) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simp only [TraceLinkP.eligible]
      split_ifs <;> norm_num at * <;> omega
    rw [he,Finset.card_univ,Fintype.card_fin]
  · change (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 15).card = 16
    have he : (Finset.univ.filter fun t : Fin 16 => TraceLinkP.eligible (1008+t.val) 15) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simp only [TraceLinkP.eligible]
      split_ifs <;> norm_num at * <;> omega
    rw [he,Finset.card_univ,Fintype.card_fin]

theorem raw_count (l : Fin 16) :
    Fintype.card {b : Fin 1024 // TraceLinkP.eligible b.val l.val} =
      171+48+(if 8<l.val then 24 else 0)+Fintype.card (Tail l) := by
  rw [← Fintype.card_congr (partsEquiv l)]
  simp only [Parts,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have he : Fintype.card {j : Fin 24 // 8<l.val} = if 8<l.val then 24 else 0 := by
    by_cases h : 8<l.val <;> simp [h]
  rw [he]
  omega

#print axioms parts_left
#print axioms parts_injective
#print axioms parts_right
#print axioms tail_count
#print axioms raw_count
end PTOP.TraceReadCountsP
