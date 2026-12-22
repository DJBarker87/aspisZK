import Balance8

namespace V2.Prover8.Fill
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding aspis_core.field alloc.vec
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def cost (b : Bool) (i d : Usize) := if b then 0 else if i != d then 4 else 0

def budget (a : Flags) (d : Usize) : ℕ → Usize → ℕ
  | 0,_ => 0
  | n+1,i => cost (a.val[i.val]?.getD false) i d + budget a d n (i.wrapping_add 1#usize)

theorem pad_row {s t : Expander} (b : Bool) (i d : Usize) (h : Reads (cost b i d) s t) :
    ∃ w, sample_mask_h1_padding_row alg s i b d = Result.ok (.Ok w,t) := by
  unfold sample_mask_h1_padding_row
  unfold cost at h
  split
  · rename_i hb
    rw [ite_eq_left hb,Reads] at h
    exact ⟨_,by rw [h]⟩
  rename_i hb
  rw [ite_eq_right hb] at h
  split
  · rename_i hi
    rw [ite_eq_left hi] at h
    exact four h
  · rename_i hi
    rw [ite_eq_right hi,Reads] at h
    exact ⟨_,by rw [h]⟩

theorem pad (a : Flags) (d : Usize) (n : ℕ) (s t : Expander) (v : Vec QM31) (i : Usize)
    (len : v.val.length = i.val) (endAt : i.val + n = 1024) (h : Reads (budget a d n i) s t) :
    ∃ w, sample_mask_h1_padding_from alg s v i a d = Result.ok (.Ok w,t) ∧ w.val.length = 1024 := by
  induction n generalizing s v i with
  | zero =>
    rw [budget,Reads] at h
    subst t
    refine ⟨v,?_,by omega⟩
    rw [sample_mask_h1_padding_from,trace_rows,bind_ok,
        ite_eq_left (show i ≥ 1024#usize from (by change 1024 ≤ i.val; omega))]
  | succ n ih =>
    have hi : i.val < 1024 := by omega
    have hi' := inc i (by omega)
    have lt : i.val < a.val.length := by rw [a.property]; exact hi
    rw [budget,List.getElem?_eq_getElem lt,Option.getD_some] at h
    obtain ⟨u,f,g⟩ := splitReads _ _ h
    obtain ⟨x,hx⟩ := pad_row _ _ _ f
    obtain ⟨v',hv,hv'⟩ := push v x (by omega)
    obtain ⟨w,hw,lw⟩ := ih u v' (i.wrapping_add 1#usize) (by omega) (by omega) g
    refine ⟨w,?_,lw⟩
    rw [sample_mask_h1_padding_from,trace_rows,bind_ok,
        ite_eq_right (show ¬ i ≥ 1024#usize from Nat.not_le.mpr hi),flag a i hi,bind_ok,
        hx,prod_bind_ok,br,bind_ok]
    dsimp only
    rw [hv,bind_ok,bind_lift,hw]

attribute [local irreducible] budget Reads

theorem triple {A B C D : Type} (a : A) (b : B) (c : C) (f : A → B → C → Result D) :
    (do let (x,y,z) ← Result.ok (a,b,c); f x y z) = f a b c := by
  rw [bind_ok]
  rfl

theorem padding {a : Flags} {d : Usize} (hd : Inactive a d) {s t : Expander}
    (h : Reads (budget a d 1024 0#usize) s t) :
    ∃ w, sample_mask_h1_padding alg s a d = Result.ok (.Ok w,t) := by
  obtain ⟨v,hv,len⟩ := pad a d 1024 s t (Vec.with_capacity QM31 1024#usize) 0#usize rfl rfl h
  obtain ⟨w,hw⟩ := balance_qm31 (Vec.deref_mut v).1 hd len
  unfold sample_mask_h1_padding
  rw [trace_rows,bind_ok]
  dsimp only
  rw [hv,prod_bind_ok,br,bind_ok]
  dsimp only
  rw [show lift (Vec.deref_mut v) = Result.ok ((Vec.deref_mut v).1,(Vec.deref_mut v).2) from rfl,
      prod_bind_ok]
  rw [hw,prod_bind_ok,br,bind_ok]
  exact ⟨_,rfl⟩

theorem cells (count : Usize) (hi : count.val ≤ 30000) {s t : Expander} (h : Reads count.val s t) :
    ∃ w, sample_mask_cells alg s count = Result.ok (.Ok w,t) := by
  obtain ⟨v,hv,_⟩ := fill_m31 count.val s t (Vec.with_capacity M31 count) count 0#usize
    rfl (Nat.zero_add _) hi (by rw [one_mul]; exact h)
  unfold sample_mask_cells sample_m31_into
  dsimp only
  rw [hv,triple]
  rw [br,bind_ok]
  exact ⟨_,rfl⟩

theorem column {a : Flags} {d : Usize} (hd : Inactive a d) {s t : Expander} (h : Reads 1024 s t) :
    ∃ w, sample_mask_column alg s a d = Result.ok (.Ok w,t) := by
  obtain ⟨v,hv,len⟩ := fill_m31 1024 s t (Vec.with_capacity M31 1024#usize) 1024#usize 0#usize
    rfl rfl (by decide) h
  obtain ⟨w,hw⟩ := balance_m31 (Vec.deref_mut v).1 hd len
  unfold sample_mask_column sample_m31_into
  rw [trace_rows,bind_ok]
  dsimp only
  rw [hv,triple]
  rw [br,bind_ok]
  dsimp only
  rw [show lift (Vec.deref_mut v) = Result.ok ((Vec.deref_mut v).1,(Vec.deref_mut v).2) from rfl,
      prod_bind_ok]
  rw [hw,prod_bind_ok,br,bind_ok]
  exact ⟨_,rfl⟩

theorem g {a : Flags} {d : Usize} (hd : Inactive a d) {s t : Expander} (h : Reads 4096 s t) :
    ∃ w, sample_mask_g alg s a d = Result.ok (.Ok w,t) := by
  obtain ⟨v,hv,len⟩ := fill_qm31 1024 s t (Vec.with_capacity QM31 1024#usize) 1024#usize 0#usize
    rfl rfl (by decide) h
  obtain ⟨w,hw⟩ := balance_qm31 (Vec.deref_mut v).1 hd len
  unfold sample_mask_g sample_qm31_into
  rw [trace_rows,bind_ok]
  dsimp only
  rw [hv,triple]
  rw [br,bind_ok]
  dsimp only
  rw [show lift (Vec.deref_mut v) = Result.ok ((Vec.deref_mut v).1,(Vec.deref_mut v).2) from rfl,
      prod_bind_ok]
  rw [hw,prod_bind_ok,br,bind_ok]
  exact ⟨_,rfl⟩

#print axioms pad
#print axioms padding
#print axioms cells
#print axioms column
#print axioms g
end
end V2.Prover8.Fill
