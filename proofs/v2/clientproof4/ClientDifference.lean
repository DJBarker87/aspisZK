import ClientBits
noncomputable section
namespace V2.ClientProof.Construction.Value
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open V2.ClientProof.Interval (inc number more ended)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

abbrev delta (x y : U32) := U32.wrapping_sub x y
def header (x y z : U32) (a : Grid) :=
  read a 0 1014 = some x ∧ read a 1 1014 = some y ∧ read a 2 1014 = some (delta x y) ∧
  read a 0 1015 = some (delta x y) ∧ read a 1 1015 = some z
def col (i : Nat) := if i < 16 then 3+i else i-14
def row (i : Nat) := if i < 16 then 1014 else 1015
def layout (x y z : U32) (n : Nat) (a : Grid) :=
  header x y z a ∧ ∀ j < n, ∃ b, read a (col j) (row j) = some b ∧ b.val = bit (delta x y) j

theorem extend {a u : Grid} {i : Usize} {x y z b : U32} (h : layout x y z i.val a)
    (saveBit : Writes a u (col i.val) (row i.val) b) (e : b.val = bit (delta x y) i.val) :
    layout x y z (i.val+1) u := by
  obtain ⟨⟨h₀,h₁,h₂,h₃,h₄⟩,prior⟩ := h
  obtain ⟨here,away⟩ := saveBit
  constructor
  · unfold header
    unfold col row at away
    rw [away 0 1014 (by split_ifs <;> omega),away 1 1014 (by split_ifs <;> omega),
      away 2 1014 (by split_ifs <;> omega),away 0 1015 (by split_ifs <;> omega),
      away 1 1015 (by split_ifs <;> omega)]
    exact ⟨h₀,h₁,h₂,h₃,h₄⟩
  intro j hj
  by_cases equal : j = i.val
  · subst j; exact ⟨b,here,e⟩
  rw [away _ _ (by unfold col row; split_ifs <;> omega)]
  exact prior j (by omega)

theorem writeDifference (a : Grid) (x y z : U32) (g : Fits a) (h : header x y z a)
    (b c : Usize) (hb : b.val = 1014) (hc : c.val = 1015) :
    ∃ u, write_value_aux_24_loop1 ⟨0#usize,30#usize⟩ a (delta x y) b c = .ok u ∧
      Fits u ∧ layout x y z 30 u := by
  unfold write_value_aux_24_loop1
  refine Decoding.count 30#usize (fun n v => Fits v ∧ layout x y z n v) id _ a
    ⟨g,h,by simp⟩ ?_ ?_
  · intro i hi v hv
    change i.val < 30 at hi
    let digit := U32.wrapping_shr (delta x y) (UScalar.cast .U32 i) &&& 1#u32
    have small : digit.val < P24 := lowBit _
    have e : digit.val = bit (delta x y) i.val := bitEq _ i hi
    by_cases lt : i < 16#usize
    · have l : i.val < 16 := lt
      have k : (Usize.wrapping_add 3#usize i).val = col i.val := by
        rw [plus (by change 3+i.val ≤ 1024; omega),col,ite_eq_left l]; rfl
      obtain ⟨_,_,p,q,f,st⟩ := save v (Usize.wrapping_add 3#usize i) b digit hv.1
        (by rw [k,col,ite_eq_left l]; omega) (by omega) small
      rw [k,show b.val = row i.val by rw [hb,row,ite_eq_left l]] at st
      refine ⟨_,?_,f,extend hv.2 st e⟩
      simp only [write_value_aux_24_loop1.body,more i 30#usize hi,uncurry,bind_ok,lift,lt,ite_true,p,q,digit]
    have l : ¬ i.val < 16 := lt
    have k : (Usize.wrapping_add 2#usize (Usize.wrapping_sub i 16#usize)).val = col i.val := by
      have sub : (Usize.wrapping_sub i 16#usize).val = i.val-16 := difference i _ (by exact Nat.not_lt.mp l)
      rw [plus (by rw [sub,UScalar.ofNatCore_val_eq]; omega),sub,col,ite_eq_right l,UScalar.ofNatCore_val_eq]
      omega
    obtain ⟨_,_,p,q,f,st⟩ := save v (Usize.wrapping_add 2#usize (Usize.wrapping_sub i 16#usize))
      c digit hv.1 (by rw [k,col,ite_eq_right l]; omega) (by omega) small
    rw [k,show c.val = row i.val by rw [hc,row,ite_eq_right l]] at st
    refine ⟨_,?_,f,extend hv.2 st e⟩
    simp only [write_value_aux_24_loop1.body,more i 30#usize hi,uncurry,bind_ok,lift,lt,ite_false,p,q,digit]
  intro v
  simp only [write_value_aux_24_loop1.body,ended,uncurry,bind_ok,id]

#print axioms writeDifference
end V2.ClientProof.Construction.Value
