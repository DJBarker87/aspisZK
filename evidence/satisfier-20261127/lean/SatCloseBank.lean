import SatClosePayment

/-! The auxiliary compilation value of route C. Its stable, late and merged
banks all hold the payment's exported 16 by 1024 cells; every other field is a
fixed filler (zero words, the transfer constructors, the payment's own public
transition). It is a carrier for the bank-fact predicates and is not asserted to
be the native compiler's return value. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Aeneas Aeneas.Std ProverAspis
open PTOP.EarlyRows
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

/-- Every exported cell is a canonical M31 word. One linear kernel pass. -/
theorem columns_canonical :
    PTOP.Satisfier.Payment.columns.all (fun col => col.all (fun n => decide (n < 2147483647))) = true := by
  decide +kernel

theorem getD_lt (l : List Nat) (r : Nat)
    (h : l.all (fun n => decide (n < 2147483647)) = true) : l.getD r 0 < 2147483647 := by
  rw [List.getD_eq_getElem?_getD]
  cases hr : l[r]? with
  | none => simp
  | some n => simpa using List.all_eq_true.mp h n (List.mem_of_getElem? hr)

theorem cell_lt (i r : Nat) :
    (PTOP.Satisfier.Payment.columns.getD i []).getD r 0 < 2147483647 := by
  apply getD_lt
  rw [List.getD_eq_getElem?_getD]
  cases hc : PTOP.Satisfier.Payment.columns[i]? with
  | none => simp
  | some col =>
    simp only [Option.getD_some]
    exact List.all_eq_true.mp columns_canonical col (List.mem_of_getElem? hc)

theorem cmax32 : UScalar.cMax .U32 = 4294967295 := by decide

def bankWord (i r : Nat) : aspis_core.field.M31 :=
  let n := (PTOP.Satisfier.Payment.columns.getD i []).getD r 0
  if h : n ≤ UScalar.cMax .U32 then (UScalar.ofNat n h : Std.U32) else (0#u32 : Std.U32)

theorem bankWord_val (i r : Nat) :
    (bankWord i r).val = (PTOP.Satisfier.Payment.columns.getD i []).getD r 0 := by
  have hb : (PTOP.Satisfier.Payment.columns.getD i []).getD r 0 ≤ UScalar.cMax .U32 := by
    have := cell_lt i r
    rw [cmax32]
    omega
  unfold bankWord
  simp only [dif_pos hb]
  simp

def bankLane (i : Nat) : alloc.vec.Vec aspis_core.field.M31 :=
  alloc.vec.Vec.from (List.ofFn (fun r : Fin 1024 => bankWord i r.val)) (by
    simp only [List.length_ofFn]
    scalar_tac)

def bankArray : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize :=
  Array.make 16#usize (List.ofFn (fun i : Fin 16 => bankLane i.val)) (by simp only [List.length_ofFn]; rfl)

def zeroWords (n : Usize) : Array aspis_core.field.M31 n :=
  Array.make n (List.replicate n.val (0#u32 : Std.U32)) (by simp only [List.length_replicate])

def bankCompilation : I1.Compilation where
  trace := ⟨⟨bankArray⟩, bankArray, .PrivateTransfer, zeroWords 24#usize,
    Array.make 3#usize (List.replicate 3 (zeroWords 30#usize)) (by simp only [List.length_replicate]; rfl),
    .PrivateTransfer (zeroWords 8#usize) (zeroWords 8#usize) (zeroWords 8#usize) (zeroWords 8#usize)
      (zeroWords 8#usize), PTOP.Satisfier.Payment.semanticPublic.transition.candidate_afterstate⟩
  semantic_c1 := ⟨bankArray⟩
  public_statement := PTOP.Satisfier.Payment.semanticPublic.transition

theorem bankArray_read (i r : Nat) (hi : i < 16) (hr : r < 1024) :
    ((bankArray[i]!).val[r]!) = bankWord i r := by
  have h1 : bankArray[i]! = bankLane i := by
    simp only [bankArray, Array.getElem!_Nat_eq, Array.make_val]
    rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using hi)]
    simp only [List.getElem_ofFn]
  rw [h1]
  simp only [bankLane, alloc.vec.Vec.from_val]
  rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using hr)]
  simp only [List.getElem_ofFn]

theorem bank_cells : BankCells bankCompilation := by
  intro i r hi hr
  have hk : I2.bankWord9 bankCompilation i r = bankWord i r := by
    unfold I2.bankWord9
    cases I2.registryBankKind r <;> exact bankArray_read i r hi hr
  rw [hk, bankWord_val]

#print axioms columns_canonical
#print axioms bank_cells
end PTOP.Satisfier.Close
end
