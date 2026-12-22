import ClientRetention
import ClientCopies
noncomputable section
namespace V2.ClientProof.Construction.Value
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open ZK3.Campaign.Seeded.Online Coupling.R3
open scoped V2.Sound.Concrete Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def fee : PaymentPublic24 → U32
  | .PrivateTransfer p => p.fee_amount
  | .Withdrawal p => p.fee_amount

theorem feeField (p : Wire.PublicPayment) : (fee (Request.inputs p).payment).val = p.data.fee.val := by
  cases e : p.data.transfer <;> simp only [Request.inputs,unstatement,Builder.pub,Builder.variant,e,
    Bool.false_eq_true,ite_false,ite_true] <;> rfl

attribute [local irreducible] made actual
theorem retained (a : Args) (h : ValidInput a) :
    ∃ x y z, Amounts x y z (fee (Request.fields a).payment) ∧
      layout x y z 30 (made a h).state := by
  have run := (built a h).1
  cases a with
  | send p x r c s l n =>
    change Send p x r c s at h
    obtain ⟨t,_,ok,g⟩ := transferSuccess p x r c s l n h
    have eq := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))
    exact ⟨_,_,_,h.amounts,by rw [show made (.send p x r c s l n) h = t from eq]; exact g⟩
  | withdraw p x c s l n =>
    change Withdraw p x c s at h
    obtain ⟨t,_,ok,g⟩ := withdrawalSuccess p x c s l n h
    have eq := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))
    exact ⟨_,_,_,h.amounts,by rw [show made (.withdraw p x c s l n) h = t from eq]; exact g⟩

theorem equation (a : Args) (h : ValidInput a) (p : Wire.PublicPayment)
    (fields : Request.fields a = Request.inputs p) (D : Geometry M F G) (k : Nat) :
    conservation p.data.toStatement (cell (matrix D (made a h)) 1014)
      (cell (matrix D (made a h)) 1015) k = 0 := by
  obtain ⟨x,y,z,amt,⟨hx,hy,hd,hd',hz⟩,digits⟩ := retained a h
  have total := amt.total
  rw [fields,feeField] at total
  have lt := amt.limit
  have sub : (delta x y).val = x.val-y.val := Matrix.difference x y (by omega)
  let v := fun j => if j < 16 then cell (matrix D (made a h)) 1014 (3+j)
    else cell (matrix D (made a h)) 1015 (j-14)
  have digit : ∀ j < 30, v j = (bit (delta x y) j : F) := by
    intro j hj
    obtain ⟨b,hb,e⟩ := digits j hj
    rw [← e]
    by_cases l : j < 16
    · simp only [col,row,l,ite_true] at hb
      exact (ite_eq_left l).trans (readCell D _ _ _ (by omega) (by decide) b hb)
    simp only [col,row,l,ite_false] at hb
    exact (ite_eq_right l).trans (readCell D _ _ _ (by omega) (by decide) b hb)
  obtain ⟨val,zero⟩ := binary _ (by omega : (delta x y).val < 2^30) v digit
  unfold conservation
  dsimp only
  split
  · rw [readCell D _ _ _ (by decide) (by decide) _ hd,val,sub_self]
  split
  · rw [readCell D _ _ _ (by decide) (by decide) _ hx,readCell D _ _ _ (by decide) (by decide) _ hy,
      sub_eq_zero,← Nat.cast_sub (by omega : y.val ≤ x.val),readCell D _ _ _ (by decide) (by decide) _ hd,sub]
  split
  · have ef : algebraMap M F p.data.fee = (p.data.fee.val : F) := by
      exact (congrArg (algebraMap M F) (ZMod.natCast_zmod_val p.data.fee).symm).trans (map_natCast _ _)
    rw [readCell D _ _ _ (by decide) (by decide) _ hd',readCell D _ _ _ (by decide) (by decide) _ hz,
      sub_eq_zero,← Nat.cast_sub (by omega : z.val ≤ (delta x y).val),ef,
      show (delta x y).val-z.val = p.data.fee.val by omega]
  exact zero k

theorem copied (a : Args) (h : ValidInput a) :
    actual (made a h) 2 1014 = actual (made a h) 0 1015 := by
  obtain ⟨x,y,z,_,⟨_,_,u,v,_⟩,_⟩ := retained a h
  have size : (made a h).state.val.length = 24 := Array.property _
  simp only [read,List.getElem?_eq_getElem (by omega : 2 < (made a h).state.val.length),
    List.getElem?_eq_getElem (by omega : 0 < (made a h).state.val.length),Option.bind_some] at u v
  unfold actual words clientColumn
  simp only [show (2 : Fin 27).val = 2 from rfl,show (0 : Fin 27).val = 0 from rfl,
    show (1014 : Fin 1024).val = 1014 from rfl,show (1015 : Fin 1024).val = 1015 from rfl,
    dite_eq_left (by decide : 2 < 24),dite_eq_left (by decide : 0 < 24),List.getElem?_map,u,v]

#print axioms retained
#print axioms equation
#print axioms copied
end V2.ClientProof.Construction.Value
