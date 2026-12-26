import RegionSchedule
noncomputable section
namespace V2.ClientProof.Construction.Auxiliary
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open ZK3.Campaign.Seeded.Online Coupling.R3 Value
open scoped V2.Sound.Concrete Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] actual made matrix Pin3.lanes Pin3.edge Pin3.edges Pin3.enabled

theorem pathEquation (D : Geometry M F G) (t : CTrace) (r : Nat)
    (room : r+1 < 1024) (route : Route t.state r) (i : Nat) :
    Payment.path (cell (matrix D t) r) (cell (matrix D t) (r+1)) i = 0 := by
  obtain ⟨d,flag,small,matchWord⟩ := route
  have b := readCell D _ _ _ (by decide) (by omega) d flag
  unfold Payment.path
  rw [b]
  have bit : d.val = 0 ∨ d.val = 1 := by omega
  split
  · rcases bit with h|h <;> simp [h]
  split
  · obtain ⟨w,x,y⟩ := matchWord (i-1) (by omega)
    rcases bit with h|h
    · rw [h,show 10*0+(i-1) = i-1 by omega] at y
      rw [show 1+(i-1) = i by omega] at x
      rw [readCell D _ _ _ (by omega) room w y,readCell D _ _ _ (by omega) (by omega) w x,
        sub_self,mul_zero]
    simp [h]
  split
  · obtain ⟨w,x,y⟩ := matchWord (i-11) (by omega)
    rcases bit with h|h
    · simp [h]
    rw [h,show 10*1+(i-11) = i-1 by omega] at y
    rw [show 1+(i-11) = i-10 by omega] at x
    rw [readCell D _ _ _ (by omega) room w y,readCell D _ _ _ (by omega) (by omega) w x,
      sub_self,mul_zero]
  rfl

theorem amountEquation (D : Geometry M F G) (t : CTrace) (i : Nat) (hi : i < 3)
    (x : U32) (small : x.val < 2^30) (data : Contents t.state i x) (k : Nat) :
    Payment.amount (cell (matrix D t) (base i)) (cell (matrix D t) (base i+1))
      (cell (matrix D t) (base i ^^^ 12)) k = 0 := by
  obtain ⟨digits,word,lo,high⟩ := data
  let z := cell (matrix D t) (base i)
  let y := cell (matrix D t) (base i+1)
  let u := cell (matrix D t) (base i ^^^ 12)
  let v := fun j => if j < 10 then z j else if j < 20 then y (j-10) else u (j-20)
  have bits : ∀ j < 30, v j = (bit x j : F) := by
    intro j hj
    obtain ⟨b,h,e⟩ := digits j hj
    have eq := readCell D _ _ _ (by omega) (by unfold atRow base; split_ifs <;> omega) b h
    rw [← e,← eq]
    unfold v z y u atRow
    rw [flip i hi]
    split_ifs <;> congr 1 <;> omega
  obtain ⟨total,zero⟩ := binary x small v bits
  unfold Payment.amount
  dsimp only
  split
  · rw [readCell D _ _ _ (by decide) (by unfold base; omega) x word,total,sub_self]
  split
  · exact (readCell D _ _ _ (by decide) (by unfold base; omega) _ lo).trans Nat.cast_zero
  split
  · rw [flip i hi]
    exact (readCell D _ _ _ (by decide) (by split <;> omega) _ high).trans Nat.cast_zero
  exact zero k

def paid : Args → U32
  | .send _ _ r _ _ _ _ => r.value
  | .withdraw p _ _ _ _ _ => p.amount

def amounts (a : Args) (z : U32) := Array.make 3#usize [(witnessInput a).value,paid a,z]

theorem schedule (a : Args) (h : ValidInput a) :
    ∃ z, Amounts (witnessInput a).value (paid a) z (fee (Request.fields a).payment) ∧
      Written (slot (witnessInput a)) (made a h).state (amounts a z) 3 ∧
      layout (witnessInput a).value (paid a) z 30 (made a h).state := by
  have run := (built a h).1
  cases a with
  | send p x r c s l n =>
    change Send p x r c s at h
    obtain ⟨t,_,ok,g⟩ := transferSuccess p x r c s l n h
    have eq := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))
    exact ⟨_,h.amounts,by rw [show made (.send p x r c s l n) h = t from eq]; exact g⟩
  | withdraw p x c s l n =>
    change Withdraw p x c s at h
    obtain ⟨t,_,ok,g⟩ := withdrawalSuccess p x c s l n h
    have eq := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))
    exact ⟨_,h.amounts,by rw [show made (.withdraw p x c s l n) h = t from eq]; exact g⟩

theorem amountAt (a : Args) (h : ValidInput a) (D : Geometry M F G)
    (r : Nat) (hr : r = 1008 ∨ r = 1010 ∨ r = 1012) (k : Nat) :
    Payment.amount (cell (matrix D (made a h)) r) (cell (matrix D (made a h)) (r+1))
      (cell (matrix D (made a h)) (r ^^^ 12)) k = 0 := by
  obtain ⟨z,amt,w,_⟩ := schedule a h
  let i := (r-1008)/2
  have hi : i < 3 := by unfold i; omega
  have p := w.2 i hi
  rw [ite_eq_left hi] at p
  have len : i < (amounts a z).val.length := by rw [Array.property]; exact hi
  have mem := List.getElem_mem len
  have small : ∀ x ∈ (amounts a z).val, x.val < 2^30 := by
    obtain ⟨_,l,e⟩ := amt
    simp only [amounts,Array.make,Array.from_val,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl) <;> omega
  rw [show r = base i by unfold base i; omega]
  exact amountEquation D _ i hi _ (small _ mem) (p _ (List.getElem?_eq_getElem len)) k

def publicValue : PaymentPublic24 → Option U32
  | .PrivateTransfer _ => none
  | .Withdrawal p => some p.amount

theorem withdrawalAt (a : Args) (h : ValidInput a) (D : Geometry M F G) (p : Wire.PublicPayment)
    (fields : Request.fields a = Request.inputs p) (wd : p.data.transfer = false) :
    cell (matrix D (made a h)) 1010 10 = algebraMap M F p.data.amount := by
  have e : (publicValue (Request.fields a).payment).map UScalar.val = some p.data.amount.val := by
    rw [fields]
    simp only [Request.inputs,unstatement,Builder.pub,Builder.variant,wd,Bool.false_eq_true,ite_false]
    rfl
  have v : (paid a).val = p.data.amount.val := by
    cases a
    · cases e
    exact Option.some.inj e
  obtain ⟨z,_,w,_⟩ := schedule a h
  have q := w.2 1 (by decide)
  rw [ite_eq_left (by decide)] at q
  have word := (q (paid a) rfl).2.1
  change read _ 10 1010 = _ at word
  rw [readCell D _ _ _ (by decide) (by decide) _ word,v]
  exact (map_natCast (algebraMap M F) _).symm.trans
    (congrArg (algebraMap M F) (ZMod.natCast_zmod_val _))

#print axioms pathEquation
#print axioms amountEquation
#print axioms amountAt
#print axioms withdrawalAt
end V2.ClientProof.Construction.Auxiliary
