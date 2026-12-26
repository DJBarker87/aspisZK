import Trees8
noncomputable section
namespace V2.Coupling.R3.Builder
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.IOP Sound.RO
open Sound.RO.Exchange.Strict.Run
open ProverRefine2 ProverRefine4 Prover8.Encoding aspis_core.field
open aspis_statement.pool_v1.f5w24_types ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 220000

def from64 (n : ℕ) (h : n < 2^64) : U64 := UScalar.ofNatCore n h
def from32 (n : ℕ) (h : n < 2^32) : U32 := UScalar.ofNatCore n h
variable (a : Wire.PublicPayment)
local notation "u" => (a.data)
local notation "env" => (a.envelope)
def sequence := from64 (env).anchorSequence.val (env).anchorSequence.isLt
/-- V2-PIN-6: the statement's `expiry_slot`, serialised at bytes 312-315. -/
def expiry := from32 (env).expiry.val (env).expiry.isLt
def transfer : PrivateTransferPublic24 :=
  ⟨addr32 (u).pool,addr32 (u).domain,sequence a,row (u).anchor,row (u).nullifier,
    word (u).asset,row (u).recipient,row (u).change,word (u).fee,addr32 (u).payout,
    addr32 (env).delivery,expiry a⟩
def withdraw : WithdrawalPublic24 :=
  ⟨addr32 (u).pool,addr32 (u).domain,sequence a,row (u).anchor,row (u).nullifier,
    word (u).asset,word (u).amount,addr32 (u).destination,row (u).change,
    word (u).fee,addr32 (u).payout,addr32 (env).delivery,expiry a⟩
def variant := if (u).transfer then PaymentPublic24.PrivateTransfer (transfer a)
  else PaymentPublic24.Withdrawal (withdraw a)

theorem zero (x : Payment.Address) : addr32 x = Array.repeat 32#usize 0#u8 ↔ x = 0 := by
  constructor
  · intro h
    funext j
    apply Fin.ext
    have e := congrArg (fun a : Block => a.val[j.val]?) h
    simp only [addr32,valArr,Array.repeat_val,List.getElem?_eq_getElem
      (show j.val < (List.ofFn (fun i : Fin (32#usize).val =>
       (UScalar.ofNatCore (ty := .U8) (x i).val (x i).isLt))).length by
          rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn] at e
    rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact j.isLt),List.getElem_replicate] at e
    exact congrArg UScalar.val (Option.some.inj e)
  · rintro rfl
    rw [Array.eq_iff,addr32,valArr,Array.repeat_val]
    apply List.ext_getElem
    · rw [List.length_ofFn,List.length_replicate]
    intro i _ _
    rw [List.getElem_ofFn,List.getElem_replicate]
    rfl

theorem valid : PaymentPublic24Valid (variant a) := by
  obtain ⟨hp,hd,hf,hz,hw⟩ := a.valid.1
  have canon (d : Payment.Digest) (i : Fin 10) :
      ((row d).val[i.val]'(by rw [Array.property]; exact i.isLt)).val < P.val := by
    simp only [row,valArr,List.getElem_ofFn]
    rw [P]
    exact ZMod.val_lt (d i)
  have asset : (word (u).asset).val < P.val := by rw [P]; exact ZMod.val_lt (u).asset
  have fee : word (u).fee = 0#u32 ↔ addr32 (u).payout = Array.repeat 32#usize 0#u8 := by
    rw [zero,← hz]
    exact ⟨fun h => by apply ZMod.val_injective; exact congrArg UScalar.val h,
      fun h => by rw [h]; rfl⟩
  rw [variant]
  split
  · exact ⟨mt (zero _).mp hp,mt (zero _).mp hd,asset,canon _,canon _,canon _,canon _,hf,fee⟩
  next h =>
    obtain ⟨ha,lt,ne⟩ := hw (Bool.eq_false_iff.mpr h)
    exact ⟨mt (zero _).mp hp,mt (zero _).mp hd,asset,fun eq =>
      ha.ne' (congrArg UScalar.val eq),lt,hf,mt (zero _).mp ne,canon _,canon _,canon _,fee⟩

attribute [local irreducible] digestList row addr32 word pad
private theorem first (xs : List U8) :
    (List.replicate 316 0#u8).take 0 ++ xs ++ (List.replicate 316 0#u8).drop 8 =
      xs ++ pad 308 := by rw [List.take_zero,List.nil_append,List.drop_replicate,pad]

private theorem magicT : bytes MAGIC_TRANSFER_24.val = "ASP24PT1".toUTF8.data.toList := by
  rw [MAGIC_TRANSFER_24]; rfl
private theorem magicW : bytes MAGIC_WITHDRAWAL_24.val = "ASP24WD1".toUTF8.data.toList := by
  rw [MAGIC_WITHDRAWAL_24]; rfl

private theorem gap (xs ys : List U8) (hx : xs.length = 200) :
    (xs ++ pad 116).take 204 ++ ys ++ (xs ++ pad 116).drop 244 =
    xs ++ pad 4 ++ ys ++ pad 72 := by
  rw [List.take_append,List.drop_append,List.take_of_length_le (by omega),List.drop_eq_nil_of_le
    (by omega),List.nil_append,hx,pad,pad,pad,List.drop_replicate]
  rfl

private theorem zeros : bytes (pad 4) = Exchange.le32 0 := by unfold pad; rfl
private theorem pad0 : bytes (pad 0) = [] := by unfold pad; rfl
private theorem expiryBytes : bytes (core.num.U32.to_le_bytes (expiry a)).val =
    Exchange.le32 (env).expiry.val := by
  rw [word_bytes]
  simp [expiry, from32]

private theorem seqBytes : bytes (core.num.U64.to_le_bytes (sequence a)).val =
    u64 (env).anchorSequence.val := u64_word_bytes _

theorem payTransfer (h : (u).transfer = true) :
    bytes (transferPay (transfer a)) = payment u env := by
  unfold transferPay
  simp (disch := first | decide | simp only [List.length_append,Array.property,dl]; decide) only
    [first,write,Nat.reduceSub]
  simp only [payment,h,ite_true,transfer,bytes_append,scalar,seqBytes,address,digestBytes,magicT,expiryBytes,pad0,List.append_nil]

theorem payWithdraw (h : (u).transfer = false) :
    bytes (payList (withdraw a)) = payment u env := by
  unfold payList
  simp (disch := first | decide | simp only [List.length_append,Array.property,dl,pad,List.length_replicate]; decide) only
    [first,gap,write,Nat.reduceSub]
  simp only [payment,h,Bool.false_eq_true,ite_false,withdraw,bytes_append,scalar,seqBytes,address,
    digestBytes,magicW,zeros,expiryBytes,pad0,List.append_nil,List.append_assoc]

#print axioms valid
#print axioms payTransfer
#print axioms payWithdraw
end V2.Coupling.R3.Builder
