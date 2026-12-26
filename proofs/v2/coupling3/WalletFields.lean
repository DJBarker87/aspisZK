import UniversalPayment

noncomputable section
namespace V2.Coupling.Wallet
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.IOP Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 Prover8.Term
open aspis_statement.pool_v1.f5w24_types ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def address (a : Block) : Payment.Address := fun i =>
  let b := a.val[i.val]'(by rw [a.property]; exact i.isLt)
  ⟨b.val,UScalar.hBounds b⟩

theorem zero (a : Block) : address a = 0 ↔ a = Array.repeat 32#usize 0#u8 := by
  have base : address (Array.repeat 32#usize 0#u8) = 0 := by
    funext i
    apply Fin.ext
    simp only [address,Array.repeat,Array.from_val,List.getElem_replicate]
    rfl
  rw [← base]
  refine ⟨fun h => ?_,congrArg address⟩
  rw [Array.eq_iff]
  apply List.ext_getElem
  · rw [a.property,Array.property]
  intro i hi _
  apply UScalar.val_eq_imp
  exact congrArg Fin.val (congrFun h ⟨i,by rw [a.property] at hi; exact hi⟩)

def addresses (x : Wire.PublicPayment) (pay : PaymentPublic24) : Prop :=
  match pay with
  | .PrivateTransfer t =>
    address t.pool = x.data.pool ∧ address t.deployment_domain = x.data.domain ∧
      address t.fee_payout_token_account = x.data.payout
  | .Withdrawal t =>
    address t.pool = x.data.pool ∧ address t.deployment_domain = x.data.domain ∧
      address t.fee_payout_token_account = x.data.payout ∧
      address t.destination_token_account = x.data.destination

theorem digest {a d} (h : DigestM31Match a d) (i : Fin 10) :
    (a.val[i.val]'(by rw [a.property]; exact i.isLt)).val < aspis_core.field.P.val := by
  obtain ⟨m,e,c,_⟩ := h i
  rw [List.getElem?_eq_getElem (by rw [a.property]; exact i.isLt)] at e
  rw [Option.some.inj e,emitted_P_val]
  exact c

theorem scalar {w : U32} {m : M} (c : CanonM31 w) (h : absM31 w = m) :
    w.val = m.val := by rw [← h,absM31,ZMod.val_natCast,Nat.mod_eq_of_lt c]

theorem valid (x : Wire.PublicPayment) (pub : PairForestTerminalStatement24)
    (fields : StatementMatch pub x.data.toStatement) (addrs : addresses x pub.payment) :
    PaymentPublic24Valid pub.payment := by
  have pay := fields.payment_variant
  obtain ⟨pool,domain,fee,payout,withdrawal⟩ := x.valid.1
  have nz (a : Block) {u : Payment.Address} (eq : address a = u) (ne : u ≠ 0) :
      a ≠ Array.repeat 32#usize 0#u8 := fun h => ne (eq.symm.trans ((zero _).mpr h))
  have matchFee {w : U32} {a} (c : CanonM31 w) (h : absM31 w = x.data.fee)
      (eq : address a = x.data.payout) :
      w = 0#u32 ↔ a = Array.repeat 32#usize 0#u8 := by
    rw [← zero,eq,← payout]
    have v := scalar c h
    constructor
    · intro z
      apply ZMod.val_injective
      rw [← v,z]; rfl
    · intro z
      apply UScalar.val_eq_imp
      rw [v,z]; rfl
  cases hp : pub.payment <;> rw [hp] at pay addrs
  · obtain ⟨_,asset,_,cf,hf,anchor,nullifier,r,c⟩ := pay
    obtain ⟨eq,dom,po⟩ := addrs
    exact ⟨nz _ eq pool,nz _ dom domain,by rw [emitted_P_val]; exact asset,
      digest anchor,digest nullifier,digest r,digest c,(scalar cf hf).trans_lt fee,matchFee cf hf po⟩
  · obtain ⟨var,asset,_,cf,hf,ca,ha,anchor,nullifier,c⟩ := pay
    obtain ⟨eq,dom,po,de⟩ := addrs
    obtain ⟨pos,small,dest⟩ := withdrawal var
    have amt := scalar ca ha
    exact ⟨nz _ eq pool,nz _ dom domain,by rw [emitted_P_val]; exact asset,
      fun h => by rw [h] at amt; exact (Nat.ne_of_gt pos) amt.symm,
      amt.trans_lt small,(scalar cf hf).trans_lt fee,nz _ de dest,
      digest anchor,digest nullifier,digest c,matchFee cf hf po⟩

structure Data (x : Wire.PublicPayment) (pub : PairForestTerminalStatement24) : Prop where
  fields : StatementMatch pub x.data.toStatement
  mapped : addresses x pub.payment
  transition : TransitionOK pub
  encoding : ∀ v, pub.encode_public_bytes = .ok (.Ok v) →
    ProverRefine2.bytes (alloc.vec.Vec.deref v).val = Exchange.Strict.Run.publicBytes x.data x.envelope
  fingerprints : x.fingerprints = pinnedFingerprints

theorem publicFields {x pub} (h : Data x pub) : Universal.PublicFields x pub := by
  have ok := valid x pub h.fields h.mapped
  obtain ⟨v,hv,_⟩ := encode_public_bytes_ok pub ok
  exact ⟨h.fields,ok,h.transition,⟨v,hv,h.encoding _ hv⟩,h.fingerprints⟩

#print axioms valid
#print axioms publicFields
end V2.Coupling.Wallet
