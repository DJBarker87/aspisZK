import ClientBuilder8
import ClientRequest
noncomputable section
namespace V2.ClientProof.Construction.Request
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_types
open ZK3.Campaign.Seeded.Online Coupling.R3
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

structure Fields where
  payment : PaymentPublic24
  snapshot : Snapshot
  lane : U8
  checkpoint : U64

def fields : Args → Fields
  | .send p _ _ _ s l n => ⟨.PrivateTransfer p,s,l,n⟩
  | .withdraw p _ _ s l n => ⟨.Withdrawal p,s,l,n⟩

def Fields.append (f : Fields) :=
  match f.payment with
  | .PrivateTransfer p => candidate f.snapshot p.recipient_commitment p.change_commitment true
  | .Withdrawal p => candidate f.snapshot p.change_commitment (Array.repeat 10#usize aspis_core.field.M31.ZERO) false

def Fields.finish (f : Fields) (t : IncrementalMerkleTree24) : CPublic :=
  ⟨f.payment,⟨f.snapshot,state t,f.lane,f.checkpoint⟩⟩

def inputs (p : Wire.PublicPayment) : Fields :=
  let x := unstatement (Builder.pub p)
  ⟨x.payment,x.transition.live_snapshot,x.transition.output_lane,x.transition.checkpoint_sequence⟩

-- This condition refers only to the public request. It compares the advertised
-- tree with an independent append from the public snapshot and commitments.
def correctTree (p : Wire.PublicPayment) :=
  ∀ t i, (inputs p).append = .ok (.Ok (t,i)) →
    state t = (unstatement (Builder.pub p)).transition.candidate_afterstate

theorem projected (a : Args) (h : ValidInput a) :
    ∃ t i, (fields a).append = .ok (.Ok (t,i)) ∧
      published a h = (fields a).finish t := by
  have run := (built a h).1
  cases a with
  | send p x r c s l n =>
    obtain ⟨_,_,ok,t,i,app,rfl⟩ := transferSuccess p x r c s l n h
    exact ⟨t,i,app,congrArg Prod.snd (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))⟩
  | withdraw p x c s l n =>
    obtain ⟨_,_,ok,t,i,app,rfl⟩ := withdrawalSuccess p x c s l n h
    exact ⟨t,i,app,congrArg Prod.snd (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))⟩

theorem builtStatement (a : Args) (h : ValidInput a) (p : Wire.PublicPayment)
    (eq : fields a = inputs p) (treeOK : correctTree p) :
    statement (published a h) = Builder.pub p := by
  obtain ⟨t,i,app,e⟩ := projected a h
  rw [eq] at app e
  rw [e,Fields.finish,treeOK t i app]
  exact statement_inverse _

theorem bytes (a : Args) (h : ValidInput a) (p : Wire.PublicPayment)
    (eq : fields a = inputs p) (treeOK : correctTree p) :
    ∃ v, (published a h).encode_public_bytes = .ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement p).bytes.bytes ∧ v.val.length = 2037 := by
  rw [← encode,builtStatement a h p eq treeOK]
  obtain ⟨v,ok,e,n⟩ := Builder.encoding p
  exact ⟨v,ok,by simpa only [alloc.vec.Vec.deref,Slice.from_val] using e,n⟩

#print axioms projected
#print axioms builtStatement
#print axioms bytes
end V2.ClientProof.Construction.Request
