import Payment8
import Prefix
noncomputable section
namespace V2.Coupling.R3.Builder
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.IOP Sound.RO
open Sound.RO.Exchange.Strict.Run
open ProverRefine2 ProverRefine4 Prover8.Encoding aspis_core.field
open aspis_statement.pool_v1.f5w24_types ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

variable (a : Wire.PublicPayment)
local notation "u" => (a.data)
def index := from64 (u).appendIndex (lt_trans a.valid.2.1.2.2.2.1 (by decide))
def counter := from64 (u).sequenceNumber (by
  rw [a.valid.2.1.2.2.1]; exact lt_trans a.valid.2.1.2.2.2.1 (by decide))
def after := from64 (u).next (lt_of_le_of_lt a.valid.2.2.2.1 (by decide))
def lane : U8 := UScalar.ofNatCore (((u).nullifier 0).val.toUInt8 &&& 7).toNat (UInt8.toNat_lt _)
def pub : PairForestTerminalStatement24 :=
  ⟨variant a,⟨⟨addr32 (u).livePool,addr32 (u).liveDomain,counter a,index a,row (u).current,
    front (u).frontier⟩,⟨after a,row (u).nextRoot,front (u).after⟩,lane a,sequence a⟩⟩

theorem laneBytes : bytes [lane a] = [((u).nullifier 0).val.toUInt8 &&& 7] := by
  change [(((u).nullifier 0).val.toUInt8 &&& 7).toNat.toUInt8] = _
  exact congrArg List.singleton UInt8.ofNat_toNat

attribute [local irreducible] treeList digestList bytes transferPay payList variant

theorem encoding : ∃ v, (pub a).encode_public_bytes = .ok (.Ok v) ∧
    bytes (alloc.vec.Vec.deref v).val = List.ofFn (Wire.statement a).bytes.bytes ∧
    v.val.length = 2037 := by
  have hp : (pub a).payment = variant a := rfl
  have validP := valid a
  have e1 := treeBytes (index a) (u).current (u).frontier
  have e2 := treeBytes (after a) (u).nextRoot (u).after
  have magic : bytes [65#u8,83#u8,70#u8,50#u8,52#u8,86#u8,48#u8,49#u8] =
      "ASF24V01".toUTF8.data.toList := by unfold bytes; rfl
  have both (v : alloc.vec.Vec U8) (b : List U8)
      (run : (pub a).encode_public_bytes = .ok (.Ok v))
      (pay : bytes b = payment u a.envelope)
      (eq : v.val = [65#u8,83#u8,70#u8,50#u8,52#u8,86#u8,48#u8,49#u8] ++ b ++ [lane a] ++
        (core.num.U64.to_le_bytes (sequence a)).val ++ (core.num.U64.to_le_bytes (counter a)).val ++
        treeList (tree (index a) (u).current (u).frontier) ++
        treeList (tree (after a) (u).nextRoot (u).after)) :
      bytes (alloc.vec.Vec.deref v).val = List.ofFn (Wire.statement a).bytes.bytes ∧
      v.val.length = 2037 := by
    have vb : bytes v.val = publicBytes u a.envelope := by
      rw [eq]
      simp only [bytes_append,magic,pay,laneBytes,u64_word_bytes,e1,e2]
      rfl
    rw [show (alloc.vec.Vec.deref v).val = v.val from by simp [alloc.vec.Vec.deref],vb,Wire.statementBytes]
    have len := congrArg List.length vb
    rw [bytes,List.length_map,(sizes _ _).2] at len
    exact ⟨rfl,len⟩
  cases h : (u).transfer <;> simp only [variant,h,Bool.false_eq_true,ite_false,ite_true] at hp validP
  · obtain ⟨v,run,eq⟩ := statement_exact _ _ hp validP
    exact ⟨v,run,both v _ run (payWithdraw a h) eq⟩
  · obtain ⟨v,run,eq⟩ := transfer_exact _ _ hp validP
    exact ⟨v,run,both v _ run (payTransfer a h) eq⟩

variable (D : Geometry M F G)
abbrev Valid := ZK3.Honest.ValidTrace (Payment.Pin3.relation (Wire.statement a).statement D)
def rows (v : Valid a D) : R3.Witness.Rows := fun c j => v.1 c (Payment.number.symm j)
def input (v : Valid a D) : InputPair := ⟨pub a,R3.Witness.trace (rows a D v)⟩

theorem recover (v : Valid a D) :
    R3.Witness.logical (R3.Witness.raw (input a D v).trace) = v.1 := by
  funext c j
  simp only [R3.Witness.logical,R3.Witness.raw,input,R3.Witness.absTrace,rows,Equiv.symm_apply_apply]

theorem admissible (v : Valid a D) :
    R3.Witness.admissible D (Context7.pinned a) (input a D v) := by
  refine ⟨R3.Witness.traceWF _,?_⟩
  rw [recover]
  exact v.2

theorem reservedKey (v : Valid a D) (H : MultiRho3.Hash) (s : RO.Digest)
    (lo hi : f5w24_prover.SharedLoPoints) (body : Fin 8 → List Exchange.Bytes) (i : Fin 8) :
    ∃ out, (pub a).encode_public_bytes = .ok (.Ok out) ∧ out.val.length = 2037 ∧
    (schedule H s (H (bytes (alloc.vec.Vec.deref out).val)) (input a D v) lo hi body i).key =
      (H (List.ofFn (Wire.statement a).bytes.bytes),MultiRho3.attemptSeed H s i) := by
  obtain ⟨out,h,eq,n⟩ := encoding a
  refine ⟨out,h,n,?_⟩
  have seed : ((retry s i).map H).headD s = MultiRho3.attemptSeed H s i := by
    by_cases h : i = 0 <;> simp [retry,MultiRho3.attemptSeed,h,retryKey]
  rw [eq]
  exact congrArg (Prod.mk _) seed

#print axioms encoding
#print axioms Builder.recover
#print axioms admissible
#print axioms reservedKey
end V2.Coupling.R3.Builder
