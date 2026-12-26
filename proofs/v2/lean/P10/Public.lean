import P9.Wire

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Run
open IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- The algebraic payment omits three serialised fields.  `expiry` is the `expiry_slot` of V2-PIN-6, at bytes
312-315 of the payment encoding where V2-PIN-5 had a zero pad; the algebraic statement and the AIR do not use it. -/
structure Envelope where
  anchorSequence : Fin (2^64)
  delivery : Payment.Address
  expiry : Fin (2^32)

def addr (a : Payment.Address) : Bytes := List.ofFn fun i => (a i).val.toUInt8
def u64 (n : ℕ) : Bytes := le32 n ++ le32 (n / 2^32)
def encodeWords {n : ℕ} (a : Fin n → M) :=
  (List.ofFn (fun i => le32 (a i).val)).flatten

theorem encodedLength {n : ℕ} (a : Fin n → M) : (encodeWords a).length = n*4 := by
  induction n with
  | zero => simp [encodeWords]
  | succ n ih =>
    rw [encodeWords,List.ofFn_succ,List.flatten_cons,List.length_append]
    have z := ih (fun i => a i.succ)
    unfold encodeWords at z
    rw [z]
    simp [le32,Nat.succ_mul,add_comm]

def state (n : ℕ) (root : Payment.Digest) (f : ℕ → Payment.Digest) : Bytes :=
  u64 n ++ encodeWords root ++ encodeWords (fun i : Fin (20*10) =>
    let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
    f j.1.val j.2)

variable (u : Payment.Public) (v : Envelope)
def payment : Bytes :=
  (if u.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList ++
  addr u.pool ++ addr u.domain ++ u64 v.anchorSequence.val ++ le32 u.asset.val ++
  encodeWords u.anchor ++ encodeWords u.nullifier ++
  (if u.transfer then encodeWords u.recipient else le32 u.amount.val ++ addr u.destination ++ le32 0) ++
  encodeWords u.change ++ le32 u.fee.val ++ addr u.payout ++ addr v.delivery ++ le32 v.expiry.val

def publicBytes : Bytes :=
  "ASF24V01".toUTF8.data.toList ++ payment u v ++ [(u.nullifier 0).val.toUInt8 &&& 7] ++
  u64 v.anchorSequence.val ++ u64 u.sequenceNumber ++ state u.appendIndex u.current u.frontier ++
  state u.next u.nextRoot u.after

theorem sizes : (payment u v).length = 316 ∧ (publicBytes u v).length = 2037 := by
  have p : (payment u v).length = 316 := by
    unfold payment
    split <;> simp only [List.length_append,encodedLength,addr,List.length_ofFn,u64,le32,
      List.length_cons,List.length_nil] <;> rfl
  refine ⟨p,?_⟩
  simp only [publicBytes,List.length_append,state,p,encodedLength,u64,le32,
    List.length_cons,List.length_nil]
  rfl

#print axioms encodedLength
#print axioms sizes
end V2.Sound.RO.Exchange.Strict.Run
