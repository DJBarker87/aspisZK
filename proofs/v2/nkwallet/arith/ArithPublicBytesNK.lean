import nkwallet.arith.ProverLeafNK
import ArithPublicBytes

/-!
# V2-PIN-8 Public-Bytes Decoding Refinement (`ArithPublicBytesNK`)

Ports `docs/v2-128/arith/ArithPublicBytes.lean` to `AspisV2ProverPin8` (`4c82b27d`).
Because `PairForestTerminalStatement24.encode_public_bytes` and `PaymentPublic24.validate`
are semantically unchanged between V2-PIN-7 and V2-PIN-8 (`ProverLeafNK`), both decode
lemmas lift directly in one line.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine4 V2.Prover8.Term
open V2.ZK3.Campaign.Seeded.Online
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-- `encode_public_bytes` on `AspisV2ProverPin8` implies `PaymentPublic24Valid`. -/
theorem payment_public24_valid_of_encode_public_bytes_nk
    (pub : PairForestTerminalStatement24) (v : alloc.vec.Vec U8)
    (hpub : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes pub =
      Result.ok (.Ok v)) :
    PaymentPublic24Valid pub.payment := by
  rw [eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes] at hpub
  exact V2.Coupling.Fifteen.Arith.payment_public24_valid_of_encode_public_bytes pub v hpub

/-- Exact public-bytes decoding on `AspisV2ProverPin8`: agreement of
`encode_public_bytes pub` with `(Wire.statement pay).bytes` implies
`PaymentPublic24Valid pub.payment` and `StatementMatch pub (Wire.statement pay).statement`. -/
theorem public_bytes_decode_nk
    (pub : PairForestTerminalStatement24) (pay : Wire.PublicPayment) (v : alloc.vec.Vec U8)
    (hpub : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes pub =
      Result.ok (.Ok v))
    (hbytes : ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes) :
    PaymentPublic24Valid pub.payment ∧
    V2.Prover8.Term.StatementMatch pub (Wire.statement pay).statement := by
  rw [eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes] at hpub
  exact V2.Coupling.Fifteen.Arith.public_bytes_decode pub pay v hpub hbytes

#print axioms payment_public24_valid_of_encode_public_bytes_nk
#print axioms public_bytes_decode_nk

end V2.NKWallet.Arith
