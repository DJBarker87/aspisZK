# Round 5 Pool statements

All names below are inside `namespace AspisRefine.Pool`, with
`open Aeneas Aeneas.Std AspisX2`. Request and payment names resolve to the
pinned AspisX2 emission, not to AspisX1. These are source helpers and the
encoder-layout refinement; none is the decode-after-encode theorem.

## bind_ok_inv

`lean/refine/AspisPoolSourceSteps.lean:7`

```lean
theorem bind_ok_inv {α β : Type} (p : Result α) (f : α → Result β) (b : β)
    (h : Aeneas.Std.bind p f = .ok b) : ∃ a, p = .ok a ∧ f a = .ok b
```

## usize_add_result

`lean/refine/AspisPoolRequestDomain.lean:8`

```lean
private theorem usize_add_result (x y z : Usize) (h : x.val + y.val = z.val) :
    (x + y : Result Usize) = .ok z
```

## usize_mul_result

`lean/refine/AspisPoolRequestDomain.lean:17`

```lean
private theorem usize_mul_result (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = .ok z
```

## request_bytes

`lean/refine/AspisPoolRequestDomain.lean:27`

```lean
theorem request_bytes : POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES = .ok 320#usize
```

## request_wrong_length

`lean/refine/AspisPoolRequestDomain.lean:36`

```lean
theorem request_wrong_length (bytes : Slice U8)
    (hlen : Slice.len bytes ≠ 320#usize) :
    decode_pool_v1_pair_forest_terminal_request_v1 bytes =
      .ok (.Err PoolV1PairForestTerminalFormatErrorV1.WrongLength)
```

## false_result

`lean/refine/AspisPoolRequestCodec.lean:15`

```lean
private theorem false_result (f : Result Bool) (x : Bool)
    (hf : f = .ok x) (hx : ¬ x = true) : f = .ok false
```

## request_encode_calls

`lean/refine/AspisPoolRequestCodec.lean:22`

```lean
theorem request_encode_calls (r : PoolV1PairForestTerminalRequestV1)
    (b : Array U8 320#usize)
    (h : encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b)) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_profile
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_release
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.pool_program
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    ∃ payment, encodePayment r.public = .ok (.Ok payment)
```

## request_encode_wire_of_calls

`lean/refine/AspisPoolRequestWire.lean:10`

```lean
theorem request_encode_wire_of_calls (r : PoolV1PairForestTerminalRequestV1)
    (payment : Array U8 216#usize)
    (h0 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_profile
      (Array.repeat 32#usize 0#u8) = .ok false)
    (h1 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_release
      (Array.repeat 32#usize 0#u8) = .ok false)
    (h2 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.pool_program
      (Array.repeat 32#usize 0#u8) = .ok false)
    (hp : encodePayment r.public = .ok (.Ok payment)) :
    encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok (requestWire r payment))
```

## request_encode_layout

`lean/refine/AspisPoolRequestWire.lean:60`

```lean
theorem request_encode_layout (r : PoolV1PairForestTerminalRequestV1)
    (b : Array U8 320#usize)
    (h : encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b)) :
    ∃ payment, encodePayment r.public = .ok (.Ok payment) ∧ b = requestWire r payment
```

## Definitions in AspisPoolRequestDomain

```lean
def requestPayout (r : PoolV1PairForestTerminalRequestV1) :
    AspisPayout.Request (Array U8 32#usize) :=
  match r.public with
  | .PrivateTransfer p => ⟨p.pool, p.deployment_domain, Array.repeat 32#usize 0#u8, 0, false⟩
  | .Withdrawal p => ⟨p.pool, p.deployment_domain, p.destination_token_account, p.amount.val, true⟩

```

## Definitions in AspisPoolRequestCodec

```lean
def encodePayment : PoolV1PairForestTerminalPaymentV1 →
    Result (core.result.Result (Array U8 216#usize) PoolV1PaymentStatementFormatError)
  | .PrivateTransfer p => encode_pool_v1_private_transfer_public_v1 p
  | .Withdrawal p => encode_pool_v1_withdrawal_public_v1 p

def paymentTag : PoolV1PairForestTerminalPaymentV1 → U8
  | .PrivateTransfer _ => 1#u8
  | .Withdrawal _ => 2#u8

def requestWire (r : PoolV1PairForestTerminalRequestV1) (payment : Array U8 216#usize) :
    Array U8 320#usize :=
  Array.from ([65#u8, 83#u8, 81#u8, 56#u8, 1#u8, paymentTag r.public, 1#u8, 0#u8] ++
    r.verifier_profile.val ++ r.verifier_release.val ++ r.pool_program.val ++ payment.val)
    (by have := r.verifier_profile.property
        have := r.verifier_release.property
        have := r.pool_program.property
        have := payment.property
        simp_all)

```

## Pool external contract

The definition is inside `namespace AspisX2`, so unqualified emitted names
resolve on the Pool path. This is a Prop-valued contract, not an axiom and not
a codec-correctness premise. It is not used by the encoder theorems.

```lean
import AspisX2.Funs

/-! Pool CoreArraySliceOps (HM-D): slice/array PartialEq::ne, from
ASPIS-POOL-EXTERNALS-TRUST-MAP-d634ff96a62.tsv (research 3dbb6b35d88).
The nightly-2026-09-17 Rust library/core/src/array/equality.rs:43-67
implements length-sensitive element inequality. This contract is only for u8;
it asserts no Aspis parsing or codec property. Pool names are resolved inside
AspisX2, independently of the verifier environment. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreArraySliceOps.poolSliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))

#print axioms AspisContracts.CoreArraySliceOps.poolSliceArrayNe
end AspisX2
```
