import AspisPoolRequestRoundtrip

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

/-- Forget abort/divergence and clean errors, retaining precisely successful
source returns. This is an observation of Result, not a codec hypothesis. -/
noncomputable def successfulOption {α ε : Type} (r : Result (core.result.Result α ε)) : Option α := by
  classical
  exact if h : ∃ a, r = .ok (.Ok a) then some h.choose else none

theorem successfulOption_some_iff {α ε : Type} (r : Result (core.result.Result α ε)) (a : α) :
    successfulOption r = some a ↔ r = .ok (.Ok a) := by
  classical
  by_cases h : ∃ a, r = .ok (.Ok a)
  · simp only [successfulOption, dif_pos h, Option.some.injEq]
    constructor
    · intro he
      simpa only [he] using h.choose_spec
    · intro he
      exact core.result.Result.Ok.inj (Result.ok_injective (h.choose_spec.symm.trans he))
  · constructor
    · intro he
      simp [successfulOption, h] at he
    · intro he
      exact False.elim (h ⟨a,he⟩)

/-- Replace only payout-visible fields in an otherwise fixed source context.
The model does not carry commitments or verifier bindings; the context retains
those fields. Amount conversion is partial at the actual u32 bound. -/
def rebindRequest (context : PoolV1PairForestTerminalRequestV1)
    (q : AspisPayout.Request (Array U8 32#usize)) : Option PoolV1PairForestTerminalRequestV1 :=
  match context.public with
  | .PrivateTransfer p =>
    some {context with «public» := .PrivateTransfer {p with pool := q.pool, deployment_domain := q.deployment}}
  | .Withdrawal p =>
    if h : q.amount < 2^32 then
      some {context with «public» := .Withdrawal {p with pool := q.pool, deployment_domain := q.deployment, destination_token_account := q.destination, amount := UScalar.ofNatCore (ty := .U32) q.amount h}}
    else none

/-- The actual source request codec viewed through the existing payout carrier.
The coherence filter rejects model fields the selected payment kind cannot
represent (transfer destination/amount and a mismatched withdrawal flag). -/
noncomputable def payoutEncode (context : PoolV1PairForestTerminalRequestV1)
    (q : AspisPayout.Request (Array U8 32#usize)) : Option (Array U8 388#usize) := by
  classical
  exact do
    let r ← rebindRequest context q
    if requestPayout r = q then successfulOption (encode_pool_v1_pair_forest_terminal_request_v1 r) else none

noncomputable def payoutDecode (b : Array U8 388#usize) :
    Option (AspisPayout.Request (Array U8 32#usize)) :=
  (successfulOption (decode_pool_v1_pair_forest_terminal_request_v1 (Array.to_slice b))).map requestPayout

/-- Exactly the p1 premise of the unchanged payout_bound, for the concrete
source-backed codec on the payout Request carrier. -/
theorem payout_codec_p1 (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (context : PoolV1PairForestTerminalRequestV1) :
    ∀ q b, payoutEncode context q = some b → payoutDecode b = some q := by
  classical
  intro q b h
  unfold payoutEncode at h
  cases hr : rebindRequest context q with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    change (if requestPayout r = q then successfulOption (encode_pool_v1_pair_forest_terminal_request_v1 r) else none) = some b at h
    split at h
    · rename_i hq
      have he := (successfulOption_some_iff _ _).mp h
      have hd := request_codec_roundtrip hne r b he
      have ho := (successfulOption_some_iff _ _).mpr hd
      simp only [payoutDecode, ho, Option.map_some, hq]
    · simp at h

theorem rebind_request_self (r : PoolV1PairForestTerminalRequestV1) :
    rebindRequest r (requestPayout r) = some r := by
  rcases r with ⟨profile, release, program, payment⟩
  cases payment with
  | PrivateTransfer p => rfl
  | Withdrawal p =>
    have hb : p.amount.val < 2^32 := p.amount.hBounds
    have he : UScalar.ofNatCore (ty := .U32) p.amount.val hb = p.amount := by
      apply UScalar.val_eq_imp
      rfl
    have hb' : p.amount.val < 4294967296 := hb
    simp [rebindRequest, requestPayout, hb', he]


/-- Specializing the context to the actual request preserves its exact encoded
bytes. This connects the carrier transport to the Pool's future dispatch proof. -/
theorem payout_encode_source (r : PoolV1PairForestTerminalRequestV1) (b : Array U8 388#usize) :
    payoutEncode r (requestPayout r) = some b ↔
      encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b) := by
  classical
  unfold payoutEncode
  rw [rebind_request_self]
  change (if requestPayout r = requestPayout r then successfulOption (encode_pool_v1_pair_forest_terminal_request_v1 r) else none) = some b ↔ _
  rw [if_pos rfl]
  exact successfulOption_some_iff _ _

#print axioms successfulOption_some_iff
#print axioms payout_codec_p1
#print axioms rebind_request_self
#print axioms payout_encode_source
end AspisRefine.Pool
