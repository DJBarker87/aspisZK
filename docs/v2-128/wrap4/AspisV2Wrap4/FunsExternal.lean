-- Hand-wired external functions for AspisV2Wrap4 (zero new axioms).
-- Every declaration lives in `namespace AspisV2Wrap4` and forwards directly to
-- pinned V2-PIN-5 `AspisV2` (323ccaad) and `AspisV2Prover` (6dd16b61), or provides
-- an exact pure Lean definition for the three Rust stdlib helpers (`Option::eq`,
-- `Result::is_err`, `Vec::pop`).
module
public import Aeneas
public import AspisV2Wrap4.Types
public import AspisV2.Funs
public import AspisV2Prover.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace AspisV2Wrap4

/-- Structural conversion from `AspisV2Wrap4` statement to pinned `AspisV2` verifier statement. -/
def toVerifierPayment (p : aspis_statement.pool_v1.f5w24_types.PaymentPublic24) :
    _root_.AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24 :=
  match p with
  | .PrivateTransfer t =>
    .PrivateTransfer
      { pool := t.pool
        deployment_domain := t.deployment_domain
        anchor_sequence := t.anchor_sequence
        anchor_root := t.anchor_root
        nullifier := t.nullifier
        asset_id := t.asset_id
        recipient_commitment := t.recipient_commitment
        change_commitment := t.change_commitment
        fee_amount := t.fee_amount
        fee_payout_token_account := t.fee_payout_token_account
        delivery_digest := t.delivery_digest }
  | .Withdrawal w =>
    .Withdrawal
      { pool := w.pool
        deployment_domain := w.deployment_domain
        anchor_sequence := w.anchor_sequence
        anchor_root := w.anchor_root
        nullifier := w.nullifier
        asset_id := w.asset_id
        amount := w.amount
        destination_token_account := w.destination_token_account
        change_commitment := w.change_commitment
        fee_amount := w.fee_amount
        fee_payout_token_account := w.fee_payout_token_account
        delivery_digest := w.delivery_digest }

def toVerifierStatement (s : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24) :
    _root_.AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24 :=
  { payment := toVerifierPayment s.payment
    transition :=
      { live_snapshot :=
          { pool := s.transition.live_snapshot.pool
            deployment_domain := s.transition.live_snapshot.deployment_domain
            sequence := s.transition.live_snapshot.sequence
            next_pair_index := s.transition.live_snapshot.next_pair_index
            current_root := s.transition.live_snapshot.current_root
            frontier := s.transition.live_snapshot.frontier }
        candidate_afterstate :=
          { next_pair_index := s.transition.candidate_afterstate.next_pair_index
            next_root := s.transition.candidate_afterstate.next_root
            next_frontier := s.transition.candidate_afterstate.next_frontier }
        output_lane := s.transition.output_lane
        checkpoint_sequence := s.transition.checkpoint_sequence } }

def toVerifierDigest32 {H : Type _} (inst : aspis_core.digest.Digest32 H) :
    _root_.AspisV2.aspis_core.digest.Digest32 H :=
  { coremarkerCopyInst := inst.coremarkerCopyInst
    digest := inst.digest
    digest_into := inst.digest_into }

def fromVerifierError (e : _root_.AspisV2.aspis_r1_cost_probe.verifier.Error) :
    aspis_r1_cost_probe.verifier.Error :=
  match e with
  | .Parse => .Parse
  | .Semantic => .Semantic
  | .Transcript => .Transcript
  | .Relation => .Relation
  | .Merkle => .Merkle
  | .Query => .Query
  | .Checkpoint => .Checkpoint
  | .Allocation => .Allocation

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::ne] — forwarded to AspisV2. -/
def Slice.Insts.CoreCmpPartialEqArray.ne
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  _root_.Slice.Insts.CoreCmpPartialEqArray.ne cmpPartialEqInst s a

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::eq] — forwarded to AspisV2. -/
def Slice.Insts.CoreCmpPartialEqArray.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  _root_.Slice.Insts.CoreCmpPartialEqArray.eq cmpPartialEqInst s a

/-- [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq] -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T)
  (x y : Option T) : Result Bool :=
  match x, y with
  | none, none => .ok true
  | some a, some b => cmpPartialEqInst.eq a b
  | _, _ => .ok false

/-- [core::result::{core::result::Result<T, E>}::is_err] -/
def core.result.Result.is_err
  {T : Type _} {E : Type _} (r : core.result.Result T E) : Result Bool :=
  match r with
  | .Ok _ => .ok false
  | .Err _ => .ok true

/-- [alloc::vec::{alloc::vec::Vec<T>}::pop] -/
def alloc.vec.Vec.pop
  {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) :
  Result ((Option T) × (alloc.vec.Vec T)) :=
  match h : v.val.reverse with
  | [] => .ok (none, v)
  | last :: restRev =>
    let rest := restRev.reverse
    have hlen : rest.length ≤ Usize.max := by
      have h1 : v.val.length = (last :: restRev).length := by
        rw [← List.length_reverse, h]
      have h2 : rest.length < v.val.length := by
        simp [rest, h1]
      have hv : v.val.length ≤ Usize.max := v.property
      omega
    .ok (some last, alloc.vec.Vec.from rest hlen)

/-- [aspis_prover::host_hashv] — forwarded directly to pinned V2-PIN-5 AspisV2Prover (`6dd16b61`). -/
noncomputable def aspis_prover.host_hashv (inputs : Slice (Slice Std.U8)) :
  Result (Array Std.U8 32#usize) :=
  _root_.aspis_prover.host_hashv inputs

/-- [aspis_r1_cost_probe::f5w24_format::GEOMETRY_BYTES] — forwarded to pinned AspisV2. -/
def aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES : Result Std.Usize :=
  _root_.AspisV2.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES

/-- [aspis_r1_cost_probe::f5w24_format::OFF_GEOMETRY] — forwarded to pinned AspisV2. -/
def aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY : Result Std.Usize :=
  _root_.AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY

/-- [aspis_r1_cost_probe::f5w24_one_tx::verify_unobserved] — forwarded directly to pinned
    V2-PIN-5 `AspisV2` verifier `verify_unobserved_with_slices (slices := none)` (`323ccaad`). -/
noncomputable def aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (stmt : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (proof : Slice Std.U8) (hash : H) :
  Result (core.result.Result Unit aspis_r1_cost_probe.verifier.Error) := do
  let r ← _root_.AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
    (toVerifierDigest32 aspis_coredigestDigest32Inst) (toVerifierStatement stmt) none proof hash
  match r with
  | .Ok () => ok (.Ok ())
  | .Err e => ok (.Err (fromVerifierError e))

/-- [getrandom#2::fill] — forwarded to pinned AspisV2Prover getrandom::fill. -/
noncomputable def getrandom_2.fill (dest : Slice Std.U8) :
  Result ((core.result.Result Unit getrandom_2.error.Error) × (Slice Std.U8)) :=
  _root_.getrandom.fill dest

/-- [zeroize::{impl zeroize::Zeroize for Z}::zeroize] — forwarded to pinned AspisV2Prover. -/
noncomputable def zeroize.Zeroize.Blanket.zeroize
  {Z : Type _} (DefaultIsZeroesInst : zeroize.DefaultIsZeroes Z) (x : Z) : Result Z :=
  _root_.zeroize.Zeroize.Blanket.zeroize
    { coremarkerCopyInst := DefaultIsZeroesInst.coremarkerCopyInst
      coredefaultDefaultInst := DefaultIsZeroesInst.coredefaultDefaultInst } x

/-- [zeroize::{impl zeroize::Zeroize for [Z; N]}::zeroize] — forwarded to pinned AspisV2Prover. -/
noncomputable def Array.Insts.ZeroizeZeroize.zeroize
  {Z : Type _} {N : Std.Usize} (ZeroizeInst : zeroize.Zeroize Z) (x : Array Z N) :
  Result (Array Z N) :=
  _root_.Array.Insts.ZeroizeZeroize.zeroize
    { zeroize := ZeroizeInst.zeroize } x

end AspisV2Wrap4
