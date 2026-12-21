import funds2.RuntimeRows24

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24

abbrev AI := solana_account_info.AccountInfo
abbrev PK := solana_pubkey.Pubkey
noncomputable abbrev rt := processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

-- Invert one translated bind, retaining its argument and exact return value.
macro "takeCall " h:ident x:ident hx:ident : tactic =>
  `(tactic| (replace $h := (std_bind_eq_ok_iff _ _ _).mp $h
             obtain ⟨$x, $hx, $h⟩ := $h))

macro "takePair " h:ident x:ident hx:ident : tactic =>
  `(tactic| (replace $h := (std_bind_eq_ok_iff _ _ _).mp $h
             obtain ⟨⟨$x, ⟨⟩⟩, $hx, $h⟩ := $h))

macro "finishPair " h:ident hx:ident : tactic =>
  `(tactic| (have eq := congrArg Prod.fst (Result.ok_injective $h)
             exact Eq.trans $hx (congrArg Result.ok eq)))

macro "takeTry " h:ident x:ident hx:ident : tactic =>
  `(tactic| (
    takeCall $h r $hx
    rcases r with $x | e
    case Err =>
      rw [try_branch_err, bind_ok] at $h:ident
      takeCall $h z hz
      exact False.elim (from_residual_err_ne_ok _ e () (by finishPair $h hz))
    rw [try_branch_ok, bind_ok] at $h:ident))

variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}

theorem deposit_calls
    (h : process_pair_forest_deposit_w24 rt p a ix rent () = .ok (.Ok (), ())) :
    ∃ inputs native start expected plan updated adjusted page len mode,
      load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧
      plan_deposit_transfer_24 p a inputs start expected native rent = .ok (.Ok plan) ∧
      adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧
      settle_deposit_transfer_24 rt p () a start adjusted = .ok (.Ok (), ()) ∧
      write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) := by
  unfold process_pair_forest_deposit_w24 at h
  takeCall h r load
  cases r with
  | Err => cases Result.ok_injective h
  | Ok inputs =>
    takeCall h lane hl
    takeCall h page hp
    takeCall h native hn
    takeCall h r1 hm
    cases r1 with
    | Err => cases Result.ok_injective h
    | Ok v =>
      obtain ⟨mode, start, expected⟩ := v
      takeCall h r2 plan
      cases r2 with
      | Err => cases Result.ok_injective h
      | Ok pl =>
        takePair h r3 prep
        cases r3 with
        | Err => cases Result.ok_injective h
        | Ok v =>
          obtain ⟨idx, len, updated⟩ := v
          takeCall h r4 adj
          cases r4 with
          | Err => cases Result.ok_injective h
          | Ok adjusted =>
            takePair h r5 settle
            cases r5 with
            | Err => cases Result.ok_injective h
            | Ok u =>
              cases u
              takeCall h r6 write
              refine ⟨_, _, _, _, _, _, _, idx, len, mode, load, hn, plan, adj, settle, ?_⟩
              finishPair h write

def InitialWrites (a : Slice AI) : Prop :=
  ∃ c m ls, write_initialize_accounts_24 a c m ls = .ok (.Ok ())

theorem finalize_calls {init mint native vault payer sys}
    (h : finalize_initialize_w24 rt p a init mint native vault payer sys rent () =
      .ok (.Ok (), ())) : InitialWrites a := by
  unfold finalize_initialize_w24 at h
  takeCall h r plan
  cases r with
  | Err => cases Result.ok_injective h
  | Ok pl =>
    takeCall h bytes hb
    takeCall h enc he
    takeTry h image hi
    takeCall h lanes hl
    takePair h cr hc
    cases cr with
    | Err => cases Result.ok_injective h
    | Ok c =>
      takeCall h zero hz
      cases zero with
      | Err => cases Result.ok_injective h
      | Ok =>
        takeCall h w hw
        refine ⟨c, image, alloc.vec.Vec.deref lanes, ?_⟩
        finishPair h hw

theorem initialize_calls
    (h : process_pair_forest_initialize_w24 rt p a ix rent () = .ok (.Ok (), ())) :
    InitialWrites a := by
  unfold process_pair_forest_initialize_w24 at h
  takeTry h init hi
  takeCall h native hn
  split at h
  · takeTry h count hc
    takeTry h unique hu
    takeCall h payer hp
    takeCall h sys hs
    takeTry h check hcheck
    takeCall h mint hm
    exact finalize_calls h
  · takeTry h count hc
    takeTry h unique hu
    takeCall h payer hp
    takeCall h sys hs
    takeTry h check hcheck
    takeCall h token ht
    takeTry h tc htc
    takeCall h mint hm
    takeTry h mc hmc
    exact finalize_calls h

#print axioms initialize_calls
#print axioms deposit_calls
end V2.Funds5
