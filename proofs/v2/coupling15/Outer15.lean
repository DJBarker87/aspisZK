import Spend15
noncomputable section
namespace V2.Coupling.Fifteen.Pool
open Aeneas Aeneas.Std Sound.RO Sound.RO.Exchange Refine Settlement History
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10
open AspisV2Pool pair_forest_w24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem delivery (s : Slice U8) (p : Block) (w : Bool) (d : Block)
    (ok : pair_forest.check_delivery_carrier_bytes_v1 s p w d = .ok (.Ok ())) :
    ∃ a, inspect15 s p w d = .ok (.Ok a) ∧ check15 d a = .ok (.Ok ()) := by
  rw [show pair_forest.check_delivery_carrier_bytes_v1 s p w d = _ from carrier s p w d] at ok
  obtain ⟨u,h,e⟩ := V2.Prover8.Term.bind_result ok
  cases u with
  | Err => cases Result.ok_injective e
  | Ok a => exact ⟨a,h,e⟩

variable (H : MultiRho3.Hash) (sha : SHA (block ∘ H)) (spec : agrees H)
variable {p sys : PK} {v : Vault} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  {rb : PoolRefBytes24} {s t : Funds5P.State} {q : Query}

def reply (a : Slices) := (a,block (H (keyBytes a)))

include sha spec in
theorem spend (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (step : processAtW24 p v cb cl s t (.spend q))
    (data : Slice U8) (pid : Block) (w : Bool) (d : Block)
    (ok : pair_forest.check_delivery_carrier_bytes_v1 data pid w d = .ok (.Ok ()))
    (m : solana_pubkey.Pubkey) (nf : Array U8 40#usize) (u : Slice U8)
    (pub : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref m = .ok u)
    (profile rel pool domain : Block) (lane : U8) (cp live : U64) (pay : Array U8 316#usize) :
    let b := markerKey u nf
    let k := bindingKey profile rel pool domain lane cp live pay
    ∃ a l, inspect15 data pid w d = .ok (.Ok a) ∧ check15 d a = .ok (.Ok ()) ∧
      pool_v1_pair_forest_marker_seed_24 m nf =
        nullifier.pack_pool_v1_pair_forest_marker_seed_v1 (reply H b).2 ∧
      AspisV2.r1_pool_adapter_w24.binding_24 profile rel pool domain lane cp live pay =
        .ok (reply H k).2 ∧
      binding_24 profile rel pool domain lane cp live (Array.to_slice pay) = .ok (reply H k).2 ∧
      let rs := reply H a :: reply H b :: (l ++ [reply H k,reply H k])
      Rows p sys v cb cl s t [.spend q] rs 1 ∧ supplied rs := by
  intro b k
  obtain ⟨a,ha,hc⟩ := delivery data pid w d ok
  obtain ⟨c,l,inv,run,io,_⟩ := accepted H sha sdk step
  obtain ⟨left,right⟩ := bindings H sha spec profile rel pool domain lane cp live pay
  refine ⟨a,l,ha,hc,marker H spec m nf u pub,left,right,
    ?_,?_⟩
  · let recd : Complete q := ⟨reply H a,reply H b,c,reply H k,reply H k,l,inv,run⟩
    have h := Rows.spend (sys := sys) recd step (.nil _)
    rw [List.append_nil] at h
    exact h
  simp only [supplied,List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,and_true]
  exact ⟨.inl (spec a),.inl (spec b),io,.inr (sha k),.inl (spec k)⟩
#print axioms delivery
#print axioms spend
end V2.Coupling.Fifteen.Pool
