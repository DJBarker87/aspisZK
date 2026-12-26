import funds5.Decode
import funds3.Poseidon24Match
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24
variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}

open V2.Funds.BoundedCollision V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types

open aspis_statement.pool_v1.format aspis_statement.pool_v1.pair_forest_accounts

theorem passGuard {α : Type} {b : Prop} [Decidable b] {x y z : α}
    (h : (if b then x else y) = z) : (b ∧ x = z) ∨ (¬ b ∧ y = z) := by
  split at h
  · exact .inl ⟨by assumption,h⟩
  · exact .inr ⟨by assumption,h⟩

theorem identity_asset {s id}
    (h : decode_pool_identity_v1 s = .ok (.Ok id)) : id.asset_id.val < P24 := by
  unfold decode_pool_identity_v1 at h
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s0 hs0
  takeCall h s1 hs1
  takeCall h b hb
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h version hversion
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s2 hs2
  takeCall h s3 hs3
  takeCall h b1 hb1
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s4 hs4
  takeCall h s5 hs5
  takeCall h b2 hb2
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s6 hs6
  takeCall h r hr
  takeCall h a2 ha2
  takeCall h raw hraw
  rcases passGuard h with ⟨_, h⟩ | ⟨bound, h⟩
  · cases Result.ok_injective h
  takeCall h s7 hs7
  takeCall h r1 hr1
  takeCall h a3 ha3
  takeCall h s8 hs8
  takeCall h r2 hr2
  takeCall h a4 ha4
  takeCall h s9 hs9
  takeCall h r3 hr3
  takeCall h a5 ha5
  takeCall h s10 hs10
  takeCall h r4 hr4
  takeCall h a6 ha6
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  rw [← m31_P_val]
  exact Nat.lt_of_not_ge bound

theorem master_asset {s m}
    (h : decode_pool_v1_pair_forest_master_v1 s = .ok (.Ok m)) :
    m.identity.asset_id.val < P24 := by
  unfold decode_pool_v1_pair_forest_master_v1 at h
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s0 hs0
  takeCall h s1 hs1
  takeCall h b hb
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h i1 hi1
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h i2 hi2
  takeCall h i3 hi3
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h i4 hi4
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s2 hs2
  takeCall h b1 hb1
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s3 hs3
  takeCall h s4 hs4
  takeCall h b2 hb2
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s5 hs5
  takeCall h a1 ha1
  takeCall h s6 hs6
  takeCall h b3 hb3
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h i5 hi5
  split at h
  all_goals try cases Result.ok_injective h
  all_goals
    takeCall h i6 hi6
    takeCall h s7 hs7
    takeCall h raw hraw
    tryValue h identity hidentity
    takeCall h s8 hs8
    takeCall h r2 hr2
    tryValue h policy hpolicy
    takeCall h seqs hseqs
    takeCall h i7 hi7
    takeCall h i8 hi8
    takeCall h s9 hs9
    takeCall h r4 hr4
    takeCall h a2 ha2
    takeCall h i9 hi9
    tryValue h valid hvalid
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact identity_asset (hraw.trans (congrArg Result.ok (mapped_ok hidentity)))

#print axioms master_asset
end V2.Funds5
