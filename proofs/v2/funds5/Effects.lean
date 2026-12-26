import funds5.Payment
import funds4.NativePoolHandlers24
import funds5.Salt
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
open V2.Funds.UtxoConservation24 V2.Funds.MerkleForest24
open V2.Funds3.WholeDispatch24 V2.Funds4.NativePoolHandlers24
open V2.Funds2.VaultCustody24 V2.Funds2.MarkerUniqueness24

abbrev State := PhysicalAccountState24

-- Each implication concerns a specified call occurrence and two adjacent
-- states. No universal post-state semantics is imposed on a pure Result.
def WriteAt (s t : State) (ai : AI) (lo hi : Usize) (bytes : Slice U8) : Prop :=
  account_write.write_account_data_v1 ai lo hi bytes = .ok (.Ok ()) →
    WriteAccountDataEffect24 s t ai lo hi bytes

def PageSteps (s t : State) (page : AI) : RootPageWrite24 → Prop
  | .OneRootPrefix b => WriteAt s t page 0#usize 104#usize (Array.to_slice b)
  | .TwoRootPrefix b => WriteAt s t page 0#usize 144#usize (Array.to_slice b)
  | .AppendOne start b count =>
    ∃ u, WriteAt s u page start (Usize.wrapping_add start 40#usize) (Array.to_slice b) ∧
         WriteAt u t page 56#usize 58#usize (Array.to_slice count)

theorem page_effect {page w s t}
    (h : write_root_page_24 page w = .ok (.Ok ())) (exec : PageSteps s t page w) :
    WriteRootPageEffectLink24 page w s t := by
  cases w with
  | OneRootPrefix b =>
    unfold write_root_page_24 at h
    dsimp only at h
    rw [result_lift_eq_ok,bind_ok,page_one_root_prefix_24_eq,bind_ok] at h
    exact exec h
  | TwoRootPrefix b =>
    unfold write_root_page_24 at h
    dsimp only at h
    rw [result_lift_eq_ok,bind_ok,page_two_root_prefix_24_eq,bind_ok] at h
    exact exec h
  | AppendOne start b count =>
    unfold write_root_page_24 aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES at h
    dsimp only at h
    rw [result_lift_eq_ok,bind_ok,result_lift_eq_ok,bind_ok] at h
    takeCall h r hr
    rcases r with ⟨⟩ | err
    case Err => cases Result.ok_injective h
    dsimp only at h
    rw [result_lift_eq_ok,bind_ok,page_filled_offset_eq] at h
    obtain ⟨u,first,second⟩ := exec
    exact ⟨u,first hr,second h⟩

def TransferAt (a : Slice AI) (i j : Usize) (s t : State) (n : U64) : Prop :=
  ∀ src dst, Slice.index_usize a i = .ok src → Slice.index_usize a j = .ok dst →
    account_write.transfer_lamports_v1 src dst n = .ok (.Ok ()) →
    TransferLamportsEffect24 s t src dst n

def DebitStep (a : Slice AI) (i j : Usize) (s t : State) : Option CustodyPlan24 → Prop
  | none => t = s
  | some (.Native plan) => TransferAt a i j s t plan.amount
  | some (.Spl _) => False

def DebitSteps (a : Slice AI) (i : Usize) (wd : Bool) (w f : Option CustodyPlan24)
    (s t : State) : Prop :=
  ∃ u, DebitStep a i (Usize.wrapping_add i 1#usize) s u w ∧
    DebitStep a i (if wd then Usize.wrapping_add i 2#usize else Usize.wrapping_add i 1#usize) u t f

theorem custody_effect {m i wd w f s t}
    (h : settle_custody_w24 a m i wd w f = .ok (.Ok ())) (exec : DebitSteps a i wd w f s t) :
    SettleCustodyNativeEffectLink24 a i wd w f s t := by
  obtain ⟨u,hw,hf⟩ := exec
  rcases w with _ | (_ | wp)
  · change u = s at hw
    subst u
    rcases f with _ | (_ | fp)
    · exact hf
    · exact False.elim hf
    · obtain ⟨v,d,hv,hd,pay⟩ := settle_custody_w24_none_native_unfold _ _ _ _ _ h
      exact ⟨v,d,hv,hd,hf v d hv hd pay⟩
  · exact False.elim hw
  · rcases f with _ | (_ | fp)
    · change t = u at hf
      subst u
      obtain ⟨v,d,hv,hd,pay⟩ := settle_custody_w24_native_none_unfold _ _ _ _ _ h
      exact ⟨v,d,hv,hd,hw v d hv hd pay⟩
    · exact False.elim hf
    · obtain ⟨v,d,r,hv,hd,hr,pay,fee⟩ := settle_custody_w24_native_native_unfold _ _ _ _ _ _ h
      exact ⟨v,d,r,u,hv,hd,hr,hw v d hv hd pay,hf v r hv hr fee⟩

-- Discharge the old frame predicate by induction over individual actions.
-- Short writes require a length other than 48, or an unoccupied target.
inductive FramedActions (p : PK) (vs : List NativeVaultSpec24) : State → State → Prop where
  | refl (s) : FramedActions p vs s s
  | external {s t} (e : AtomPoolOwnerWriteRow24 p s t) : FramedActions p vs s t
  | write {s t ai lo hi b} (e : WriteAccountDataEffect24 s t ai lo hi b)
      (positive : 0 < hi.val) (sep : 48 < hi.val ∨ (s ai.key).copied_data.val.length ≠ 48 ∨
        ¬ MarkerOccupied24 p s ai.key) : FramedActions p vs s t
  | pay {s t src dst n} (e : TransferLamportsEffect24 s t src dst n)
      (other : ∀ v ∈ vs, v.vaultKey ≠ src.key) : FramedActions p vs s t
  | seq {s u t} (first : FramedActions p vs s u) (second : FramedActions p vs u t) :
      FramedActions p vs s t

theorem other_frame {vs s t} (steps : FramedActions p vs s t) :
    OtherPoolOrV1FrameOpenPremise p vs s t := by
  induction steps with
  | refl => exact ⟨fun _ h => h,fun _ _ h => ⟨h,le_rfl⟩⟩
  | external e => exact ⟨fun _ => markerOccupied_preserved_nonPool e,
      fun _ _ => nativeVault_preserved_nonPool e⟩
  | write e pos sep =>
    constructor
    · intro k live
      rcases sep with big | len | empty
      · exact write_gt48_preserves_markerOccupied big e live
      · exact markerOccupied_preserved_other_write e (fun eq => len (eq ▸ live.2.1)) live
      · exact markerOccupied_preserved_other_write e (fun eq => empty (eq ▸ live)) live
    · intro v _ safe
      obtain ⟨safe',eq⟩ := write_pos_preserves_nativeVault pos e safe
      exact ⟨safe',by rw [eq]⟩
  | pay e other => exact ⟨fun _ => markerOccupied_preserved_transfer_lamports e,
      fun v mem => transfer_lamports_preserves_other_nativeVault e (other v mem)⟩
  | seq _ _ first second =>
    refine ⟨fun k live => second.1 k (first.1 k live),?_⟩
    intro v mem safe
    obtain ⟨mid,inc⟩ := first.2 v mem safe
    obtain ⟨last,inc'⟩ := second.2 v mem mid
    exact ⟨last,le_trans inc inc'⟩

#print axioms page_effect
#print axioms custody_effect
#print axioms other_frame
end V2.Funds5
