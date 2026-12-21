import funds5.Selection
import funds5.Forest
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
open V2.Funds.DoubleSpend V2.Funds2.TheoremA5V2Pin2
variable {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}

def MarkerShape (p k : PK) (s : State) :=
  (s k).copied_owner = p ∧ (s k).copied_data.val.length = 48

theorem copied_shape {marker copy}
    (keys : PoolPubkeyEqRow)
    (h : classify_marker_copy_24 p marker copy = .ok (.Ok .PopulateProgramOwnedZeroed)) :
    copy.copied_owner = p ∧ copy.copied_data.val.length = 48 := by
  unfold classify_marker_copy_24 at h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  case inr => rejectValue h
  takeCall h b hb
  rcases passGuard h with ⟨eq,h⟩ | ⟨_,h⟩
  case inr =>
    takeCall h sys hs
    takeCall h b1 h1
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    case inr => rejectValue h
    takeCall h b2 h2
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    · cases Result.ok_injective h
    · rejectValue h
  rw [eq] at hb
  takeCall h size hs
  rw [nullifier_marker_24_bytes_eq_48] at hs
  cases Result.ok_injective hs
  rcases passGuard h with ⟨_,h⟩ | ⟨len,h⟩
  · rejectValue h
  have size : alloc.vec.Vec.len copy.copied_data = 48#usize := by
    simpa only [bne_iff_ne,not_not] using len
  exact ⟨(pubkey_eq_true_iff keys _ _).mp hb,congrArg UScalar.val size⟩

theorem existing_shape {marker}
    (keys : PoolPubkeyEqRow) (row : PoolBorrowCarried24 cb rb)
    (ma : AccountMatchesState24 cb cl pre marker)
    (h : classify_marker_24 p marker = .ok (.Ok .PopulateProgramOwnedZeroed)) :
    MarkerShape p marker.key pre := by
  unfold classify_marker_24 at h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  case inr => rejectValue h
  takeCall h b hb
  rcases passGuard h with ⟨eq,h⟩ | ⟨_,h⟩
  case inr =>
    takeCall h sys hs
    takeCall h b1 h1
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    case inr => rejectValue h
    takeCall h b2 h2
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    · cases Result.ok_injective h
    · rejectValue h
  rw [eq] at hb
  takeCall h data hd
  obtain ⟨r,back⟩ := data
  rcases r with ref | err
  case Err => cases Result.ok_injective h
  takeCall h bytes hr
  takeCall h size hs
  rw [nullifier_marker_24_bytes_eq_48] at hs
  cases Result.ok_injective hs
  rcases passGuard h with ⟨_,h⟩ | ⟨len,h⟩
  · rejectValue h
  have size : Slice.len bytes = 48#usize := by simpa only [bne_iff_ne,not_not] using len
  have val := congrArg UScalar.val size
  rw [Slice.len_val,row.2.1 _ _ hr,row.1 _ _ _ hd] at val
  change (cb marker.data).val.length = 48 at val
  rw [ma.2.2] at val
  exact ⟨ma.1.symm.trans ((pubkey_eq_true_iff keys _ _).mp hb),val⟩

-- Identify the exact readback occurrence, including its selected account.
structure SignedEnd (marker : AI) (copy : account_write.AccountCopyV1) where
  inst : solana_instruction.Instruction
  infos : Slice AI
  seeds : Slice (Slice (Slice U8))
  invoke : rt.invoke_signed_copy_v1 () inst infos seeds 1#usize = .ok (.Ok copy, ())
  select : Slice.index_usize infos 1#usize = .ok marker

macro "extractTry " h:ident x:ident hx:ident : tactic =>
  `(tactic| (
    takeCall $h r $hx
    rcases r with $x | e
    case Err =>
      rw [try_branch_err, bind_ok] at $h:ident
      takeCall $h z hz
      exact False.elim (from_residual_err_ne_ok _ e _ (Eq.trans hz (congrArg Result.ok (Prod.mk.inj (Result.ok_injective $h)).1)))
    rw [try_branch_ok, bind_ok] at $h:ident))
macro "extractTryPair " h:ident x:ident hx:ident : tactic =>
  `(tactic| (
    takePair $h r $hx
    takeCall $h cf hcf
    rcases r with $x | e
    case Err =>
      rw [try_branch_err] at hcf
      rw [(Result.ok_injective hcf).symm] at $h:ident
      takeCall $h z hz
      exact False.elim (from_residual_err_ne_ok _ e _ (Eq.trans hz (congrArg Result.ok (Prod.mk.inj (Result.ok_injective $h)).1)))
    rw [try_branch_ok] at hcf
    rw [(Result.ok_injective hcf).symm] at $h:ident))

theorem last_call {payer marker m seed sys size seeds copy}
    (clones : PoolAccountInfoCloneRow24)
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 rt () payer marker m seed sys
      size p seeds rent = .ok (.Ok copy, ())) : Nonempty (SignedEnd marker copy) := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1 at h
  extractTry h pair hp
  obtain ⟨req,lam⟩ := pair
  takeCall h c0 hc0
  obtain ⟨ai0,bk0⟩ := c0
  takeCall h c1 hc1
  obtain ⟨ai1,bk1⟩ := c1
  takeCall h c2 hc2
  obtain ⟨ai2,bk2⟩ := c2
  takeCall h c3 hc3
  obtain ⟨ai3,bk3⟩ := c3
  have idx : Slice.index_usize (Array.to_slice (Array.make 4#usize [ai0,ai1,ai2,ai3])) 1#usize =
      .ok marker := by rw [clones _ _ _ hc1]; rfl
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · takeCall h n hn
    takeCall h inst hi
    rw [result_lift_eq_ok,bind_ok,result_lift_eq_ok,bind_ok] at h
    exact ⟨⟨_,_,_,h,idx⟩⟩
  · takeCall h deficit hd
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    · takeCall h trans ht
      takeCall h infos hf
      extractTryPair h sent hs
      takeCall h n hn
      takeCall h alloc ha
      takeCall h a1 h1
      takeCall h a2 h2
      extractTryPair h created hc
      takeCall h inst hi
      rw [result_lift_eq_ok,bind_ok,result_lift_eq_ok,bind_ok] at h
      exact ⟨⟨_,_,_,h,idx⟩⟩
    · takeCall h n hn
      takeCall h alloc ha
      takeCall h a1 h1
      takeCall h a2 h2
      extractTryPair h created hc
      takeCall h inst hi
      rw [result_lift_eq_ok,bind_ok,result_lift_eq_ok,bind_ok] at h
      exact ⟨⟨_,_,_,h,idx⟩⟩

-- For an already allocated marker there is no signed CPI. Otherwise
-- request readback only for the selected account of the last signed call.
inductive Preparation (p : PK) (pre : State) (marker : AI) : Type where
  | existing (h : MarkerShape p marker.key pre)
  | fresh (copy : account_write.AccountCopyV1) (call : SignedEnd marker copy)
      (owner : copy.copied_owner = p) (len : copy.copied_data.val.length = 48)

def Preparation.read {marker} (prep : Preparation p pre marker) (s : State) : Prop :=
  match prep with
  | .existing _ => s = pre
  | .fresh copy call _ _ => ∀ ai, Slice.index_usize call.infos 1#usize = .ok ai →
      SignedCopyCpiReadbackRow24 s ai.key copy

theorem prepared_shape {marker} {event : Preparation p pre marker}
    (read : event.read post) : MarkerShape p marker.key post := by
  cases event with
  | existing h => exact (show post = pre from read).symm ▸ h
  | fresh copy call owner len =>
    have eq : copy = post marker.key := read _ call.select
    unfold MarkerShape
    rw [← eq]; exact ⟨owner,len⟩

theorem prepared {m mint bump nf payer marker sys len}
    (keys : PoolPubkeyEqRow) (row : PoolBorrowCarried24 cb rb)
    (clones : PoolAccountInfoCloneRow24) (ma : AccountMatchesState24 cb cl pre marker)
    (h : prepare_marker_account_24 rt () p m mint bump nf payer marker sys rent = .ok (.Ok len,())) :
    Nonempty (Preparation p pre marker) := by
  unfold prepare_marker_account_24 at h
  extractTry h pair hp
  obtain ⟨address,seed⟩ := pair
  takeCall h b hb
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectPair h
  takeCall h b1 hb1
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectPair h
  extractTry h mode hm
  takeCall h b2 hb2
  rcases passGuard h with ⟨fresh,h⟩ | ⟨old,h⟩
  · takeCall h s hs
    takeCall h s1 hs1
    takeCall h seeds hseeds
    extractTry h str hstr
    takeCall h size hsize
    extractTryPair h copy hc
    extractTry h checked hcheck
    takeCall h b3 hb3
    rcases passGuard h with ⟨_,h⟩ | ⟨good,h⟩
    · rejectPair h
    obtain ⟨call⟩ := last_call clones hc
    cases checked with
    | CreateOrAllocateSystemOwned =>
      unfold core.cmp.PartialEq.ne.trait_default at hb3
      takeCall hb3 eq he
      have different : eq = false := by
        rw [← Result.ok_injective he]
        simp [MarkerPrep24.read_discriminant]
      rw [different] at hb3
      have yes : b3 = true := (Result.ok_injective hb3).symm
      exact False.elim (good yes)
    | PopulateProgramOwnedZeroed =>
      have shape := copied_shape keys hcheck
      exact ⟨.fresh copy call shape.1 shape.2⟩
  · cases mode with
    | CreateOrAllocateSystemOwned =>
      have yes : b2 = true := by rw [← Result.ok_injective hb2]; simp
      exact False.elim (old yes)
    | PopulateProgramOwnedZeroed => exact ⟨.existing (existing_shape keys row ma hm)⟩

#print axioms prepared
#print axioms prepared_shape
#print axioms existing_shape
#print axioms copied_shape
#print axioms last_call
end V2.Funds5
