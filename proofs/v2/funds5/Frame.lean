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

open scoped Classical
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.nullifier_marker

-- Other native V2 pools have the same processor. Use the refinement for
-- the pool that did execute, tracking all our vaults in its list as well.
theorem other_native {system key kind}
    (sdk : AdoptedV1SdkRows24 p system cb rb cl)
    (cluster : ClusterRentMinRow24 rent nv.rentMin)
    (pos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (distinct : ∀ v ∈ vs, v.vaultKey ≠ nv.vaultKey)
    (root : RefinedRootWitness24 p key (nv :: vs) nv enc cb rb cl rent pre post kind) :
    OtherPoolOrV1FrameOpenPremise p vs pre post := by
  have sep : ∀ v ∈ nv :: vs, v ≠ nv → v.vaultKey ≠ nv.vaultKey := by
    intro v mem ne
    exact distinct v ((List.mem_cons.mp mem).resolve_left ne)
  let r := refinedRoot_to_wholeProcessorRoot24 sdk cluster pos sep ⟨pre,post,kind,root⟩
  constructor
  · have markers := r.hMarker
    split at markers
    · obtain ⟨_,_,_,_,keep⟩ := markers
      exact keep
    · exact markers
  · intro v mem safe
    have ne : v ≠ nv := fun eq => distinct v mem (congrArg NativeVaultSpec24.vaultKey eq)
    obtain ⟨last,h⟩ := r.hVaults v (List.mem_cons_of_mem _ mem) safe
    rw [ite_eq_right ne] at h
    exact ⟨last,h⟩

-- Widths of the direct V1 writes in AspisV2Pool/Funs.lean:20677-20692,
-- 20824, 27769-27777, 30676-30756 and 33261-33267.
inductive V1Width : Usize → Prop where
  | master : V1Width POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
  | checkpoint : V1Width POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
  | marker : V1Width POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
  | lane {n} (ok : POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok n) : V1Width n
  | one {n} (ok : history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES = .ok n) : V1Width n
  | two {n} (ok : history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES = .ok n) : V1Width n

private theorem usize_mul_eq_ok (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = Result.ok z := by
  have hmax : x.val * y.val ≤ Usize.max := by scalar_tac
  have hspec := Usize.mul_spec (x := x) (y := y) hmax
  cases hx : (x * y : Result Usize).match with
  | ok w =>
    have hw : (x * y : Result Usize) = Result.ok w := Result.match.isOk.mp hx
    rw [hw, WP.spec_ok] at hspec
    have hEq : w = z := UScalar.eq_of_val_eq (by omega)
    rwa [hEq] at hw
  | vis e k =>
    have hw : (x * y : Result Usize) = Result.vis e k := Result.match.isVis.mp hx
    rw [hw] at hspec; simp at hspec
  | div =>
    have hw : (x * y : Result Usize) = Result.div := Result.match.isDiv.mp hx
    rw [hw] at hspec; simp at hspec


open aspis_statement.pool_v1.incremental_merkle aspis_statement.pool_v1.format

theorem v1_width {hi} (h : V1Width hi) : 48 < hi.val := by
  cases h with
  | master => unfold POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES; decide
  | checkpoint => unfold POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES; decide
  | marker => unfold POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES; decide
  | lane ok =>
    unfold POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES at ok
    unfold POOL_V1_TREE_STATE_ACCOUNT_BYTES POOL_V1_TREE_STATE_HEADER_BYTES
      POOL_V1_TREE_DEPTH POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES at ok
    rw [usize_mul_eq_ok 32#usize 20#usize 640#usize (by decide),bind_ok,
        usize_add_eq_ok 48#usize 640#usize 688#usize (by decide),bind_ok,
        usize_add_eq_ok 80#usize 688#usize 768#usize (by decide)] at ok
    cases Result.ok_injective ok; decide
  | one ok =>
    unfold history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES history.PAGE_ROOTS_OFFSET at ok
    rw [usize_add_eq_ok 64#usize 32#usize 96#usize (by decide)] at ok
    cases Result.ok_injective ok; decide
  | two ok =>
    unfold history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES history.PAGE_ROOTS_OFFSET at ok
    rw [usize_add_eq_ok 64#usize 64#usize 128#usize (by decide)] at ok
    cases Result.ok_injective ok; decide

theorem v1_fixed {ai hi b} (width : V1Width hi)
    (eff : WriteAccountDataEffect24 pre post ai 0#usize hi b) :
    FramedActions p vs pre post :=
  .write eff (by have := v1_width width; omega) (.inl (v1_width width))

theorem v1_append {ai header root append mid}
    (make : history.root_page_append_one_v1 header root = .ok append)
    (e : WriteAccountDataEffect24 pre mid ai append.root_start append.root_end
      (Array.to_slice append.root_bytes))
    (f : WriteAccountDataEffect24 mid post ai append.filled_start append.filled_end
      (Array.to_slice append.filled_bytes)) :
    FramedActions p vs pre post := by
  have stop : append.filled_end = 58#usize := by
    unfold history.root_page_append_one_v1 at make
    takeCall make i hi
    takeCall make i1 hi1
    takeCall make start hs
    takeCall make past hp
    takeCall make encoded he
    takeCall make filled hf
    takeCall make bytes hb
    rw [← Result.ok_injective make]
  have big : 48 < append.filled_end.val := by rw [stop]; decide
  have midLen := f.2.1
  have copy := e
  obtain ⟨ord,fit,count,_,_,bytes,_⟩ := copy
  rw [bytes,spliceBytes_length (by omega)] at midLen
  have len : (Array.to_slice append.root_bytes).val.length = 32 := by simp [Array.to_slice,Slice.from_val]
  exact .seq (.write e (by omega) (.inr (.inl (by omega))))
    (.write f (by omega) (.inl big))

#print axioms other_native
#print axioms v1_width
#print axioms v1_append
end V2.Funds5
