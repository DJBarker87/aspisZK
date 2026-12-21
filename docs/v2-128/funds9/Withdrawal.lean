import Bytes
import Canonical
import Sequence

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace V2.Funds9.Sample
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds3.WholeDispatch24
open V2.Funds5 V2.Funds5P V2.Funds5P.InitState

theorem lane : pair_forest_output_lane_24 nf = .ok (.Ok 3#u8) := by
  have can : aspis_statement.poseidon24.digest24_canonical nf = .ok true := by
    apply digest24_canonical_of_lt
    intro k hk m eq
    have mem := List.mem_of_getElem? eq
    simp only [nf,Array.make_val,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  unfold pair_forest_output_lane_24
  rw [can,bind_ok,ite_eq_left rfl,array_index_usize_eq nf 0#usize 2109873211#u32 rfl,bind_ok]
  rw [result_lift_eq_ok,bind_ok,result_lift_eq_ok,bind_ok]
  exact congrArg Result.ok (congrArg core.result.Result.Ok (by decide))

theorem page_size : ROOT_PAGE_24_ACCOUNT_BYTES = .ok 5184#usize := by
  unfold ROOT_PAGE_24_ACCOUNT_BYTES ROOT_PAGE_24_CAPACITY ROOT_PAGE_24_CAPACITY_LOG2
    ROOT_PAGE_24_HEADER_BYTES aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  have shift : (1#usize <<< 7#u8) = .ok 128#usize := by
    change UScalar.shiftLeft 1#usize 7#u8 = .ok 128#usize
    unfold UScalar.shiftLeft
    have bits : (7#u8).val < UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    rw [ite_eq_left bits]
    congr 1
    apply UScalar.eq_of_val_eq
    change ((1#usize).bv <<< (7#u8).val).toNat = 128
    rw [BitVec.toNat_shiftLeft]
    apply Nat.mod_eq_of_lt
    change 128 < 2 ^ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [shift,bind_ok]
  have mul := Usize.mul_spec (x := 40#usize) (y := 128#usize) (by scalar_tac)
  cases h : (40#usize * 128#usize : Result Usize).match with
  | ok z =>
    have hz := Result.match.isOk.mp h
    rw [hz, WP.spec_ok] at mul
    have eqn : (40#usize).val * (128#usize).val = (5120#usize).val := by decide
    have eq : z = 5120#usize := UScalar.eq_of_val_eq (by omega)
    rw [hz,eq,bind_ok]
    exact usize_add_eq_ok _ _ _ (by decide)
  | vis e k =>
    rw [Result.match.isVis.mp h] at mul
    simp at mul
  | div =>
    rw [Result.match.isDiv.mp h] at mul
    simp at mul

theorem request_fields :
    classifyPoolMagic request.to_slice = .asq2 ∧
    request.val[104]? = some 3#u8 ∧
    (request.val.drop 8).take 32 = AspisV2.r1_pool_adapter_w24.PROFILE_BINDING.val ∧
    (request.val.drop 40).take 32 = AspisV2.r1_pool_adapter_w24.RELEASE_BINDING.val ∧
    (request.val.drop 237).take 40 = serialBytes.val ∧
    littleEndian1 ((request.val.drop 277).take 4) = 250 ∧
    littleEndian1 ((request.val.drop 357).take 4) = 37 := by
  unfold AspisV2.r1_pool_adapter_w24.PROFILE_BINDING AspisV2.r1_pool_adapter_w24.RELEASE_BINDING
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def tokens (data : Array U8 165#usize) : Nat := littleEndian1 ((data.val.drop 64).take 8)

theorem as_balance (data : Array U8 165#usize) (owner : PK) (lamports : U64) :
    balance ⟨owner,lamports,alloc.slice.Slice.into_vec data.to_slice⟩ = tokens data := by
  unfold balance tokens
  simp only [alloc.slice.Slice.into_vec,alloc.vec.Vec.deref,alloc.vec.Vec.val,Array.to_slice,Slice.from_val]
  rw [ite_eq_left (show data.val.length = 165 from data.property)]

theorem observed_deltas :
    tokens before_vault = 970000 ∧ tokens after_vault = 683000 ∧
    tokens after_dest = tokens before_dest + 250000 ∧
    tokens after_payout = tokens before_payout + 37000 ∧
    tokens after_vault + 250000 + 37000 = tokens before_vault :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- The public keys have opaque SDK type. This construction needs no operation
-- on a key. The caller supplies the seven keys from the invocation.
structure Keys where
  master : PK
  vault : PK
  mint : PK
  authority : PK
  token : PK
  recipient : PK
  payout : PK

def plan (k : Keys) (dest : PK) (n vb va db da : U64) : CustodyPlan24 :=
  let metas : Array solana_instruction.account_meta.AccountMeta 4#usize :=
    Array.make 4#usize [⟨k.vault,false,true⟩,⟨k.mint,false,false⟩,
      ⟨dest,false,true⟩,⟨k.authority,true,false⟩]
  let data := Array.make 10#usize ([12#u8] ++ (core.num.U64.to_le_bytes n).val ++ [6#u8])
  .Spl ⟨⟨k.token,alloc.slice.Slice.into_vec metas.to_slice,alloc.slice.Slice.into_vec data.to_slice⟩,
    k.mint,k.vault,dest,k.authority,n,vb,va,db,da,6#u8,254#u8⟩

def withdrawal (k : Keys) : Query :=
  ⟨request.to_slice,k.master,serialBytes,response.to_slice,
    some (plan k k.recipient 250000#u64 970000#u64 720000#u64 23000#u64 273000#u64),
    some (plan k k.payout 37000#u64 720000#u64 683000#u64 54000#u64 91000#u64)⟩

theorem one_query (k : Keys) :
    ∃ q, logOf [.spend q] = [q] ∧ q.data = request.to_slice ∧
      q.ret = response.to_slice ∧ q.serial = serialBytes ∧
      paid q.withdrawal = 250000 ∧ paid q.fee = 37000 ∧
      tokens after_vault + outgoing (.spend q) = tokens before_vault :=
  ⟨withdrawal k,rfl,rfl,rfl,rfl,rfl,rfl,observed_deltas.2.2.2.2.trans rfl⟩

-- At a single invocation a physical loss suffices to identify the sole
-- authorised query. Neither a query nor a positive leg is a hypothesis.
theorem one_call {p sys cb rb cl v s t e}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : processAt p v cb cl s t e)
    (drop : cash v t < cash v s) :
    ∃ q, e = .spend q ∧ logOf [e] = [q] ∧ Accepted p q ∧
      cash v t + paid q.withdrawal + paid q.fee = cash v s := by
  have localStep := processAt_sound sdk run
  obtain ⟨q,mem,_,auth⟩ := payout_requires_proof sdk (.root run (.nil t)) drop
  cases e with
  | spend r =>
    simp only [logOf,List.flatMap_cons,queries,List.flatMap_nil,List.append_nil,List.mem_singleton] at mem
    subst r
    exact ⟨q,rfl,rfl,auth,by rw [Nat.add_assoc]; exact localStep.1⟩
  | _ => simp [logOf,queries] at mem

#print axioms lane
#print axioms page_size
#print axioms request_fields
#print axioms as_balance
#print axioms observed_deltas
#print axioms one_query
#print axioms one_call
end V2.Funds9.Sample
