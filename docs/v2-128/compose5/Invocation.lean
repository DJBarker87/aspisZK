import compose5.Registry
import compose5.DataChecks
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types
open V2.Funds10.Sample alloc.vec

open V2.Refine.Iff.Fixture V2.Funds2.RuntimeRows24 V2.Funds10
open AspisV2.aspis_r1_cost_probe
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "v" => readonlyInfo s h


theorem signedInvocation {clk} (e : JointExternalAgreement24) (x : VerifierInputs s h clk)
    (run : adapter s h) (acceptedProof : signedCall.actual) :
    Invoked (withdrawal (keys s)) signedCall := by
  refine ⟨keyAt s 9,forwarded s h,responseVec,run,deref _,?_⟩
  obtain ⟨r0,b0,t0,d0⟩ := x.proof
  obtain ⟨r2,b2,t2,d2⟩ := x.lane
  have key : solana_pubkey.Pubkey.new_from_array program = .ok (pk s program) :=
    (e.pubkey_new_from_array_eq _).symm.trans (mk s _)
  have len : (forwarded s h).len = 7#usize := by
    apply UScalar.val_eq_imp
    rw [Slice.len_val]
    change (seven s h).to_slice.val.length = _
    rw [Array.val_to_slice,Array.property]

  refine ⟨len,v 10,v 0,v 1,v 2,v 7,v 8,v 17,req,program,pk s program,clk,domain,r0,r2,b0,b2,
    data2.to_slice,staged.to_slice,fixturePub,1#u64,payBytes.to_slice,payBytes,848#usize,65372#usize,
    fixtureSlices.live_tree_bytes,candidate.to_slice,fixtureProof,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,x.decoded,?_,?_,x.pool,equal32 _,key,x.auth,x.checkpoint,t0,t2,d2,d0,
    x.build,?_,array316 _,live848,tree,first848,V2.Refine.proof_size,?_,?_,encoded e x.hash,?_⟩
  · rw [← profile_eq]; exact equal32 _
  · rw [← release_eq]; exact equal32 _
  · unfold PAYMENT_STATEMENT_24_BYTES
    rw [plus 113#usize 316#usize 429#usize rfl]
    exact suffix316
  · rw [plus 848#usize 65372#usize 66220#usize rfl]
    exact suffix65372
  · rw [payment_input,after_input]
    exact acceptedProof
  · rw [payment_input,after_input]; rfl

def OtherCalls (k : V2.Funds10.Sample.Keys) : Prop :=
  ∀ c, Invoked (withdrawal k) c → c ≠ signedCall →
    V2.Refine.Iff.CommonCaller c.pub (some c.slices) fixturePay fixtureEnv ∧
    V2.Refine.bytes c.proof.val = fixtureProofBytes

theorem others (k) : Agreement k ↔ OtherCalls k := by
  refine ⟨fun a c i _ => a c i,?_⟩
  intro h c i
  by_cases z : c = signedCall
  · subst c
    exact ⟨fixture_commonCaller,fixtureProof_bytes⟩
  exact h c i z

#print axioms signedInvocation
#print axioms others
end V2.Compose.Step3.Capture
