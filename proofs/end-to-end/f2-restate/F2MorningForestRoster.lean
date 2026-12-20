import G37WalletLinkNamed
import F2NightTraceInput
import F2NightDeliverySnapshot
import F2NightHonest

/-! Bind the selected roster occurrence to one successful compiler
invocation at its exact snapshot and recover the full wallet path. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisRefine.Semantic (byteAbs)
open AspisR1 AspisR1.SpendRelation
open AspisE2E.F2Night
open AspisE2E.IdealKeyRecovery (run qs)
open AspisE2E.F2CountExt (PState)
open AspisE2E.F2Fac (Matches)
open AspisE2E.WitnessHardnessN1 (Key)
open R0P (poseidonPermutation ownerKey nullifierHash)

attribute [local irreducible] R0P.poseidonPermutation

/-- A single successful invocation binds both input-note and snapshot.
Separate existential witnesses for those fields do not supply this fact. -/
def CompiledFromInputAt (payment : I3.Payment32) (compiled : I1.Compilation)
    (input : PoolV1PairForestInputNoteWitnessV1) (s : PoolV1PairLiveSnapshotV1) : Prop :=
  match payment with
  | .PrivateTransfer p => ∃ w ctx, w.input = input ∧
      compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok compiled)
  | .Withdrawal p => ∃ w ctx, w.input = input ∧
      compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok compiled)

theorem selectedForestFields
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (input : PoolV1PairForestInputNoteWitnessV1) (s : PoolV1PairLiveSnapshotV1)
    (hCompile : CompiledFromInputAt payment compiled input s) (hWallet : WalletBuilt payment)
    (key : Key) (salts : List Key) (slot : Nat)
    (hKey : absDigestPA input.pair.nullifier_key = key)
    (hSalt : salts[slot]? = some (absDigestPA input.pair.salt)) :
    CompileReturnAt payment s compiled ∧
    Matches salts key (I3.publicOf32 payment compiled) (some slot) ∧
    ∃ (x : R0P.Public SemanticPublicWire.M31) (w : Wspend) (bytes : alloc.vec.Vec U8),
      r0.Public.public_bytes (I3.publicOf32 payment compiled) = ok (.Ok bytes) ∧
      SemanticPublicWire.parsePublic (bytes.val.map byteAbs) = some x ∧
      WalletHonest20 x w ∧ w.path = absPath input ∧ w.sk = key ∧
        salts[slot]? = some w.salt ∧
      run poseidonPermutation (buildFields (ownerKey key) (nullifierHash key w.salt)
        (fromSpend x w)) = ⟨x.nullifier, x.anchor, x.change, x.recipient⟩ := by
  have hInput : CompiledFromInput payment compiled input := by
    cases payment <;> obtain ⟨w, ctx, he, h⟩ := hCompile <;> exact ⟨w, ctx, s, he, h⟩
  have hAt : CompileReturnAt payment s compiled := by
    cases payment <;> obtain ⟨w, ctx, _, h⟩ := hCompile <;> exact ⟨w, ctx, h⟩
  have hMatch : Matches salts key (I3.publicOf32 payment compiled) (some slot) := by
    have h := compiler_nullifier_words payment compiled input hInput
    rw [hKey] at h
    exact ⟨_, hSalt, h⟩
  refine ⟨hAt, hMatch, ?_⟩
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, rfl, h⟩ := hCompile
    obtain ⟨bytes, hb, hp, hH⟩ := compile_transfer_to_walletHonest20 p w ctx s compiled h hWallet
    refine ⟨pubOfTransfer p compiled, absWitnessTransfer w, bytes, hb, hp, hH, rfl, hKey, hSalt, ?_⟩
    rw [← hKey]
    exact buildFields_spend (pubOfTransfer p compiled) (absWitnessTransfer w) hH.1.1.1.1
  | Withdrawal p =>
    obtain ⟨w, ctx, rfl, h⟩ := hCompile
    obtain ⟨bytes, hb, hp, hH⟩ := compile_withdrawal_to_walletHonest20 p w ctx s compiled h hWallet
    refine ⟨pubOfWithdrawal p compiled, absWitnessWithdrawal p w, bytes, hb, hp, hH, rfl, hKey, hSalt, ?_⟩
    rw [← hKey]
    exact buildFields_spend (pubOfWithdrawal p compiled) (absWitnessWithdrawal p w) hH.1.1.1.1

/-- Even a returning depth-20 field recipe cannot reproduce the full
ordered field trace of the forest builder. -/
theorem forestFields_queries_ne_depth20 (F : PState → PState) (pk nf : Key)
    (actual : FieldInputs) (legacy : FieldInputs20) :
    qs F (buildFields pk nf actual) ≠ qs F (buildFields20 pk nf legacy) := by
  intro h
  have hl := congrArg List.length h
  rw [buildFields_count, buildFields20_count] at hl
  split at hl <;> split at hl <;> (try split at hl) <;> omega

#print axioms selectedForestFields
#print axioms forestFields_queries_ne_depth20
end AspisE2E.F2Morning
