import CompilerRowClient28e
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_prover.state_only_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The conclusion of `copy_summand_zero27`, named. -/
def CopyConclusion28 (H : Type) (pub : r0.Public) (sp : SemanticPublic) (coord : Nat → Polynomial QM31Exact)
    (x : QM31Exact) : Prop :=
  ∃ (built : host_semantic.BuiltSemantics H)
    (pv : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1),
    r0.Public.transition pub = ok pv ∧
    (copyOraclePolynomial built.challenges.lambda (absQM31 built.challenges.chi)
      (pointHighPolynomial coord) (pointLowPolynomial coord)
      (selectedOpeningPolynomial (actualSelectedPolynomial built.columns (fun i : Fin 10 => coord i.val)) 0)
      (actualSelectedPolynomial built.columns (fun i : Fin 10 => coord i.val) 26)
      pv.live_snapshot.next_pair_index (copyVariantModel sp.variant)).eval x = 0

/-- The binding at the level of ONE SPEND INPUT, the form the wallet's `PreparedSpend` produces (aspis-wallet
src/spend.rs:26-42, :107-109 and :44-66, :111-112): the typed public statement handed to the client is the payload `p`
that was handed to the compile entry together with that entry's own result's `public_statement`, and the compile entry is
the one of the payload's kind.  It is a statement about `(p, w, ctx, s)` only; the pair `(pub, compiled)` is determined
by it. -/
def SpendInputPair28 (pub : r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1) : Prop :=
  (∃ p w ctx s, compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok compiled) ∧
      pub = r0.Public.Transfer p compiled.public_statement) ∨
  (∃ p w ctx s, compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok compiled) ∧
      pub = r0.Public.Withdrawal p compiled.public_statement)

theorem spendbound_callerbound28 (pub : r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (h : SpendInputPair28 pub compiled) : CallerBound27 pub compiled := by
  rcases h with ⟨p, w, ctx, s, he, hp⟩ | ⟨p, w, ctx, s, he, hp⟩
  · exact Or.inl ⟨p, w, ctx, s, _, he, hp⟩
  · exact Or.inr ⟨p, w, ctx, s, _, he, hp⟩

/-- Every client entry passes the literal S2, and `Variant::tag S2` is the byte 2 (the byte the composition model's
`publicPrecheck21` tests, `s.variant = 2`). -/
theorem s2_tag28 : transport.Variant.tag transport.Variant.S2 = ok 2#u8 := by
  unfold transport.Variant.tag
  rfl

/-- `copy_summand_zero27` with the per-execution antecedent at the client call: `hran` replaces `hrun`. -/
theorem copy_summand_zero28 (platform : I1.PlatformWord64)
    (contents : StdVecReserveContents) (sortRow : StdSortUnstableU16Adopted16Nov)
    (dedupRow : StdVecDedupU16Adopted16Nov) (trailing : StdU16TrailingZerosAdopted16Nov)
    (asSlice : StdVecAsSliceQM31Adopted16Nov)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : r0.Public) (compiled : I1.Compilation)
    (variant : transport.Variant) (hash : H)
    (hran : AttemptRan28 dg chk st pub compiled variant hash)
    (hbind : CallerBound27 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) (rr : Nat) (hr0 : rr < 1024)
    (hp : ∀ i, i < 10 → (coord i).eval x = if (rr / 2^(9-i)) % 2 = 0 then 0 else 1) :
    CopyConclusion28 H pub sp coord x := by
  obtain ⟨a, ns1, ck1, pa, ns2, ck2, ctx, b, hrun⟩ := hran
  exact copy_summand_zero27 platform contents sortRow dedupRow trailing asSlice dg chk st pub compiled variant hash
    ctx b a ns1 ck1 ns2 ck2 pa hrun hbind sp hsp coord x rr hr0 hp

/-- The wallet's entry `prove_for_publication_os` returned a publication, on the call's own `pub` and `compiled`, with
the caller's binding as the only input-validity antecedent. -/
theorem copy_summand_zero28_os (platform : I1.PlatformWord64)
    (contents : StdVecReserveContents) (sortRow : StdSortUnstableU16Adopted16Nov)
    (dedupRow : StdVecDedupU16Adopted16Nov) (trailing : StdU16TrailingZerosAdopted16Nov)
    (asSlice : StdVecAsSliceQM31Adopted16Nov)
    (pub : r0.Public) (compiled : I1.Compilation)
    (directory : std.path.PathBuf) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (v : RealR1_client.publication.Publication)
    (hrun : RealR1_client.publication.prove_for_publication_os pub compiled directory keys
      = ok (core.result.Result.Ok v))
    (hbind : CallerBound27 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) (rr : Nat) (hr0 : rr < 1024)
    (hp : ∀ i, i < 10 → (coord i).eval x = if (rr / 2^(9-i)) % 2 = 0 then 0 else 1) :
    CopyConclusion28 prover.HostSha256 pub sp coord x :=
  copy_summand_zero28 platform contents sortRow dedupRow trailing asSlice _ _ _ pub compiled _ _
    (os_ok28 pub compiled directory keys v hrun) hbind sp hsp coord x rr hr0 hp

/-- The client entry of record `prove_for_proof_accounts_sha256_core` returned `Ok`. -/
theorem copy_summand_zero28_core (platform : I1.PlatformWord64)
    (contents : StdVecReserveContents) (sortRow : StdSortUnstableU16Adopted16Nov)
    (dedupRow : StdVecDedupU16Adopted16Nov) (trailing : StdU16TrailingZerosAdopted16Nov)
    (asSlice : StdVecAsSliceQM31Adopted16Nov)
    {S F E : Type}
    (stI : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (fI : core.ops.function.FnMut F Std.Usize (Array Std.U8 32#usize))
    (eI : aspis_prover.state_only_entropy.EntropySource E)
    (pub : r0.Public) (compiled : I1.Compilation)
    (ns : S) (prov : RealR1_client.ProofAccountAttemptSecrets F E) (r : prover.RetriedProof) (ns' : S)
    (prov' : RealR1_client.ProofAccountAttemptSecrets F E)
    (hrun : RealR1_client.prove_for_proof_accounts_sha256_core stI fI eI pub compiled ns prov
      = ok (core.result.Result.Ok r, ns', prov'))
    (hbind : CallerBound27 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) (rr : Nat) (hr0 : rr < 1024)
    (hp : ∀ i, i < 10 → (coord i).eval x = if (rr / 2^(9-i)) % 2 = 0 then 0 else 1) :
    CopyConclusion28 prover.HostSha256 pub sp coord x :=
  copy_summand_zero28 platform contents sortRow dedupRow trailing asSlice _ _ _ pub compiled _ _
    (client_core_ok28 stI fI eI pub compiled ns prov r ns' prov' hrun) hbind sp hsp coord x rr hr0 hp

/-- The wallet path, on a SPEND INPUT: `compile_..._private_transfer_merged_c1_v1 p w ctx s` returned `compiled`, the
wallet hands `Public.Transfer p compiled.public_statement` and `compiled` to `prove_for_publication_os`, and that call
returned a publication.  The only antecedents about the caller are the equation `hcomp` about the spend input and the
shape of the argument. -/
theorem copy_summand_zero28_wallet_transfer (platform : I1.PlatformWord64)
    (contents : StdVecReserveContents) (sortRow : StdSortUnstableU16Adopted16Nov)
    (dedupRow : StdVecDedupU16Adopted16Nov) (trailing : StdU16TrailingZerosAdopted16Nov)
    (asSlice : StdVecAsSliceQM31Adopted16Nov)
    p w ctx s (compiled : I1.Compilation)
    (hcomp : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok compiled))
    (directory : std.path.PathBuf) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (v : RealR1_client.publication.Publication)
    (hrun : RealR1_client.publication.prove_for_publication_os
      (r0.Public.Transfer p compiled.public_statement) compiled directory keys = ok (core.result.Result.Ok v))
    (sp : SemanticPublic) (hsp : r0.Public.semantic (r0.Public.Transfer p compiled.public_statement) = ok sp)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) (rr : Nat) (hr0 : rr < 1024)
    (hp : ∀ i, i < 10 → (coord i).eval x = if (rr / 2^(9-i)) % 2 = 0 then 0 else 1) :
    CopyConclusion28 prover.HostSha256 (r0.Public.Transfer p compiled.public_statement) sp coord x :=
  copy_summand_zero28_os platform contents sortRow dedupRow trailing asSlice _ compiled directory keys v hrun
    (spendbound_callerbound28 _ compiled (Or.inl ⟨p, w, ctx, s, hcomp, rfl⟩)) sp hsp coord x rr hr0 hp

theorem copy_summand_zero28_wallet_withdrawal (platform : I1.PlatformWord64)
    (contents : StdVecReserveContents) (sortRow : StdSortUnstableU16Adopted16Nov)
    (dedupRow : StdVecDedupU16Adopted16Nov) (trailing : StdU16TrailingZerosAdopted16Nov)
    (asSlice : StdVecAsSliceQM31Adopted16Nov)
    p w ctx s (compiled : I1.Compilation)
    (hcomp : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok compiled))
    (directory : std.path.PathBuf) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (v : RealR1_client.publication.Publication)
    (hrun : RealR1_client.publication.prove_for_publication_os
      (r0.Public.Withdrawal p compiled.public_statement) compiled directory keys = ok (core.result.Result.Ok v))
    (sp : SemanticPublic) (hsp : r0.Public.semantic (r0.Public.Withdrawal p compiled.public_statement) = ok sp)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) (rr : Nat) (hr0 : rr < 1024)
    (hp : ∀ i, i < 10 → (coord i).eval x = if (rr / 2^(9-i)) % 2 = 0 then 0 else 1) :
    CopyConclusion28 prover.HostSha256 (r0.Public.Withdrawal p compiled.public_statement) sp coord x :=
  copy_summand_zero28_os platform contents sortRow dedupRow trailing asSlice _ compiled directory keys v hrun
    (spendbound_callerbound28 _ compiled (Or.inr ⟨p, w, ctx, s, hcomp, rfl⟩)) sp hsp coord x rr hr0 hp

#print axioms s2_tag28
#print axioms copy_summand_zero28
#print axioms copy_summand_zero28_os
#print axioms copy_summand_zero28_core
#print axioms copy_summand_zero28_wallet_transfer
#print axioms copy_summand_zero28_wallet_withdrawal
end I3
