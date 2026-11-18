import AspisStateRawSpendPublished13
import AspisCampaignNullifier

/-! Round 13. Spend1 marker safety, F9 and unchanged physical solvency.
Both terminal variants are quantified independently, including mixed pairs.
The same-note result is conditional on successful extraction of those joined
publics and absence of the adopted Poseidon2 binding failure. No probability
or deployment-artifact claim is made. RR and privacy are out of scope. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1 RawSequence11 RawNullifier12 RawFinal12
open AspisCampaign.Nullifier
open AspisR1

theorem primitives13 (pool system : solana_pubkey.Pubkey) (root : Execution21)
    (rows : RootRows11 pool system root) (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (spend : Spend1 pool root key nf) : Primitives12 pool root := by
  cases root with
  | atom b a => cases spend
  | seq a b => cases spend
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases spend
    | true =>
      have program := spend.1
      simp only [RootRows11,program,ite_true] at rows
      obtain ⟨eqRow,bytesRow,clone,builders,metas,createMeta,allocateMeta,assignMeta,transfer,createExecute,createBoundary,u,s,v,w,ur,sr,ownerFrame,ownerVisible,unsignedCopy,createFrame,createVisible,VerifierAccepts,response,verifierBoundary,verifierFrame,tokenExecute,tokenBoundary,tokenFrame,writeBoundary,borrow,outcome,faithful,sliceEq,sliceNe,systemBuilders,foreign,unsignedReadonly,signedReadonly,verifierReadonly,systemId,entryOwner,_⟩ := rows
      exact ⟨eqRow,bytesRow,sliceEq,borrow,outcome,entryOwner,True.intro⟩

/-- F9 is derived for EVERY selected spend of the SAME committed list. -/
theorem publication13
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool system : solana_pubkey.Pubkey) (root : Execution21)
    (rows : RootRows11 pool system root) (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (spend : Spend1 pool root key nf) :
    ∃ decoded, PublishedRoot13 pool root nf decoded := by
  have prim := primitives13 pool system root rows key nf spend
  cases root with
  | atom b a => cases spend
  | seq a b => cases spend
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases spend
    | true =>
      obtain ⟨_,_,_,_,outcome,_,_⟩ := prim
      exact raw_published13 dc lc response boundary eqRow sliceEq sliceNe pool ix accounts signers before after body outcome key nf spend

/-- Full compiled Spend1 target, plus final marker retention and F9.
Domain1 and RootRows11 retain their existing complete definitions. -/
theorem state_solvency13 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : AspisRefine.Pool.VaultCons.Observations1)
    (before after : PhysicalAccountState)
    (domain : Domain1 writes exec pool system token mint pda vault initial ts observations before after)
    (distinct : pool ≠ system)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    Target13 pool token vault ts observations before after ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Spend1 pool r key nf →
      Recorded1 pool after key nf ∧ ∃ decoded, PublishedRoot13 pool r nf decoded) := by
  obtain ⟨safety,retained⟩ := f8_from_domain13 writes exec pool system token mint pda vault initial ts observations before after domain distinct rows
  exact ⟨⟨safety,solvency_from_domain1 writes exec pool system token mint pda vault initial ts observations before after domain⟩,
    fun t ht r hr key nf spend => ⟨retained t ht r hr key nf spend,
      publication13 dc lc response boundary eqRow sliceEq sliceNe pool system r (rows t ht r hr) key nf spend⟩⟩

/-- Under the existing NULLIFIER extraction domain and adopted binding row,
the two native request nullifiers coincide. The witnesses come from actual
successful extractor outputs on exactly these joined parsed public values.
No effectiveness or probability guarantee is inferred from successful extraction. -/
theorem extracted_same_nullifier13
    (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
    (coin₁ coin₂ : GSConcreteByteDecoderBank.RawCoins) (p q : Public)
    (w z : AspisR1.SpendRelation.Wspend) (pool : solana_pubkey.Pubkey)
    (first second : Execution21) (nf₁ nf₂ : Nullifier1)
    (published₁ : PublishedRoot13 pool first nf₁ p) (published₂ : PublishedRoot13 pool second nf₂ q)
    (extracted₁ : Extracted D item₁ coin₁ p w) (extracted₂ : Extracted D item₂ coin₂ q z)
    (same : SameNote12 p q w z)
    (binding : ¬ (NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z)) : nf₁ = nf₂ := by
  have equal : p.nullifier = q.nullifier := by
    by_contra different
    exact binding (reuse_collision p q w z (extracted_relation D item₁ coin₁ p w extracted₁)
      (extracted_relation D item₂ coin₂ q z extracted₂) (same_note_commitment12 p q w z same) different)
  obtain ⟨join₁,canon₁⟩ := published_projection13 pool first nf₁ p published₁
  obtain ⟨join₂,canon₂⟩ := published_projection13 pool second nf₂ q published₂
  exact canonical_digest_injective12 nf₁ nf₂ canon₁ canon₂ (join₁.trans (equal.trans join₂.symm))

theorem equal_marker13 (pool system : solana_pubkey.Pubkey) (first second : Execution21)
    (rows₁ : RootRows11 pool system first) (rows₂ : RootRows11 pool system second)
    (scope : SameScope12 first second) (key₁ key₂ : solana_pubkey.Pubkey) (nf : Nullifier1)
    (spend₁ : Spend1 pool first key₁ nf) (spend₂ : Spend1 pool second key₂ nf) : key₁ = key₂ := by
  have prim₁ := primitives13 pool system first rows₁ key₁ nf spend₁
  have prim₂ := primitives13 pool system second rows₂ key₂ nf spend₂
  cases first with
  | atom b a => cases spend₁
  | seq a b => cases spend₁
  | call ix₁ accounts₁ signers₁ before₁ after₁ ok₁ body₁ =>
    cases ok₁ with
    | false => cases spend₁
    | true =>
      cases second with
      | atom b a => cases spend₂
      | seq a b => cases spend₂
      | call ix₂ accounts₂ signers₂ before₂ after₂ ok₂ body₂ =>
        cases ok₂ with
        | false => cases spend₂
        | true =>
          obtain ⟨eqRow,bytesRow,sliceEq,borrow₁,outcome₁,owner₁,_⟩ := prim₁
          obtain ⟨_,_,_,borrow₂,outcome₂,owner₂,_⟩ := prim₂
          obtain ⟨m,n,mi,ni,same⟩ := scope
          exact equal_spends13 eqRow bytesRow sliceEq pool ix₁ ix₂ accounts₁ accounts₂ signers₁ signers₂ before₁ after₁ before₂ after₂ body₁ body₂ outcome₁ outcome₂ owner₁ owner₂ borrow₁ borrow₂ m n mi ni same nf key₁ key₂ spend₁ spend₂

/-- Positional no-double-spend, on the SAME committed sequence and exact
round-1 solvency domain. Splitting the original list identifies two positions,
even when the root values happen to be equal. All operational hypotheses are
those of state_solvency13; extraction and binding are separately visible. -/
theorem no_double_spend_solvency13 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : PhysicalAccountState)
    (domain : Domain1 writes exec pool system token mint pda vault initial ts observations before after)
    (distinct : pool ≠ system) (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    Target13 pool token vault ts observations before after ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Spend1 pool r key nf →
      Recorded1 pool after key nf ∧ ∃ decoded, PublishedRoot13 pool r nf decoded) ∧
    ∀ (prior between suffix : List Execution21) (first second : Execution21),
      ts.flatMap (fun t => t.1.instructions) = prior ++ first :: (between ++ second :: suffix) →
      SameScope12 first second →
      ∀ (key₁ key₂ : solana_pubkey.Pubkey) (nf₁ nf₂ : Nullifier1),
      Spend1 pool first key₁ nf₁ → Spend1 pool second key₂ nf₂ →
      ∃ p q : Public, PublishedRoot13 pool first nf₁ p ∧ PublishedRoot13 pool second nf₂ q ∧
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
        (coin₁ coin₂ : GSConcreteByteDecoderBank.RawCoins)
        (w z : AspisR1.SpendRelation.Wspend),
      Extracted D item₁ coin₁ p w → Extracted D item₂ coin₂ q z →
      SameNote12 p q w z →
      ¬ (NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z) → False := by
  have final := state_solvency13 writes exec pool system token mint pda vault initial ts observations before after domain distinct rows dc lc response boundary eqRow sliceEq sliceNe
  refine ⟨final.1,final.2,?_⟩
  intro prior between suffix first second positions scope key₁ key₂ nf₁ nf₂ spend₁ spend₂
  have rootRows : ∀ r ∈ ts.flatMap (fun t => t.1.instructions), RootRows11 pool system r := by
    intro r hr
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hr
    exact rows t ht r hr
  have firstMember : first ∈ ts.flatMap (fun t => t.1.instructions) := by rw [positions]; simp
  have secondMember : second ∈ ts.flatMap (fun t => t.1.instructions) := by rw [positions]; simp
  obtain ⟨p,published₁⟩ := publication13 dc lc response boundary eqRow sliceEq sliceNe pool system first (rootRows first firstMember) key₁ nf₁ spend₁
  obtain ⟨q,published₂⟩ := publication13 dc lc response boundary eqRow sliceEq sliceNe pool system second (rootRows second secondMember) key₂ nf₂ spend₂
  refine ⟨p,q,published₁,published₂,?_⟩
  intro D item₁ item₂ coin₁ coin₂ w z extracted₁ extracted₂ same binding
  have nfEq := extracted_same_nullifier13 D item₁ item₂ coin₁ coin₂ p q w z pool first second nf₁ nf₂ published₁ published₂ extracted₁ extracted₂ same binding
  subst nf₂
  have firstRows : RootRows11 pool system first := rootRows first (by rw [positions]; simp)
  have secondRows : RootRows11 pool system second := rootRows second (by rw [positions]; simp)
  have keyEq := equal_marker13 pool system first second firstRows secondRows scope key₁ key₂ nf₁ spend₁ spend₂
  subst key₂
  have pairwise := final.1.1.2
  rw [positions] at pairwise
  have tail := (List.pairwise_append.mp pairwise).2.1
  exact (List.pairwise_cons.mp tail).1 second (by simp) key₁ nf₁ nf₁ spend₁ spend₂

set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print openedNote12
#print SameNote12
#print SameScope12
#check @primitives13
#check @publication13
#check @state_solvency13
#check @extracted_same_nullifier13
#check @equal_marker13
#check @no_double_spend_solvency13
#print axioms primitives13
#print axioms publication13
#print axioms state_solvency13
#print axioms extracted_same_nullifier13
#print axioms equal_marker13
#print axioms no_double_spend_solvency13
end AspisRefine.State.RawSpend13
end
