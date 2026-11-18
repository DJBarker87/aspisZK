import AspisStateRawPublished12
import AspisCampaignNullifier

/-! Round 12. The exact round-1 target plus F9 on the original raw roots.
The same-note result is conditional on successful extraction of those joined
publics and absence of the adopted Poseidon2 binding failure. No probability
or deployment-artifact claim is made. RR and privacy are out of scope. -/
noncomputable section
namespace AspisRefine.State.RawFinal12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1 RawSequence11 RawNullifier12
open AspisCampaign.Nullifier
open AspisR1

/-- Pure projection of existing F5/F6 rows; no target property. -/
def Primitives12 (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call ix accounts signers before after true body =>
    ∃ (_eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
      (_bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
      (_sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
      (_borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
      (_outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
      (_owner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)), True
  | _ => True

theorem primitives12 (pool system : solana_pubkey.Pubkey) (root : Execution21)
    (rows : RootRows11 pool system root) (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (withdrawal : Withdrawal1 pool root key nf) : Primitives12 pool root := by
  cases root with
  | atom b a => cases withdrawal
  | seq a b => cases withdrawal
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases withdrawal
    | true =>
      have program := withdrawal.1
      simp only [RootRows11,program,ite_true] at rows
      obtain ⟨eqRow,bytesRow,clone,builders,metas,createMeta,allocateMeta,assignMeta,transfer,createExecute,createBoundary,u,s,v,w,ur,sr,ownerFrame,ownerVisible,unsignedCopy,createFrame,createVisible,VerifierAccepts,response,verifierBoundary,verifierFrame,tokenExecute,tokenBoundary,tokenFrame,writeBoundary,borrow,outcome,faithful,sliceEq,sliceNe,systemBuilders,foreign,unsignedReadonly,signedReadonly,verifierReadonly,systemId,entryOwner,_⟩ := rows
      exact ⟨eqRow,bytesRow,sliceEq,borrow,outcome,entryOwner,True.intro⟩

/-- F9 is derived for EVERY selected withdrawal of the SAME committed list. -/
theorem publication12
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool system : solana_pubkey.Pubkey) (root : Execution21)
    (rows : RootRows11 pool system root) (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (withdrawal : Withdrawal1 pool root key nf) :
    ∃ decoded, PublishedRoot12 pool root nf decoded := by
  have prim := primitives12 pool system root rows key nf withdrawal
  cases root with
  | atom b a => cases withdrawal
  | seq a b => cases withdrawal
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases withdrawal
    | true =>
      obtain ⟨_,_,_,_,outcome,_,_⟩ := prim
      exact raw_published12 dc lc response boundary eqRow sliceEq sliceNe pool ix accounts signers before after body outcome key nf withdrawal

/-- Full compiled round-1 target, plus final marker retention and F9.
Domain1 and RootRows11 retain their existing complete definitions. -/
theorem state_solvency12 (writes : Writes6) (exec : Exec6)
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
    Target1 pool token vault ts observations before after ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Withdrawal1 pool r key nf →
      Recorded1 pool after key nf ∧ ∃ decoded, PublishedRoot12 pool r nf decoded) := by
  obtain ⟨safety,retained⟩ := f8_from_domain11 writes exec pool system token mint pda vault initial ts observations before after domain distinct rows
  exact ⟨⟨safety,solvency_from_domain1 writes exec pool system token mint pda vault initial ts observations before after domain⟩,
    fun t ht r hr key nf withdrawal => ⟨retained t ht r hr key nf withdrawal,
      publication12 dc lc response boundary eqRow sliceEq sliceNe pool system r (rows t ht r hr) key nf withdrawal⟩⟩

/-- Exact opened note tuple: owner-key digest, input value in M31, asset id,
and salt. Secret key is deliberately absent: owner-key collision is explicit. -/
def openedNote12 (p : Public) (w : AspisR1.SpendRelation.Wspend) :=
  (R0P.ownerKey w.sk, (w.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact), p.assetId, w.salt)

def SameNote12 (p q : Public) (w z : AspisR1.SpendRelation.Wspend) : Prop :=
  openedNote12 p w = openedNote12 q z

theorem same_note_commitment12 (p q : Public) (w z : AspisR1.SpendRelation.Wspend)
    (same : SameNote12 p q w z) : note p w = note q z := by
  have tuple : R0P.ownerKey w.sk = R0P.ownerKey z.sk ∧
      (w.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact) = (z.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact) ∧
      p.assetId = q.assetId ∧ w.salt = z.salt := by
    simpa only [SameNote12,openedNote12,Prod.mk.injEq] using same
  unfold note
  rw [tuple.1,tuple.2.1,tuple.2.2.1,tuple.2.2.2]

/-- Canonicality is derived by F9, not a new extraction premise. -/
theorem canonical_digest_injective12 (a b : Nullifier1)
    (ca : ∀ x ∈ a.val, AspisRefine.CanonM31 x)
    (cb : ∀ x ∈ b.val, AspisRefine.CanonM31 x)
    (same : AspisRefine.Semantic.absDigest a = AspisRefine.Semantic.absDigest b) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · have ha := a.property; have hb := b.property; omega
  · intro i hi hj
    have bound : i < 8 := by have ha := a.property; scalar_tac
    have eq := congrFun same (⟨i,bound⟩ : Fin 8)
    exact AspisRefine.absM31_injective_on _ _
      (ca _ (List.getElem_mem hi)) (cb _ (List.getElem_mem hj)) eq

/-- Under the existing NULLIFIER extraction domain and adopted binding row,
the two native request nullifiers coincide. The witnesses come from actual
successful extractor outputs on exactly these joined parsed public values.
No effectiveness or probability guarantee is inferred from successful extraction. -/
theorem extracted_same_nullifier12
    (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
    (coin₁ coin₂ : GSConcreteByteDecoderBank.RawCoins) (p q : Public)
    (w z : AspisR1.SpendRelation.Wspend) (pool : solana_pubkey.Pubkey)
    (first second : Execution21) (nf₁ nf₂ : Nullifier1)
    (published₁ : PublishedRoot12 pool first nf₁ p) (published₂ : PublishedRoot12 pool second nf₂ q)
    (extracted₁ : Extracted D item₁ coin₁ p w) (extracted₂ : Extracted D item₂ coin₂ q z)
    (same : SameNote12 p q w z)
    (binding : ¬ (NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z)) : nf₁ = nf₂ := by
  have equal : p.nullifier = q.nullifier := by
    by_contra different
    exact binding (reuse_collision p q w z (extracted_relation D item₁ coin₁ p w extracted₁)
      (extracted_relation D item₂ coin₂ q z extracted₂) (same_note_commitment12 p q w z same) different)
  obtain ⟨join₁,canon₁⟩ := published_projection12 pool first nf₁ p published₁
  obtain ⟨join₂,canon₂⟩ := published_projection12 pool second nf₂ q published₂
  exact canonical_digest_injective12 nf₁ nf₂ canon₁ canon₂ (join₁.trans (equal.trans join₂.symm))

/-- Same actual index-zero master and program. F6 authenticates this account
from each loaded request. No cross-Pool or cross-master uniqueness is asserted. -/
def SameScope12 : Execution21 → Execution21 → Prop
  | .call _ a _ _ _ true _, .call _ b _ _ _ true _ =>
    ∃ m n, Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize b 0#usize = .ok n ∧ m.key = n.key
  | _, _ => False

theorem equal_marker12 (pool system : solana_pubkey.Pubkey) (first second : Execution21)
    (rows₁ : RootRows11 pool system first) (rows₂ : RootRows11 pool system second)
    (scope : SameScope12 first second) (key₁ key₂ : solana_pubkey.Pubkey) (nf : Nullifier1)
    (withdrawal₁ : Withdrawal1 pool first key₁ nf) (withdrawal₂ : Withdrawal1 pool second key₂ nf) : key₁ = key₂ := by
  have prim₁ := primitives12 pool system first rows₁ key₁ nf withdrawal₁
  have prim₂ := primitives12 pool system second rows₂ key₂ nf withdrawal₂
  cases first with
  | atom b a => cases withdrawal₁
  | seq a b => cases withdrawal₁
  | call ix₁ accounts₁ signers₁ before₁ after₁ ok₁ body₁ =>
    cases ok₁ with
    | false => cases withdrawal₁
    | true =>
      cases second with
      | atom b a => cases withdrawal₂
      | seq a b => cases withdrawal₂
      | call ix₂ accounts₂ signers₂ before₂ after₂ ok₂ body₂ =>
        cases ok₂ with
        | false => cases withdrawal₂
        | true =>
          obtain ⟨eqRow,bytesRow,sliceEq,borrow₁,outcome₁,owner₁,_⟩ := prim₁
          obtain ⟨_,_,_,borrow₂,outcome₂,owner₂,_⟩ := prim₂
          obtain ⟨m,n,mi,ni,same⟩ := scope
          exact RawAdmission9.equal_withdrawals9 eqRow bytesRow sliceEq pool ix₁ ix₂ accounts₁ accounts₂ signers₁ signers₂ before₁ after₁ before₂ after₂ body₁ body₂ outcome₁ outcome₂ owner₁ owner₂ borrow₁ borrow₂ m n mi ni same nf key₁ key₂ withdrawal₁ withdrawal₂

/-- Positional no-double-spend, on the SAME committed sequence and exact
round-1 solvency domain. Splitting the original list identifies two positions,
even when the root values happen to be equal. All operational hypotheses are
those of state_solvency12; extraction and binding are separately visible. -/
theorem no_double_spend_solvency12 (writes : Writes6) (exec : Exec6)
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
    Target1 pool token vault ts observations before after ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Withdrawal1 pool r key nf →
      Recorded1 pool after key nf ∧ ∃ decoded, PublishedRoot12 pool r nf decoded) ∧
    ∀ (prior between suffix : List Execution21) (first second : Execution21),
      ts.flatMap (fun t => t.1.instructions) = prior ++ first :: (between ++ second :: suffix) →
      SameScope12 first second →
      ∀ (key₁ key₂ : solana_pubkey.Pubkey) (nf₁ nf₂ : Nullifier1),
      Withdrawal1 pool first key₁ nf₁ → Withdrawal1 pool second key₂ nf₂ →
      ∃ p q : Public, PublishedRoot12 pool first nf₁ p ∧ PublishedRoot12 pool second nf₂ q ∧
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
        (coin₁ coin₂ : GSConcreteByteDecoderBank.RawCoins)
        (w z : AspisR1.SpendRelation.Wspend),
      Extracted D item₁ coin₁ p w → Extracted D item₂ coin₂ q z →
      SameNote12 p q w z →
      ¬ (NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z) → False := by
  have final := state_solvency12 writes exec pool system token mint pda vault initial ts observations before after domain distinct rows dc lc response boundary eqRow sliceEq sliceNe
  refine ⟨final.1,final.2,?_⟩
  intro prior between suffix first second positions scope key₁ key₂ nf₁ nf₂ withdrawal₁ withdrawal₂
  have rootRows : ∀ r ∈ ts.flatMap (fun t => t.1.instructions), RootRows11 pool system r := by
    intro r hr
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hr
    exact rows t ht r hr
  have firstMember : first ∈ ts.flatMap (fun t => t.1.instructions) := by rw [positions]; simp
  have secondMember : second ∈ ts.flatMap (fun t => t.1.instructions) := by rw [positions]; simp
  obtain ⟨p,published₁⟩ := publication12 dc lc response boundary eqRow sliceEq sliceNe pool system first (rootRows first firstMember) key₁ nf₁ withdrawal₁
  obtain ⟨q,published₂⟩ := publication12 dc lc response boundary eqRow sliceEq sliceNe pool system second (rootRows second secondMember) key₂ nf₂ withdrawal₂
  refine ⟨p,q,published₁,published₂,?_⟩
  intro D item₁ item₂ coin₁ coin₂ w z extracted₁ extracted₂ same binding
  have nfEq := extracted_same_nullifier12 D item₁ item₂ coin₁ coin₂ p q w z pool first second nf₁ nf₂ published₁ published₂ extracted₁ extracted₂ same binding
  subst nf₂
  have firstRows : RootRows11 pool system first := rootRows first (by rw [positions]; simp)
  have secondRows : RootRows11 pool system second := rootRows second (by rw [positions]; simp)
  have keyEq := equal_marker12 pool system first second firstRows secondRows scope key₁ key₂ nf₁ withdrawal₁ withdrawal₂
  subst key₂
  have pairwise := final.1.1.2
  rw [positions] at pairwise
  have tail := (List.pairwise_append.mp pairwise).2.1
  exact (List.pairwise_cons.mp tail).1 second (by simp) key₁ nf₁ nf₁ withdrawal₁ withdrawal₂

set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print openedNote12
#print SameNote12
#print SameScope12
#check @primitives12
#check @publication12
#check @state_solvency12
#check @same_note_commitment12
#check @canonical_digest_injective12
#check @extracted_same_nullifier12
#check @equal_marker12
#check @no_double_spend_solvency12
#print axioms primitives12
#print axioms publication12
#print axioms state_solvency12
#print axioms same_note_commitment12
#print axioms canonical_digest_injective12
#print axioms extracted_same_nullifier12
#print axioms equal_marker12
#print axioms no_double_spend_solvency12
end AspisRefine.State.RawFinal12
end
