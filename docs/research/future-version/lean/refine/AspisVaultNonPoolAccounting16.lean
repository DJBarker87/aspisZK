import AspisVaultAmountClassification4
import RuntimePoolNestedOutcome15
import RuntimeOwnerChange8

/-! Raw projections of the adopted SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21
rows (round-13 items (i)/(iii)), with the NAMED PENDING nested outcome row.
The input-domain restriction is the unchanged AmountDomain6, not Frozen
coverage. Token scopes are counted once; foreign scopes expand their bodies.
No endpoint amount or per-node custody invariant is a contract premise. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15
attribute [local instance] Classical.propDecidable

/-- Scoped effective receipts. A Token instruction summarizes its complete
callee effect; its implementation writes are not counted again. Failed scopes
suppress all descendants, including forwarded privilege. -/
def scopedReceipts16 (token : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → List Receipt1
  | .atom _ _ => []
  | .seq a b => scopedReceipts16 token ancestors a ++ scopedReceipts16 token ancestors b
  | .call ix _ _ _ _ success body => if success then
      if ix.program_id = token then [(ix,ancestors)]
      else scopedReceipts16 token (ancestors ++ [ix.program_id]) body
    else []

def credits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  (rs.map (fun r => (contribution4 pool token key r).2.2)).sum

/-- Raw decoder domain of the adopted ordinary-authority branch. The legacy
Token processor recognizes multisig authority accounts by Token ownership and
355-byte length. This is a raw observation, not signer/debit exclusion. -/
def OrdinaryAuthority16 (token pda : solana_pubkey.Pubkey) (b : PhysicalAccountState) : Prop :=
  (b pda).copied_owner ≠ token ∨ (b pda).copied_data.deref.val.length ≠ 355

end AspisRefine.Pool.VaultCons.Hybrid16
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11

/-- Per-call SPL custody projection, on the existing clean live domain.
It is the raw form of custodySplit11: packing retains custody and a live state;
a mutation outside that packing alternative requires owner privilege.
It mentions neither amounts nor conservation. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawCustody16 (pool token pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (success : Bool) : Prop :=
  Canonical11 pool pda →
  (∃ mint, Initial11 token mint pda initial) →
  ∀ key, ix.program_id = token → success = true → Live11 (b key) →
    custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
    OrdinaryAuthority16 token pda b →
    (PackedEffect11 (b key) (a key) ∧ Live11 (a key)) ∨ pda ∈ signers

/-- Round-13 (i), raw authority validation. An encoded positive debit of the
selected clean account needs its owner signer; no delegate is configured.
RawEffect3 supplies arithmetic separately. This is not debit exclusion. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16 (pool token pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (signers : List solana_pubkey.Pubkey) (b : PhysicalAccountState)
    (success : Bool) : Prop :=
  Canonical11 pool pda →
  (∃ mint, Initial11 token mint pda initial) →
  ∀ key ancestors op, ix.program_id = token → success = true →
    custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
    OrdinaryAuthority16 token pda b → NonNative3 token (b key) →
    instructionOp3 (ix,ancestors) = some op →
    0 < (movement3 key op).2 → pda ∈ signers

/-- Adopted owner-only DATA frame at the current executing program.
Owner reassignment is governed separately by NAMED PENDING RuntimeOwnerChange8. -/
def _root_.AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16
    (current token : solana_pubkey.Pubkey) (b a : PhysicalAccountState) : Prop :=
  ∀ key, (b key).copied_owner = token → current ≠ token →
    (a key).copied_data = (b key).copied_data

/-- Canonical PDA privilege originates under a Pool ancestor; forwarding is
retained. Canonical11 is supplied by the principal theorem's target domain. -/
def _root_.AspisContracts.RUNTIME_CUSTODY21.rawOrigin16
    (pool pda : solana_pubkey.Pubkey) (ancestors signers : List solana_pubkey.Pubkey) : Prop :=
  pda ∈ signers → pool ∈ ancestors

end AspisX2
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15

attribute [local instance] Classical.propDecidable

abbrev TokenCustody16 := AspisContracts.SPL_LEGACY_EXEC21.rawCustody16
abbrev TokenAuthority16 := AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16

/-- Recursive raw projections at the SAME nodes as Raw6. Atoms use the
current executing program, not the top-level program. The origin clause is
round-13 (iii), including forwarding through arbitrary descendants. The
nested clause uses observed deployed heights and the named pending row.
Raw6 retains all raw bodies, including tentative failed bodies; these
projections recurse only through surviving foreign scopes used by the fold. -/
def RawRules16 (pool token pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey) :
    Execution21 → Prop
  | .atom b a => AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 current token b a ∧
      (∀ key, (a key).copied_owner ≠ (b key).copied_owner →
        ∃ writable : Bool, AspisContracts.RuntimeOwnerChange8 current (b key).copied_owner
          writable (b key).copied_data.deref.val)
  | .seq a b => RawRules16 pool token pda initial current ancestors a ∧
      RawRules16 pool token pda initial current ancestors b
  | .call ix infos signers b a success body =>
      (ix.program_id = token → success = true → OrdinaryAuthority16 token pda b) ∧
      TokenCustody16 pool token pda initial ix signers b a success ∧
      TokenAuthority16 pool token pda initial ix signers b success ∧
      AspisContracts.RUNTIME_CUSTODY21.rawOrigin16 pool pda ancestors signers ∧
      (ix.program_id = pool → ∃ height top,
        processor.runtime_stack_height_v1 = .ok height ∧
        solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ height ≠ top ∧
        AspisContracts.RuntimePoolNestedOutcome15 pool height top
          (.call ix infos signers b a success body)) ∧
      (success = true → ix.program_id ≠ token → ix.program_id ≠ pool →
        RawRules16 pool token pda initial ix.program_id (ancestors ++ [ix.program_id]) body)

/-- Pure decoder accounting on the prefix-corrected domain. A surviving
unsigned Token scope has no numeric debit, D or W, and its credit is U.
A deleted account cannot satisfy the separate packed-custody alternative. -/
theorem unsigned_ledger16 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
    (op : AmountOp3) (b a : account_write.AccountCopyV1)
    (program : r.1.program_id = token) (noPool : pool ∉ r.2)
    (decoded : instructionOp3 r = some op) (effect : RawEffect3 op key b a)
    (noDebit : (movement3 key op).2 = 0) :
    ledgerValue3 a = ledgerValue3 b + (contribution4 pool token key r).2.2 ∧
    (contribution4 pool token key r).1 = 0 ∧
    (contribution4 pool token key r).2.1 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
  have accounting := movement_accounting4 pool token key r op program decoded
  have raw := effect_ledger3 op key b a effect
  have d : (contribution4 pool token key r).1 = 0 := by
    cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
  have w : (contribution4 pool token key r).2.1 = 0 := by
    cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
  exact ⟨by omega,d,w,by omega⟩

/-- Full non-Pool effective-tree accounting. Custody is proved along the
scoped induction, not assumed at raw predecessors. Nested Pool frames use
nested_effective_identity15; successful Token scopes use the SAME exec as
Raw6 and amountEffect3. U is an explicit receipt sum, never a residual. -/
theorem nonPool_accounting16 (writes : Writes6) (exec : Exec6)
    (pool token pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialOwner : initial.copied_owner = token)
    (initialization : ∃ mint, Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (e : Execution21) (valid : Raw6 writes exec e)
    (domain : AmountDomain6 token key e)
    (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey)
    (rules : RawRules16 pool token pda initial current ancestors e)
    (foreign : current ≠ token) (noPool : pool ∉ ancestors)
    (entry : custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial)
    (live : Live11 (e.pre key)) :
    custodyConfigurationBytes (e.post key) = custodyConfigurationBytes initial ∧
    Live11 (e.post key) ∧
    ledgerValue3 (e.post key) = ledgerValue3 (e.pre key) +
      credits16 pool token key (scopedReceipts16 token ancestors e) ∧
    (∀ r ∈ scopedReceipts16 token ancestors e,
      (contribution4 pool token key r).1 = 0 ∧
      (contribution4 pool token key r).2.1 = 0 ∧
      ∃ op, instructionOp3 r = some op ∧ unmatchedDebit4 pool key r op = 0) := by
  induction e generalizing current ancestors with
  | atom b a =>
    have own : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialOwner
    have bytes := rules.1 key own foreign
    have owner : (a key).copied_owner = (b key).copied_owner := by
      by_contra changed
      obtain ⟨writable,row⟩ := rules.2 key changed
      exact foreign (row.1.trans own)
    have custody : custodyConfigurationBytes (a key) = custodyConfigurationBytes (b key) := by
      simp only [custodyConfigurationBytes,owner,bytes]
    have state : stateByte11 (a key) = stateByte11 (b key) := by simp only [stateByte11,bytes]
    refine ⟨custody.trans entry,?_,?_,?_⟩
    · change Live11 (a key)
      change Live11 (b key) at live
      unfold Live11 at *; rw [state]; exact live
    · change ledgerValue3 (a key) = ledgerValue3 (b key) + 0
      simp only [Nat.add_zero,ledgerValue3,vaultAmount1,bytes]
    · simp [scopedReceipts16]
  | seq a b ia ib =>
    have first := ia valid.1 domain.1 current ancestors rules.1 foreign noPool entry live
    have second := ib valid.2.1 domain.2 current ancestors rules.2 foreign noPool
      (valid.2.2 ▸ first.1) (valid.2.2 ▸ first.2.1)
    refine ⟨second.1,second.2.1,?_,?_⟩
    · have thread := congrArg (fun s => ledgerValue3 (s key)) valid.2.2
      simp only [Execution21.pre,Execution21.post,scopedReceipts16,credits16,List.map_append,List.sum_append] at *
      omega
    · intro r mem
      rcases List.mem_append.mp mem with ha | hb
      · exact first.2.2.2 r ha
      · exact second.2.2.2 r hb
  | call ix infos signers b a success body ih =>
    obtain ⟨ordinary,custody,authority,origin,nested,bodyRules⟩ := rules
    by_cases isPool : ix.program_id = pool
    · obtain ⟨height,top,stack,constant,nonTop,outcome⟩ := nested isPool
      have failed := (nested_effective_identity15 pool height top stack constant nonTop ix isPool
        infos signers b a success body outcome [] ancestors).1
      subst success
      exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
    · cases success with
      | false =>
        exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
      | true =>
        have absent : pda ∉ signers := fun signed => noPool (origin signed)
        by_cases isToken : ix.program_id = token
        · have packed := custody canonical initialization key isToken rfl live entry (ordinary isToken rfl)
          rcases packed with packed | signed
          · obtain ⟨op,decoded,effect⟩ := spl (ix,ancestors) b a key isToken (domain.1 isToken) valid.1
            have zero : (movement3 key op).2 = 0 := by
              by_contra h
              exact absent (authority canonical initialization key ancestors op isToken rfl entry (ordinary isToken rfl) (domain.1 isToken) decoded (by omega))
            obtain ⟨equation,d,w,x⟩ := unsigned_ledger16 pool token key (ix,ancestors) op
              (b key) (a key) isToken noPool decoded effect zero
            refine ⟨(packed_effect_custody11 _ _ packed.1).trans entry,packed.2,?_,?_⟩
            · simpa [Execution21.pre,Execution21.post,scopedReceipts16,isToken,credits16] using equation
            · intro r mem
              have equal : r = (ix,ancestors) := by simpa [scopedReceipts16,isToken] using mem
              subst r
              exact ⟨d,w,op,decoded,x⟩
          · exact False.elim (absent signed)
        · have nextNoPool : pool ∉ ancestors ++ [ix.program_id] := by simp [noPool,Ne.symm isPool]
          have childEntry : custodyConfigurationBytes (body.pre key) = custodyConfigurationBytes initial := by
            rw [valid.2.2.1]; exact entry
          have childLive : Live11 (body.pre key) := by rw [valid.2.2.1]; exact live
          have child := ih valid.2.1 domain.2 ix.program_id (ancestors ++ [ix.program_id])
            (bodyRules rfl isToken isPool) isToken nextNoPool childEntry childLive
          rw [valid.2.2.1,valid.2.2.2] at child
          simpa only [Execution21.pre,Execution21.post,ite_true,scopedReceipts16,if_neg isToken] using child

#print axioms unsigned_ledger16
#print axioms nonPool_accounting16
end AspisRefine.Pool.VaultCons.Hybrid16
end
