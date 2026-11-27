import AspisKeepTree45

/-! Round 46, part 1. Classification of `transferPacks45`.

`transferPacks45 exec token` (AspisKeepTree45.lean:39) is stated about the vocabulary of the call node of a
raw trace: a successful execution `exec ix b = some a` of a Token instruction that decodes as a transfer
(`instructionOp3 (ix, anc) = some (transfer ..)`, i.e. instruction tag 3 or 12).

The adopted row `poolAmount12 u s` (AspisVaultPoolEffects12.lean:23) is stated about two other functions,
the validator's unsigned and signed invocation post-states `u ix infos before` and `s ix infos seeds before`,
for instructions whose first data byte is 12 or 18, with no hypothesis of success.

Two clauses of `transferPacks45` are therefore not in `poolAmount12`:

 (i)  `execLink46 u s exec`: a successful `exec ix b = some a` is the post-state `u ix infos b` or
      `s ix infos seeds b` of some invocation. Nothing adopted relates `exec` (the vocabulary of `Raw6`) to the
      post-state functions `u`, `s` (the vocabulary of `RuntimeFaithfulPool6`, `poolAmount12`).
 (ii) `tag3Packs46 exec token`: the packing conclusion for instruction tag 3 (legacy Transfer, no mint check).
      `poolAmount12` covers tags 12 and 18 only; `instructionOp3` decodes tags 3 and 12 as transfers.

This module compiles exactly that: `transferPacks45` follows from `poolAmount12`, (i) and (ii)
(`transferPacks45_of_rows46`), and the part of it for tag 12 follows from `poolAmount12` and (i) alone
(`pack_tag12_of_rows46`). The decoding lemma `transfer_tag46` shows that tags 3 and 12 are the only transfer
decodings, so (ii) is exactly the residual case. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11

/-- Clause (i). A successful committed-effect execution of the abstract call interpreter is the validator's
post-state of the same instruction, unsigned or signed, for some account infos (and signer seeds). -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.execLink46
    (u : InvocationPostState) (s : SignedInvocationPostState) (exec : Exec6) : Prop :=
  ∀ (ix : solana_instruction.Instruction) (b a : PhysicalAccountState), exec ix b = some a →
    (∃ infos, a = u ix infos b) ∨ (∃ infos seeds, a = s ix infos seeds b)

/-- Clause (ii). The packing conclusion of `transferPacks45` for the legacy Transfer (tag 3). -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.tag3Packs46
    (exec : Exec6) (token : solana_pubkey.Pubkey) : Prop :=
  ∀ (mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1),
    Initial11 token mint pda initial →
    ∀ (ix : solana_instruction.Instruction) (b a : PhysicalAccountState) (key : solana_pubkey.Pubkey),
      exec ix b = some a → ix.program_id = token → ix.data.val.head? = some (3#u8) →
      Live11 (b key) → custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
      72 ≤ (b key).copied_data.deref.val.length ∧ transferBytes4 (b key) (a key)
end AspisX2
namespace AspisRefine.BorrowFix46
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
attribute [local instance] Classical.propDecidable

/-- The two transfer decodings of `instructionOp3` are the instruction tags 3 and 12. -/
theorem tag_of_val46 (tag : U8) (k : U8) (e : tag.val = k.val) : tag = k := UScalar.eq_of_val_eq e

theorem fallback_tag46 (r : Receipt1) (s d : solana_pubkey.Pubkey) (n : Nat)
    (h : fallbackOp3 r = some (AmountOp3.transfer s d n)) :
    r.1.data.slice.val.head? = some (3#u8) ∨ r.1.data.slice.val.head? = some (12#u8) := by
  unfold fallbackOp3 at h
  rcases hh : r.1.data.slice.val.head? with _ | tag
  · simp [hh] at h
  · simp only [hh] at h
    have hc : tag.val = 3 ∨ tag.val = 12 := by
      by_contra bad
      push Not at bad
      simp [bad.1, bad.2] at h
      split_ifs at h <;> first
        | (cases hm : metaKey1 r.1 1 <;> simp [hm] at h)
        | (cases hm : metaKey1 r.1 0 <;> simp [hm] at h)
    rcases hc with c | c
    · left; rw [tag_of_val46 tag (3#u8) (by simpa using c)]
    · right; rw [tag_of_val46 tag (12#u8) (by simpa using c)]

theorem flow_tag46 (r : Receipt1) (s d : solana_pubkey.Pubkey) (n : Nat)
    (h : decodedFlow1 r = some (false, some s, d, n)) :
    r.1.data.slice.val.head? = some (3#u8) ∨ r.1.data.slice.val.head? = some (12#u8) := by
  unfold decodedFlow1 at h
  rcases hh : r.1.data.slice.val.head? with _ | tag
  · simp [hh] at h
  · simp only [hh] at h
    have hc : tag = 3#u8 ∨ tag = 12#u8 := by
      by_contra bad
      push Not at bad
      simp [bad.1, bad.2] at h
      obtain ⟨-, -, h3⟩ := h
      cases hm : metaKey1 r.1 1 <;> simp [hm] at h3
    rcases hc with c | c
    · left; rw [c]
    · right; rw [c]

theorem transfer_tag46 (r : Receipt1) (s d : solana_pubkey.Pubkey) (n : Nat)
    (h : instructionOp3 r = some (AmountOp3.transfer s d n)) :
    r.1.data.val.head? = some (3#u8) ∨ r.1.data.val.head? = some (12#u8) := by
  have hd : r.1.data.slice.val = r.1.data.val := rfl
  unfold instructionOp3 at h
  rcases hflow : decodedFlow1 r with _ | ⟨b, o, d', n'⟩
  · rw [hflow] at h
    simp only at h
    rw [← hd]; exact fallback_tag46 r s d n h
  · rw [hflow] at h
    rw [← hd]
    rcases b with _ | _
    · rcases o with _ | src
      · simp at h
      · simp only at h
        exact flow_tag46 r src d' n' hflow
    · simp at h

theorem pack_tag12_of_rows46 (u : InvocationPostState) (s : SignedInvocationPostState) (exec : Exec6)
    (token : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
    (link : AspisContracts.SPL_LEGACY_EXEC21.execLink46 u s exec) :
    ∀ (mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1),
      Initial11 token mint pda initial →
      ∀ (ix : solana_instruction.Instruction) (b a : PhysicalAccountState) (key : solana_pubkey.Pubkey),
        exec ix b = some a → ix.program_id = token → ix.data.val.head? = some (12#u8) →
        Live11 (b key) → custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
        72 ≤ (b key).copied_data.deref.val.length ∧ transferBytes4 (b key) (a key) := by
  intro mint pda initial init ix b a key ex tok tag live config
  obtain ⟨size, unsigned, signed⟩ := spl token mint pda initial init ix b key tok (Or.inl tag) live config
  refine ⟨size, ?_⟩
  rcases link ix b a ex with ⟨infos, rfl⟩ | ⟨infos, seeds, rfl⟩
  · exact unsigned infos
  · exact signed infos seeds

theorem transferPacks45_of_rows46 (u : InvocationPostState) (s : SignedInvocationPostState) (exec : Exec6)
    (token : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
    (link : AspisContracts.SPL_LEGACY_EXEC21.execLink46 u s exec)
    (tag3 : AspisContracts.SPL_LEGACY_EXEC21.tag3Packs46 exec token) :
    AspisContracts.SPL_LEGACY_EXEC21.transferPacks45 exec token := by
  intro mint pda initial init ix anc b a key ex tok rc live config
  obtain ⟨s', d, n, decoded⟩ := rc
  rcases transfer_tag46 (ix, anc) s' d n decoded with t3 | t12
  · exact tag3 mint pda initial init ix b a key ex tok t3 live config
  · exact pack_tag12_of_rows46 u s exec token spl link mint pda initial init ix b a key ex tok t12 live config

#print axioms transfer_tag46
#print axioms pack_tag12_of_rows46
#print axioms transferPacks45_of_rows46
end AspisRefine.BorrowFix46
end
