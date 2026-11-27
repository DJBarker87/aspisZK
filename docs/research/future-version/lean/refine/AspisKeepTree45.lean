import AspisSequence44

/-! Round 45, part 1. The vault configuration through a call tree that may contain a Pool call: the
tree lemma behind the derived `keep` of the six Pool kinds.

Why a new row is needed. The Token call of a Pool transaction is a successful (signed or unsigned)
TransferChecked. What the existing physical statements say about that call is `RawEffect3` (the amount
before and after) and, through `Scope4`, that its decoded operation is a transfer or `unchanged`. Neither
mentions the delegate, authority, close authority or state bytes of the vault, and `rawCustody16`
(round 16) gives the packed alternative only when the Pool's PDA did NOT sign; the withdrawal is signed by
the PDA. So the Pool's own preservation of the configuration is not stated anywhere in the six Layer 1
statements or in `PhysicalTransaction`.

`transferPacks45 exec token` is that missing fact, stated in the vocabulary of `Raw6` (the call node's
successful execution `exec ix b = some a`), as the physical-tree form of the ADOPTED round 12 row
`SPL_LEGACY_EXEC21.poolAmount12` (the same conclusion `transferBytes4`, the same clean-vault domain
`Initial11`, `Live11`, configuration bytes equal to the initial image's), restricted to instructions whose
decoded operation is a transfer (instruction tags 3 and 12). It is a CANDIDATE projection, not adopted in
this form.

`PoolRules45 token cur e`: the projection of the adopted RuntimeOwnerChange8 at each write atom of the tree
(`OwnerRow44`, the atom clause of `RawRules16`), with `cur` the program of the enclosing call; the body of
a Token call is not examined.

`tree45`: for a tree whose calls all succeeded, with `Raw6`, the wiring `Endpoints4`, the vault data frame
`Frames4`, `Nested4`, `PoolRules45`, and with every Token receipt of the tree a decoded transfer, the
vault's custody configuration bytes and live state byte at the tree's exit equal those at its entry.
Nothing is assumed about a Pool call except through `Frames4`/`Nested4`; no call is excluded. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.VaultCons
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Split11

/-- Candidate physical-tree form of the adopted poolAmount12: a successful transfer-decoded Token
instruction packs only the amount of a live vault whose configuration is the initial one. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.transferPacks45
    (exec : Exec6) (token : solana_pubkey.Pubkey) : Prop :=
  ∀ (mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1),
    Initial11 token mint pda initial →
    ∀ (ix : solana_instruction.Instruction) (anc : List solana_pubkey.Pubkey)
      (b a : PhysicalAccountState) (key : solana_pubkey.Pubkey),
      exec ix b = some a → ix.program_id = token →
      (∃ s d n, instructionOp3 (ix, anc) = some (AmountOp3.transfer s d n)) →
      Live11 (b key) → custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
      72 ≤ (b key).copied_data.deref.val.length ∧ transferBytes4 (b key) (a key)
end AspisX2
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
attribute [local instance] Classical.propDecidable

/-- The adopted RuntimeOwnerChange8 projected at every write atom; Token call bodies are not
examined (the Token call is summarized once). -/
def PoolRules45 (token : solana_pubkey.Pubkey) : solana_pubkey.Pubkey → Execution21 → Prop
  | cur, .atom b a => OwnerRow44 cur b a
  | cur, .seq x y => PoolRules45 token cur x ∧ PoolRules45 token cur y
  | _, .call ix _ _ _ _ _ body => ix.program_id ≠ token → PoolRules45 token ix.program_id body

theorem tree45 (writes : Writes6) (exec : Exec6) (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (init : Initial11 token mint pda initial)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.transferPacks45 exec token) (e : Execution21) :
    ∀ (cur : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey),
      AllCallsSucceeded e → Raw6 writes exec e → Endpoints4 pool token anc e →
      Frames4 pool token key anc e → Nested4 pool token anc e →
      (∀ r ∈ scopedReceipts16 token anc e, ∃ s d n, instructionOp3 r = some (AmountOp3.transfer s d n)) →
      PoolRules45 token cur e →
      custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial → Live11 (e.pre key) →
      custodyConfigurationBytes (e.post key) = custodyConfigurationBytes initial ∧ Live11 (e.post key) := by
  induction e with
  | atom b a =>
    intro cur anc ab valid ep fr ne rc ru entry live
    have live' : Live11 (b key) := live
    have owner : (a key).copied_owner = (b key).copied_owner := owner_kept_live44 cur key b a ru live'
    have data : (a key).copied_data = (b key).copied_data := fr
    refine ⟨?_, ?_⟩
    · change custodyConfigurationBytes (a key) = _
      have : custodyConfigurationBytes (a key) = custodyConfigurationBytes (b key) := by
        simp only [custodyConfigurationBytes, owner, data]
      exact this.trans entry
    · change Live11 (a key)
      unfold Live11 stateByte11 at *
      rw [data]; exact live'
  | seq x y ihx ihy =>
    intro cur anc ab valid ep fr ne rc ru entry live
    have first := ihx cur anc ab.1 valid.1 ep.2.1 fr.1 ne.1
      (fun r hr => rc r (by simp [scopedReceipts16, hr])) ru.1 entry live
    have link : x.post = y.pre := ep.1
    have second := ihy cur anc ab.2 valid.2.1 ep.2.2 fr.2 ne.2
      (fun r hr => rc r (by simp [scopedReceipts16, hr])) ru.2
      (by rw [← link]; exact first.1) (by rw [← link]; exact first.2)
    exact second
  | call ix infos signers b a success body ih =>
    intro cur anc ab valid ep fr ne rc ru entry live
    obtain ⟨hs, abb⟩ := ab
    subst hs
    have postEq : (Execution21.call ix infos signers b a true body).post = a := by
      simp [Execution21.post]
    have entry' : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial := entry
    have live' : Live11 (b key) := live
    by_cases isToken : ix.program_id = token
    · have execEq : exec ix b = some a := valid.1
      have rcTok : ∃ s d n, instructionOp3 (ix, anc) = some (AmountOp3.transfer s d n) :=
        rc (ix, anc) (by simp [scopedReceipts16, isToken])
      obtain ⟨size, bytes⟩ := spl mint pda initial init ix anc b a key execEq isToken rcTok live' entry'
      have sp := AspisRefine.Pool.VaultConfig.Handlers12.raw_split12 (b key) (a key) size bytes
      rw [postEq]
      refine ⟨sp.1.trans entry', ?_⟩
      unfold Live11
      rw [sp.2]
      exact live'
    · have guard : ix.program_id = pool → anc = [] := by
        intro hp
        by_contra hne
        exact absurd (ne.1 hp hne) (by simp)
      obtain ⟨hpre, hpost, epb⟩ := ep rfl isToken guard
      have child := ih ix.program_id (anc ++ [ix.program_id]) abb valid.2.1 epb
        (fr rfl isToken guard) (ne.2 rfl isToken)
        (fun r hr => rc r (by simp [scopedReceipts16, isToken, hr])) (ru isToken)
        (by rw [hpre]; exact entry') (by rw [hpre]; exact live')
      rw [hpost] at child
      rw [postEq]
      exact child

#print axioms tree45
end AspisRefine.BorrowFix45
end
