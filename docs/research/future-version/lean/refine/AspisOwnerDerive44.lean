import AspisTxClass43
import AspisVaultInitialLive13

/-! Round 44, part 1. The vault stays Token-owned: derived from the adopted RuntimeOwnerChange8
(OWNER-DECISIONS-20261118 item 3.4, corrected form) instead of being assumed at every atom.

`RuntimeOwnerChange8 program oldOwner writable data` is exactly the three successful `set_owner`
checks: the current program owns the account (`program = oldOwner`), the account is writable, and its
data is empty or all zero. `OwnerRow44 current b a` is its projection at one physical write atom (the
atom clause of `RawRules16`): every account whose owner changes at the atom satisfies the row, with the
atom's current program.

1. `owner_kept_foreign44`: at an atom executed by a program other than the Token program, a
   Token-owned account keeps its owner (first conjunct of the row: the current program would have to
   be the old owner).
2. `owner_kept_nonzero44`: at ANY atom, an account whose data has a nonzero byte keeps its owner (third
   conjunct of the row). `live_nonzero44`: a live vault image (state byte 1 or 2, `Live11`) has a nonzero
   byte. So the 165-byte vault, whose state byte is nonzero, can never be reassigned by an atom,
   whoever executes it.
3. `frames_owner44`: in a call tree without Pool and Token calls, with the adopted data frame
   `rawForeignWrite16` and `OwnerRow44` at each atom (class (c) of round 43 minus its "Token-owned at
   every atom" premise), the vault's data is unchanged by the whole tree, the vault is Token-owned at
   the end, and `Frames4` holds. The owner at every atom is derived along the tree from the owner at the
   tree's entry, using the endpoint wiring `Endpoints4` and `AllCallsSucceeded`.
4. `endpoints_of_raw6`: `Endpoints4` follows from the adopted RUNTIME-CUSTODY21 complete-trace relation
   `Raw6` (the `Execution21.Valid` wiring: a call body starts at the call's before state and ends at its
   after state; consecutive siblings thread). This is the classification of the tree-wiring premise:
   an instance of the adopted complete-trace paragraph, not an independent assumption. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix44
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43
attribute [local instance] Classical.propDecidable

/-- The projection of the adopted RuntimeOwnerChange8 at one write atom. -/
def OwnerRow44 (current : solana_pubkey.Pubkey) (b a : PhysicalAccountState) : Prop :=
  ∀ key, (a key).copied_owner ≠ (b key).copied_owner →
    ∃ writable : Bool, AspisContracts.RuntimeOwnerChange8 current (b key).copied_owner
      writable (b key).copied_data.deref.val

theorem owner_kept_foreign44 (current token key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (row : OwnerRow44 current b a) (own : (b key).copied_owner = token) (foreign : current ≠ token) :
    (a key).copied_owner = token := by
  by_contra changed
  obtain ⟨_, h, _, _⟩ := row key (by rw [own]; exact changed)
  exact foreign (h.trans own)

theorem owner_kept_nonzero44 (current key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (row : OwnerRow44 current b a)
    (nonzero : ∃ x ∈ (b key).copied_data.deref.val, x ≠ 0#u8) :
    (a key).copied_owner = (b key).copied_owner := by
  by_contra changed
  obtain ⟨_, _, _, zeroed⟩ := row key changed
  obtain ⟨x, hx, hne⟩ := nonzero
  exact hne (zeroed x hx)

theorem live_nonzero44 (s : account_write.AccountCopyV1) (live : Live11 s) :
    ∃ x ∈ s.copied_data.deref.val, x ≠ 0#u8 := by
  unfold Live11 stateByte11 at live
  rcases live with h | h
  · exact ⟨1#u8, List.mem_of_mem_drop (List.mem_of_mem_head? h), by decide⟩
  · exact ⟨2#u8, List.mem_of_mem_drop (List.mem_of_mem_head? h), by decide⟩

/-- A live vault is never reassigned by any atom, whoever executes it. -/
theorem owner_kept_live44 (current key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (row : OwnerRow44 current b a) (live : Live11 (b key)) :
    (a key).copied_owner = (b key).copied_owner :=
  owner_kept_nonzero44 current key b a row (live_nonzero44 _ live)

/-- Adopted atom rules of class (c), with no owner premise: the owner-only data frame and the
RuntimeOwnerChange8 projection, with `cur` the program of the enclosing call. -/
def ForeignRules44 (token : solana_pubkey.Pubkey) : solana_pubkey.Pubkey → Execution21 → Prop
  | cur, .atom b a => AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 cur token b a ∧
      OwnerRow44 cur b a
  | cur, .seq a b => ForeignRules44 token cur a ∧ ForeignRules44 token cur b
  | _, .call ix _ _ _ _ _ body => ForeignRules44 token ix.program_id body

theorem frames_owner44 (pool token key : solana_pubkey.Pubkey) (tree : Execution21) :
    ∀ (cur : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey), cur ≠ token →
    ForeignOnly43 pool token tree → AllCallsSucceeded tree → Endpoints4 pool token anc tree →
    ForeignRules44 token cur tree → (tree.pre key).copied_owner = token →
    Frames4 pool token key anc tree ∧ (tree.post key).copied_owner = token ∧
      (tree.post key).copied_data = (tree.pre key).copied_data := by
  induction tree with
  | atom b a =>
    intro cur anc hcur _ _ _ w own
    have own' : (b key).copied_owner = token := own
    have data := w.1 key own' hcur
    exact ⟨data, owner_kept_foreign44 cur token key b a w.2 own' hcur, data⟩
  | seq x y ihx ihy =>
    intro cur anc hcur f ab ep w own
    obtain ⟨link, ex, ey⟩ := ep
    have h1 := ihx cur anc hcur f.1 ab.1 ex w.1 own
    have h2 := ihy cur anc hcur f.2 ab.2 ey w.2 (by rw [← link]; exact h1.2.1)
    refine ⟨⟨h1.1, h2.1⟩, h2.2.1, ?_⟩
    have l : (x.post key).copied_data = (y.pre key).copied_data := by rw [link]
    show (y.post key).copied_data = (x.pre key).copied_data
    rw [h2.2.2, ← l, h1.2.2]
  | call ix infos sg b a success body ih =>
    intro cur anc hcur f ab ep w own
    obtain ⟨hs, abb⟩ := ab
    subst hs
    obtain ⟨hpre, hpost, epb⟩ := ep rfl f.2.1 (fun h => absurd h f.1)
    have h := ih ix.program_id (anc ++ [ix.program_id]) f.2.1 f.2.2 abb epb w
      (by rw [hpre]; exact own)
    have postEq : (Execution21.call ix infos sg b a true body).post = a := by simp [Execution21.post]
    refine ⟨fun _ _ _ => h.1, ?_, ?_⟩
    · rw [postEq, ← hpost]; exact h.2.1
    · rw [postEq, ← hpost]
      have := h.2.2
      rw [hpre] at this
      exact this

/-- The adopted complete-trace relation carries the tree wiring. -/
theorem endpoints_of_raw6 (writes : Writes6) (exec : Exec6) (pool token : solana_pubkey.Pubkey)
    (e : Execution21) : ∀ anc : List solana_pubkey.Pubkey, Raw6 writes exec e → Endpoints4 pool token anc e := by
  induction e with
  | atom b a => intro anc _; trivial
  | seq x y ihx ihy =>
    intro anc v
    exact ⟨v.2.2, ihx anc v.1, ihy anc v.2.1⟩
  | call ix infos sg b a success body ih =>
    intro anc v
    intro _ _ _
    exact ⟨v.2.2.1, v.2.2.2, ih _ v.2.1⟩

#print axioms owner_kept_foreign44
#print axioms owner_kept_nonzero44
#print axioms live_nonzero44
#print axioms frames_owner44
#print axioms endpoints_of_raw6
end AspisRefine.BorrowFix44
end
