import AspisToggleImage51
import AspisTxClass51

/-! Round 51, part 3b. A one-root third-party Token transaction in the class `token` of `TxClass51`, generically.

`oneTx51 ix s s'` is a committed transaction with one root, the Token-program call `ix` from the state `s` to the state `s'`
(trivial body, no signer), and `oneExec51 ix s s'` is the execution relation that succeeds exactly at `(ix, s)` with result `s'`.
`token_one_class51` puts it in `TxClass51.token` from per-call facts about `(ix, s, s')` only:

* `hdec`: the adopted decoder reads `op0` from `ix`, whatever the ancestors;
* `heff`: `RawEffect3 op0 k (s k) (s' k)` at every non-native Initialized image `s k` (the instance of `amountEffect3`);
* `hno`: no positive debit of a non-native Initialized image (the instance of `rawAuthority16`);
* `hFt`, `hFb`: the instance of row F (`frozenRefuses49`): no endpoint of a transfer or burn is frozen;
* `hG`: the instance of row G (`freezeThawState49`); `hH`: the instance of row H (`frozenOnlyThawClose50`);
* `hcust`: the packed alternative of `rawCustody16` at the vault image of `initial`'s configuration;
* the named domain facts `Canonical11`, `Initial11`, `OrdinaryAuthority16` at `s`, the initial width, and `token ≠ pool`.

The three contract rows and `amountEffect3` and `rawCustody16`, `rawAuthority16` are not assumed for all calls: they are
proved for the one call `(ix, s, s')` that the exec relation admits, from the per-call facts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix48 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

def oneRoot51 (ix : solana_instruction.Instruction) (s s' : PhysicalAccountState) : Execution21 :=
  .call ix emptyInfos6 [] s s' true (.atom s s')

def oneTx51 (ix : solana_instruction.Instruction) (s s' : PhysicalAccountState) : ObservedTransaction13 :=
  (⟨[oneRoot51 ix s s'], s, s, s', s, true⟩, [(oneRoot51 ix s s', [])])

def oneExec51 (ix : solana_instruction.Instruction) (s s' : PhysicalAccountState) : Exec6 :=
  fun i st => if i = ix ∧ st = s then some s' else none

theorem rawEffect_unchanged51 (k : solana_pubkey.Pubkey) (b a : account_write.AccountCopyV1) (n : Nat)
    (hb : vaultAmount1 b = some n) (ha : vaultAmount1 a = some n) (hbytes : amountBytes3 a = amountBytes3 b) :
    RawEffect3 AmountOp3.unchanged k b a :=
  ⟨n, hb, amount_lt44 _ _ hb, n, ha, amount_lt44 _ _ ha, by simp [movement3], fun _ => hbytes⟩

theorem token_one_class51 (pool token system pda mint key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction) (s s' : PhysicalAccountState)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : token ≠ pool) (canonical : Canonical11 pool pda) (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165)
    (hprog : ix.program_id = token) (pdaOrdinary : OrdinaryAuthority16 token pda s)
    (op0 : AmountOp3) (hdec : ∀ anc, instructionOp3 (ix, anc) = some op0)
    (heff : ∀ k, NonNative3 token (s k) → RawEffect3 op0 k (s k) (s' k))
    (hno : ∀ k, NonNative3 token (s k) → (movement3 k op0).2 = 0)
    (hFt : ∀ sd d n, op0 = AmountOp3.transfer sd d n → ¬ FrozenAccount48 token (s sd) ∧ ¬ FrozenAccount48 token (s d))
    (hFb : ∀ sd n, op0 = AmountOp3.burn sd n → ¬ FrozenAccount48 token (s sd))
    (hG : ∀ (tag : U8) (k : solana_pubkey.Pubkey), ix.data.slice.val.head? = some tag → metaKey1 ix 0 = some k →
      (tag = 10#u8 ∨ tag = 11#u8) →
      (s' k).copied_owner = (s k).copied_owner ∧ (s' k).copied_lamports = (s k).copied_lamports ∧
      (s' k).copied_data.deref.val = (s k).copied_data.deref.val.set 108 (if tag = 10#u8 then 2#u8 else 1#u8))
    (hH : ∀ k, FrozenNonNative50 token (s k) →
      (ix.data.slice.val.head? = some 11#u8 ∧ metaKey1 ix 0 = some k) ∨
      (ix.data.slice.val.head? = some 9#u8 ∧ metaKey1 ix 0 = some k ∧ (s' k).copied_data.deref.val = []) ∨
      ((s' k).copied_owner = (s k).copied_owner ∧ (s' k).copied_data = (s k).copied_data))
    (hcust : ∀ k, Live11 (s k) → custodyConfigurationBytes (s k) = custodyConfigurationBytes initial →
      PackedEffect11 (s k) (s' k) ∧ Live11 (s' k)) :
    TxClass51 pool token key initial (oneTx51 ix s s')
      [scopedReceipts16 token [] (oneRoot51 ix s s')] := by
  have postEq : (oneRoot51 ix s s').post = s' := by simp [oneRoot51, Execution21.post]
  refine TxClass51.token system pda canonical ⟨mint, init⟩ rfl rfl
    (Thread21.cons _ [] _ _ rfl (by rw [postEq]; exact Thread21.nil _)) rfl
    ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent ?_ ?_ ?_ (fun _ _ => True)
    (oneExec51 ix s s') ?_ ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp [oneTx51] at he
    subst he
    exact ⟨rfl, trivial⟩
  · intro r hr
    simp [oneTx51] at hr
    subst hr
    exact ⟨ix, emptyInfos6, [], s, s', true, .atom _ _, rfl⟩
  · intro r hr
    simp [oneTx51] at hr
    subst hr
    exact ⟨fun h => notPool (hprog.symm.trans h), trivial⟩
  · intro r hr
    simp [oneTx51] at hr
    subst hr
    refine ⟨?_, trivial, rfl, rfl⟩
    simp [Invoke6, oneExec51]
  · intro r before after k hp nn hex
    obtain ⟨ix', anc⟩ := r
    simp only [oneExec51] at hex
    split_ifs at hex with h
    injection hex with hex
    obtain ⟨hix, hbefore⟩ := h
    subst hix hbefore
    exact ⟨op0, hdec anc, by rw [← hex]; exact heff k nn⟩
  · intro r before after sd d n hp hex
    obtain ⟨ix', anc⟩ := r
    simp only [oneExec51] at hex
    split_ifs at hex with h
    injection hex with hex
    obtain ⟨hix, hbefore⟩ := h
    subst hix hbefore
    refine ⟨fun hop => ?_, fun hop => ?_⟩
    · rw [hdec anc] at hop
      exact hFt sd d n (Option.some.inj hop)
    · rw [hdec anc] at hop
      exact hFb sd n (Option.some.inj hop)
  · intro r before after k tag hp hex htag hmeta htog
    obtain ⟨ix', anc⟩ := r
    simp only [oneExec51] at hex
    split_ifs at hex with h
    injection hex with hex
    obtain ⟨hix, hbefore⟩ := h
    subst hix hbefore
    rw [← hex]
    exact hG tag k htag hmeta htog
  · intro r before after k hp hex fr
    obtain ⟨ix', anc⟩ := r
    simp only [oneExec51] at hex
    split_ifs at hex with h
    injection hex with hex
    obtain ⟨hix, hbefore⟩ := h
    subst hix hbefore
    rw [← hex]
    exact hH k fr
  · intro r hr ix' infos sg b a s2 body h
    simp [oneTx51] at hr
    subst hr
    simp only [oneRoot51] at h
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1
    refine ⟨fun _ _ => pdaOrdinary, ?_, ?_, fun h => absurd h List.not_mem_nil,
      fun h => absurd (hprog.symm.trans h) notPool, fun _ h _ => absurd hprog h⟩
    · intro _ _ k _ _ live cfg _
      rw [← h4, ← h5] at *
      exact Or.inl (hcust k live cfg)
    · intro _ _ k anc op _ _ _ _ nn dec pos
      rw [hdec anc] at dec
      injection dec with dec
      subst dec
      have := hno k nn
      omega

#print axioms token_one_class51
end AspisRefine.BorrowFix51
end
