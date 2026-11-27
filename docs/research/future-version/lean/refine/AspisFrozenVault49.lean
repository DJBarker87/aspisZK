import contracts.SPL_LEGACY_EXEC21_frozenRefuses49
import contracts.SPL_LEGACY_EXEC21_freezeThawState49
import AspisFrozenVault48

/-! Round 49, part 1. Rows F (corrected, `frozenRefuses49`: transfer and burn, the lines 249 and 601 of the pinned processor)
and G (`freezeThawState49`, item 25) applied to the not-frozen assumption of the vault solvency claim.

Proved here:
* `nonNative_of_touch49`: `nonNative_of_touch48` with the corrected row: a successful Token instruction decoding to a transfer or
  burn that has the vault as source or destination, a live vault and the legacy shape give `NonNative3` (state byte 1).
* `no_debit_frozen49`: at a frozen vault no successful decoded transfer or burn debits it.
* `instructionOp3_toggle49`: a Token instruction whose first data byte is 10 or 11 decodes as `unchanged`.
* `toggle_effect49`: with row G, a successful freeze or thaw whose first account is the vault, on a 165-byte vault image,
  satisfies `RawEffect3 .unchanged` at the vault, whatever the state byte before. This is the effect `amountEffect3` would
  give if its domain `NonNative3` were widened, for these two instructions only.
* `thaw_gap48_excluded49`: the phenomenon of `frozen_amount_gap48` (a Thaw leaving the vault image empty) contradicts row G.
* `frozen_gap_unrelated49`: rows F (corrected), G and `amountEffect3` do NOT determine the amount of a frozen account after a
  successful Token instruction that is neither a freeze nor a thaw nor a transfer or burn at that account (example: tag 24).
  So the remaining use of the not-frozen assumption, for third-party Token calls, is located and cannot be removed with these
  three rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix49
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix48 AspisRefine.Pool.VaultCons
open AspisRefine.Pool.VaultConfig.Split11
attribute [local instance] Classical.propDecidable

theorem nonNative_of_touch49 {exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState}
    {token key : solana_pubkey.Pubkey}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (r : Receipt1) (b a : PhysicalAccountState) (op : AmountOp3)
    (program : r.1.program_id = token) (ran : exec r.1 b = some a) (decoded : instructionOp3 r = some op)
    (touch : (∃ d n, op = AmountOp3.transfer key d n) ∨ (∃ s n, op = AmountOp3.transfer s key n) ∨
      (∃ n, op = AmountOp3.burn key n))
    (live : Live11 (b key)) (shape : NonNativeShape48 token (b key)) : NonNative3 token (b key) := by
  rw [nonNative3_iff48]
  refine ⟨shape, state_one_of_not_frozen48 token (b key) live shape ?_⟩
  rcases touch with ⟨d, n, rfl⟩ | ⟨s, n, rfl⟩ | ⟨n, rfl⟩
  · exact (rowF r b a key d n program ran).1 decoded |>.1
  · exact (rowF r b a s key n program ran).1 decoded |>.2
  · exact (rowF r b a key key n program ran).2 decoded

theorem no_debit_frozen49 {exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState}
    {token key : solana_pubkey.Pubkey}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (r : Receipt1) (b a : PhysicalAccountState) (op : AmountOp3)
    (program : r.1.program_id = token) (ran : exec r.1 b = some a) (decoded : instructionOp3 r = some op)
    (frozen : FrozenAccount48 token (b key)) : (movement3 key op).2 = 0 := by
  cases op with
  | transfer s d n =>
    have h := (rowF r b a s d n program ran).1 decoded
    simp only [movement3]
    by_cases e : s = d
    · simp [e]
    · by_cases hs : s = key
      · exact absurd (hs ▸ frozen) h.1
      · simp [e, hs]
  | mint d n => simp [movement3]
  | burn s n =>
    have h := (rowF r b a s s n program ran).2 decoded
    simp only [movement3]
    by_cases hs : s = key
    · exact absurd (hs ▸ frozen) h
    · simp [hs]
  | close s => simp [movement3]
  | unchanged => simp [movement3]

theorem instructionOp3_toggle49 (r : Receipt1) (tag : U8) (head : r.1.data.slice.val.head? = some tag)
    (t : tag = 10#u8 ∨ tag = 11#u8) : instructionOp3 r = some AmountOp3.unchanged := by
  rcases t with rfl | rfl <;>
  simp [instructionOp3, decodedFlow1, fallbackOp3, head]

theorem set_amount49 (l : List U8) (v : U8) :
    ((l.set 108 v).drop 64).take 8 = (l.drop 64).take 8 := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_set]
  split_ifs with h1 h2 <;> first | rfl | omega

theorem amount_lt49 (l : List U8) (w : l.length = 165) : littleEndian1 ((l.drop 64).take 8) < 2 ^ 64 := by
  have hb := littleEndian_bound3 ((l.drop 64).take 8)
  have hl : ((l.drop 64).take 8).length = 8 := by simp [List.length_take, List.length_drop, w]
  rw [hl] at hb
  calc _ < 256 ^ 8 := hb
    _ = 2 ^ 64 := by norm_num

theorem toggle_effect49 {exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState}
    {token key : solana_pubkey.Pubkey}
    (rowG : AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token)
    (r : Receipt1) (b a : PhysicalAccountState) (tag : U8)
    (program : r.1.program_id = token) (ran : exec r.1 b = some a)
    (head : r.1.data.slice.val.head? = some tag) (first : metaKey1 r.1 0 = some key)
    (t : tag = 10#u8 ∨ tag = 11#u8)
    (width : (b key).copied_data.deref.val.length = 165) :
    instructionOp3 r = some AmountOp3.unchanged ∧ RawEffect3 AmountOp3.unchanged key (b key) (a key) := by
  refine ⟨instructionOp3_toggle49 r tag head t, ?_⟩
  obtain ⟨-, -, data⟩ := rowG r b a key tag program ran head first t
  have len : (a key).copied_data.deref.val.length = 165 := by rw [data, List.length_set]; exact width
  have amt : amountBytes3 (a key) = amountBytes3 (b key) := by
    unfold amountBytes3; rw [data]; exact set_amount49 _ _
  have vb : vaultAmount1 (b key) = some (littleEndian1 (((b key).copied_data.deref.val.drop 64).take 8)) := by
    simp [vaultAmount1, width]
  have va : vaultAmount1 (a key) = some (littleEndian1 (((b key).copied_data.deref.val.drop 64).take 8)) := by
    have e : (((a key).copied_data.deref.val.drop 64).take 8) = (((b key).copied_data.deref.val.drop 64).take 8) := amt
    simp [vaultAmount1, len, e]
  have lt := amount_lt49 _ width
  refine ⟨_, vb, lt, _, va, lt, by simp [movement3], fun _ => amt⟩

/-- Row G closes the phenomenon of `frozen_amount_gap48`: a successful thaw whose first account is the vault keeps the
vault's amount observation. -/
theorem thaw_amount49 {exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState}
    {token key : solana_pubkey.Pubkey}
    (rowG : AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token)
    (ix : solana_instruction.Instruction) (b a : PhysicalAccountState)
    (program : ix.program_id = token) (data : ix.data.slice.val = [11#u8])
    (first : metaKey1 ix 0 = some key) (ran : exec ix b = some a)
    (width : (b key).copied_data.deref.val.length = 165) :
    vaultAmount1 (a key) = vaultAmount1 (b key) := by
  obtain ⟨-, x, hx, -, y, hy, -, eq, -⟩ := toggle_effect49 (key := key) rowG (ix, []) b a 11#u8 program ran
    (by simp [data]) first (Or.inr rfl) width
  rw [hx, hy]
  congr 1

theorem thaw_gap48_excluded49 {exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState}
    {token key : solana_pubkey.Pubkey}
    (rowG : AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token)
    (ix : solana_instruction.Instruction) (b a : PhysicalAccountState)
    (program : ix.program_id = token) (data : ix.data.slice.val = [11#u8])
    (first : metaKey1 ix 0 = some key) (ran : exec ix b = some a)
    (width : (b key).copied_data.deref.val.length = 165) :
    ¬ (vaultAmount1 (b key) = some 0 ∧ vaultAmount1 (a key) = none) := by
  rintro ⟨h0, h1⟩
  have := thaw_amount49 rowG ix b a program data first ran width
  rw [h0, h1] at this
  cases this

/-- Rows F (corrected), G and `amountEffect3` do not fix the amount of a frozen account across an instruction that is neither
a freeze, a thaw nor a transfer or burn at it: an `exec` satisfying all three empties the frozen account at tag 24. -/
theorem frozen_gap_unrelated49 (token key : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (program : ix.program_id = token) (data : ix.data.slice.val = [24#u8]) :
    ∃ (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
      (b a : PhysicalAccountState),
      AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token ∧
      AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token ∧
      AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token ∧
      exec ix b = some a ∧ FrozenAccount48 token (b key) ∧
      vaultAmount1 (b key) = some 0 ∧ vaultAmount1 (a key) = none := by
  let img : account_write.AccountCopyV1 :=
    ⟨token, 0#u64, ⟨Slice.from (List.replicate 108 (0#u8) ++ [2#u8] ++ List.replicate 56 (0#u8)) (by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      scalar_tac)⟩⟩
  let gone : account_write.AccountCopyV1 := ⟨token, 0#u64, ⟨Slice.from [] (by simp)⟩⟩
  let b : PhysicalAccountState := fun _ => img
  let a : PhysicalAccountState := fun k => if k = key then gone else img
  let exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState :=
    fun i s => if i = ix ∧ s = b then some a else none
  have bytes : img.copied_data.deref.val = List.replicate 108 (0#u8) ++ [2#u8] ++ List.replicate 56 (0#u8) := by
    simp only [img, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val]
  have size : img.copied_data.deref.val.length = 165 := by
    rw [bytes]; simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  have st : (img.copied_data.deref.val.drop 108).head? = some (2#u8) := by
    rw [bytes, List.append_assoc]
    rw [List.drop_left' (by simp)]
    simp
  have frozenImg : FrozenAccount48 token img := ⟨rfl, size, st⟩
  have decode : ∀ anc : List solana_pubkey.Pubkey, instructionOp3 (ix, anc) = some AmountOp3.unchanged := by
    intro anc
    simp [instructionOp3, decodedFlow1, fallbackOp3, data, metaKey1]
  refine ⟨exec, b, a, ?_, ?_, ?_, ?_, frozenImg, ?_, ?_⟩
  · intro r before after s d n _ ran
    simp only [exec] at ran
    split_ifs at ran with h
    · have e : r = (ix, r.2) := Prod.ext h.1 rfl
      have dec : instructionOp3 r = some AmountOp3.unchanged := by rw [e]; exact decode r.2
      refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> simp [dec] at h'
  · intro r before after s tag _ ran head first t
    simp only [exec] at ran
    split_ifs at ran with h
    · have hd : r.1.data.slice.val = [24#u8] := by rw [h.1]; exact data
      rw [hd] at head
      simp at head
      subst head
      rcases t with t | t <;> exact absurd t (by decide)
  · intro r before after k _ nn ran
    simp only [exec] at ran
    split_ifs at ran with h
    · obtain ⟨-, -, s, -⟩ := nn
      rw [h.2] at s
      have st' : img.copied_data.deref.val[108]? = some (2#u8) := by rw [← List.head?_drop]; exact st
      change img.copied_data.deref.val[108]? = some (1#u8) at s
      rw [st'] at s
      exact absurd (Option.some.inj s) (by decide)
  · simp [exec]
  · have amt : (img.copied_data.deref.val.drop 64).take 8 = List.replicate 8 (0#u8) := by
      rw [bytes, List.append_assoc, List.drop_append_of_le_length (by simp)]
      rw [List.take_append_of_le_length (by simp)]
      simp [-List.reduceReplicate, List.drop_replicate, List.take_replicate]
    show vaultAmount1 img = some 0
    simp only [vaultAmount1, size, ite_true, amt]
    rw [le_zero48]
  · simp [vaultAmount1, a, gone, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val]

#print axioms nonNative_of_touch49
#print axioms no_debit_frozen49
#print axioms toggle_effect49
#print axioms thaw_amount49
#print axioms thaw_gap48_excluded49
#print axioms frozen_gap_unrelated49
end AspisRefine.BorrowFix49
end
