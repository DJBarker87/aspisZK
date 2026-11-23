import contracts.SPL_LEGACY_EXEC21_frozenRefuses48
import AspisTxClass47

/-! Round 48, part 1. What row F (`frozenRefuses48`, OWNER-DECISIONS item 21) gives for the not-frozen assumption of the
vault solvency claim, and exactly where the assumption is still needed.

The assumption lives in `NonNative3` (state byte 1), which `TokenEffects4` (hence `PhysicalTransaction4`, hence every
statement of the six kinds and the sequence theorem) demands at the vault before every successful Token call.

Proved here:
* `nonNative3_iff48`: `NonNative3` is the shape (owner, length 165, native bytes) plus state byte 1.
* `nonNative_of_touch48`: from row F, a successful Token instruction that decodes as a transfer, burn or close at the
  vault, a live vault (`Live11`) and the shape, the vault satisfies `NonNative3`; row F removes exactly the state byte
  part of the assumption at such a call.
* `no_debit_frozen48`: at a frozen vault no decoded operation has a debit from it.
* `tokenEffects4_nonNative48`, `tokenEffects4_excludes_frozen48`: the definition of `TokenEffects4` makes every
  successful Token call at the vault carry `NonNative3`, so no transaction with such a call at a frozen vault is a
  `PhysicalTransaction4`, whether or not the SPL program would accept the call.
* `frozen_amount_gap48`: row F and the adopted `amountEffect3` do not determine the amount of a frozen account after a
  successful instruction that decodes as `unchanged` (for example Thaw, tag 11): an execution function satisfying both
  rows empties a frozen account. Row F speaks only of transfer, burn and close; `amountEffect3` has the domain
  `NonNative3`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix48
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.Pool.VaultCons
open AspisRefine.Pool.VaultConfig.Split11
attribute [local instance] Classical.propDecidable

/-- The part of `NonNative3` other than the state byte. -/
def NonNativeShape48 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1) : Prop :=
  a.copied_owner = token ∧ a.copied_data.deref.val.length = 165 ∧
  (a.copied_data.deref.val.drop 109).take 4 = List.replicate 4 (0#u8)

theorem nonNative3_iff48 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1) :
    NonNative3 token a ↔ NonNativeShape48 token a ∧ a.copied_data.deref.val[108]? = some (1#u8) := by
  unfold NonNative3 NonNativeShape48
  constructor
  · rintro ⟨o, l, s, n⟩; exact ⟨⟨o, l, n⟩, s⟩
  · rintro ⟨⟨o, l, n⟩, s⟩; exact ⟨o, l, s, n⟩

/-- A live vault of the legacy shape that is not frozen has state byte 1. -/
theorem state_one_of_not_frozen48 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1)
    (live : Live11 a) (shape : NonNativeShape48 token a) (nf : ¬ FrozenAccount48 token a) :
    a.copied_data.deref.val[108]? = some (1#u8) := by
  have eq : stateByte11 a = a.copied_data.deref.val[108]? := by
    simp [stateByte11, List.head?_drop]
  unfold Live11 at live
  rw [eq] at live
  rcases live with h | h
  · exact h
  · exact absurd ⟨shape.1, shape.2.1, by simpa [List.head?_drop] using h⟩ nf

theorem nonNative_of_touch48 {exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState}
    {token key : solana_pubkey.Pubkey}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses48 exec token)
    (r : Receipt1) (b a : PhysicalAccountState) (op : AmountOp3)
    (program : r.1.program_id = token) (ran : exec r.1 b = some a) (decoded : instructionOp3 r = some op)
    (touch : (∃ d n, op = AmountOp3.transfer key d n) ∨ (∃ s n, op = AmountOp3.transfer s key n) ∨
      (∃ n, op = AmountOp3.burn key n) ∨ op = AmountOp3.close key)
    (live : Live11 (b key)) (shape : NonNativeShape48 token (b key)) : NonNative3 token (b key) := by
  rw [nonNative3_iff48]
  refine ⟨shape, state_one_of_not_frozen48 token (b key) live shape ?_⟩
  rcases touch with ⟨d, n, rfl⟩ | ⟨s, n, rfl⟩ | ⟨n, rfl⟩ | rfl
  · exact (rowF r b a key d n program ran).1 decoded |>.1
  · exact (rowF r b a s key n program ran).1 decoded |>.2
  · exact (rowF r b a key key n program ran).2.1 decoded
  · exact (rowF r b a key key 0 program ran).2.2 decoded

/-- At a frozen vault no decoded operation of a successful Token instruction debits it. -/
theorem no_debit_frozen48 {exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState}
    {token key : solana_pubkey.Pubkey}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses48 exec token)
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
    have h := (rowF r b a s s n program ran).2.1 decoded
    simp only [movement3]
    by_cases hs : s = key
    · exact absurd (hs ▸ frozen) h
    · simp [hs]
  | close s => simp [movement3]
  | unchanged => simp [movement3]

theorem tokenEffects4_nonNative48 (pool token key : solana_pubkey.Pubkey)
    (anc : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (body : Execution21)
    (h : TokenEffects4 pool token key anc (.call ix infos sg b a true body)) (program : ix.program_id = token) :
    NonNative3 token (b key) :=
  (h.1 program rfl).1

/-- A successful Token call at a frozen vault cannot occur in an execution satisfying `TokenEffects4`. -/
theorem tokenEffects4_excludes_frozen48 (pool token key : solana_pubkey.Pubkey)
    (anc : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (body : Execution21)
    (h : TokenEffects4 pool token key anc (.call ix infos sg b a true body)) (program : ix.program_id = token)
    (frozen : FrozenAccount48 token (b key)) : False := by
  have nn := tokenEffects4_nonNative48 pool token key anc ix infos sg b a body h program
  obtain ⟨-, -, s, -⟩ := nn
  obtain ⟨-, -, f⟩ := frozen
  simp [List.head?_drop] at f
  rw [f] at s
  cases s

theorem le_zero48 (k : Nat) : littleEndian1 (List.replicate k (0#u8)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, littleEndian1, ih]

/-- Row F and `amountEffect3` do not fix the amount of a frozen account. -/
theorem frozen_amount_gap48 (token key : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (program : ix.program_id = token) (data : ix.data.slice.val = [11#u8]) :
    ∃ (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
      (b a : PhysicalAccountState),
      AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses48 exec token ∧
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
  refine ⟨exec, b, a, ?_, ?_, ?_, frozenImg, ?_, ?_⟩
  · intro r before after s d n _ ran
    simp only [exec] at ran
    split_ifs at ran with h
    · have : r.1 = ix := h.1
      have dec := decode r.2
      have : instructionOp3 r = some AmountOp3.unchanged := by
        have : r = (ix, r.2) := Prod.ext h.1 rfl
        rw [this]; exact dec
      refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> simp [this] at h'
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

#print axioms nonNative_of_touch48
#print axioms no_debit_frozen48
#print axioms tokenEffects4_excludes_frozen48
#print axioms frozen_amount_gap48
end AspisRefine.BorrowFix48
end
