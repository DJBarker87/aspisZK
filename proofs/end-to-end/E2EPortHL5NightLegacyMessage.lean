import Aeneas

set_option autoImplicit false

namespace AspisE2E.PortH.L5.Night.LegacyMessage

open Aeneas Aeneas.Std

abbrev Bytes := List U8

/-- Solana's canonical compact u16, returning the unread suffix. -/
def shortLength : Bytes → Option (Nat × Bytes)
  | a :: rest =>
    if a.val < 128 then some (a.val, rest) else
      match rest with
      | b :: rest =>
        if b.val < 128 then
          if b.val = 0 then none else some (a.val - 128 + 128 * b.val, rest)
        else
          match rest with
          | c :: rest =>
            if 0 < c.val ∧ c.val < 4 then
              some (a.val - 128 + 128 * (b.val - 128) + 16384 * c.val, rest)
            else none
          | [] => none
      | [] => none
  | [] => none

def takeExact (size : Nat) (bytes : Bytes) : Option (Bytes × Bytes) :=
  let (field, suffix) := bytes.splitAt size
  if field.length = size then some (field, suffix) else none

private def readMany {α : Type} (read : Bytes → Option (α × Bytes)) :
    Nat → Bytes → Option (List α × Bytes)
  | 0, bytes => some ([], bytes)
  | n + 1, bytes => do
    let (item, rest) ← read bytes
    let (items, suffix) ← readMany read n rest
    pure (item :: items, suffix)

structure Instruction where
  program : U8
  accounts : Bytes
  data : Bytes

def readInstruction : Bytes → Option (Instruction × Bytes)
  | program :: rest => do
    let (numAccounts, rest) ← shortLength rest
    let (accounts, rest) ← takeExact numAccounts rest
    let (numData, rest) ← shortLength rest
    let (data, rest) ← takeExact numData rest
    pure (⟨program, accounts, data⟩, rest)
  | [] => none

structure Message where
  required : Nat
  readonlySigned : Nat
  readonlyUnsigned : Nat
  keys : List Bytes
  blockhash : Bytes
  instructions : List Instruction

/-- The legacy body of a versioned message, including all ordered keys and
instructions. Require the entire byte list to be consumed. -/
def decode : Bytes → Option Message
  | required :: readonlySigned :: readonlyUnsigned :: rest => do
    if 128 ≤ required.val then none else
      let (numKeys, rest) ← shortLength rest
      let (keys, rest) ← readMany (takeExact 32) numKeys rest
      let (blockhash, rest) ← takeExact 32 rest
      let (numIx, rest) ← shortLength rest
      let (instructions, suffix) ← readMany readInstruction numIx rest
      if suffix.isEmpty then
        pure ⟨required.val, readonlySigned.val, readonlyUnsigned.val, keys, blockhash, instructions⟩
      else none
  | _ => none

def Message.sanitized (m : Message) : Bool :=
  decide (m.required + m.readonlyUnsigned ≤ m.keys.length ∧ m.readonlySigned < m.required) &&
    m.instructions.all (fun ix =>
      decide (0 < ix.program.val ∧ ix.program.val < m.keys.length) &&
        ix.accounts.all (fun i => decide (i.val < m.keys.length)))

/-- A compact length of 128 uses both bytes, and its aliased form is rejected. -/
theorem shortLength_boundaries :
    shortLength [128#u8, 1#u8, 9#u8] = some (128, [9#u8]) ∧
    shortLength [128#u8, 0#u8, 9#u8] = none ∧
    shortLength [255#u8, 255#u8, 3#u8] = some (65535, []) ∧
    shortLength [128#u8, 128#u8, 4#u8] = none := by decide

def fixtureBytes : Bytes :=
  [1#u8, 0#u8, 1#u8, 2#u8] ++ List.replicate 32 3#u8 ++ List.replicate 32 4#u8 ++
    List.replicate 32 5#u8 ++ [1#u8, 1#u8, 3#u8, 0#u8, 1#u8, 0#u8, 1#u8, 6#u8]

/-- This message has a writable payer, a second key, and one instruction
that names the payer twice. The bytes and duplicate references survive. -/
theorem fixture_decodes :
    ∃ m, decode fixtureBytes = some m ∧ m.sanitized = true ∧ m.required = 1 ∧
      m.instructions[0]? = some ⟨1#u8, [0#u8, 1#u8, 0#u8], [6#u8]⟩ := by
  let m : Message :=
    ⟨1, 0, 1, [List.replicate 32 3#u8, List.replicate 32 4#u8], List.replicate 32 5#u8,
      [⟨1#u8, [0#u8, 1#u8, 0#u8], [6#u8]⟩]⟩
  exact ⟨m, rfl, rfl, rfl, rfl⟩

theorem fixture_rejects_trailing_byte : decode (fixtureBytes ++ [0#u8]) = none := by rfl

#print axioms shortLength_boundaries
#print axioms fixture_decodes
#print axioms fixture_rejects_trailing_byte

end AspisE2E.PortH.L5.Night.LegacyMessage
