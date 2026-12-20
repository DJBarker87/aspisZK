import E2EPortHL5NightLegacyMessage
import E2EPortHL5NightVaultPreparedPayment

set_option autoImplicit false

namespace AspisE2E.PortH.L5.Night.LegacyMessage

open Aeneas Aeneas.Std AspisX2
open AspisE2E.PortH.L5.Sat

abbrev Compiled (count : Nat) := Fin count × List (Fin count) × Slice U8

def loadedIndex (count : Nat) (b : U8) : Option (Fin count) :=
  if h : b.val < count then some ⟨b.val, h⟩ else none

def Instruction.resolve (count : Nat) (ix : Instruction) : Option (Compiled count) := do
  let program ← loadedIndex count ix.program
  let accounts ← ix.accounts.mapM (loadedIndex count)
  if fits : ix.data.length ≤ Usize.max then
    some (program, accounts, Slice.from ix.data fits)
  else none

def Message.resolve (count : Nat) (m : Message) : Option (List (Compiled count)) :=
  m.instructions.mapM (Instruction.resolve count)

private theorem mapOption_at {α β : Type} (f : α → Option β) {src : List α} {dst : List β}
    (run : src.mapM f = some dst) {k : Nat} {a : α} (srcAt : src[k]? = some a) :
    ∃ b, dst[k]? = some b ∧ f a = some b := by
  induction src generalizing dst k with
  | nil => simp at srcAt
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    cases picked : f x with
    | none => simp [picked] at run
    | some y =>
      cases rest : xs.mapM f with
      | none => simp [picked, rest] at run
      | some ys =>
        have eq : y :: ys = dst := by simpa [picked, rest] using run
        subst dst
        cases k with
        | zero =>
          have hx : x = a := by simpa using srcAt
          exact ⟨y, rfl, hx ▸ picked⟩
        | succ k =>
          obtain ⟨b, dstAt, converted⟩ := ih rest (by simpa using srcAt)
          exact ⟨b, by simpa using dstAt, converted⟩

theorem resolve_at {count : Nat} {m : Message} {compiled : List (Compiled count)}
    (run : m.resolve count = some compiled) {k : Nat} {ix : Instruction}
    (rawAt : m.instructions[k]? = some ix) :
    ∃ out, compiled[k]? = some out ∧ ix.resolve count = some out :=
  mapOption_at (Instruction.resolve count) run rawAt

/-- Positional resolution applies independently at each occurrence, so repeated
references keep both positions and resolve to the same finite index. -/
theorem Instruction.resolve_accounts {count : Nat} {ix : Instruction} {out : Compiled count}
    (run : ix.resolve count = some out) :
    out.1.val = ix.program.val ∧ out.2.2.val = ix.data ∧
    ∀ {k : Nat} {b : U8}, ix.accounts[k]? = some b →
      ∃ i, out.2.1[k]? = some i ∧ i.val = b.val := by
  unfold Instruction.resolve at run
  cases prog : loadedIndex count ix.program with
  | none => simp [prog] at run
  | some program =>
    cases args : ix.accounts.mapM (loadedIndex count) with
    | none => simp [prog, args] at run
    | some accounts =>
      split at run <;> rename_i fits
      · have equal : (program, accounts, Slice.from ix.data fits) = out := by
          simpa [prog, args] using run
        subst out
        have indexVal (raw : U8) (index : Fin count)
            (resolved : loadedIndex count raw = some index) : index.val = raw.val := by
          unfold loadedIndex at resolved
          split at resolved
          · injection resolved with eq
            rw [← eq]
          · contradiction
        refine ⟨indexVal _ _ prog, Slice.from_val _ _, ?_⟩
        intro k b rawAt
        obtain ⟨i, typedAt, converted⟩ := mapOption_at (loadedIndex count) args rawAt
        exact ⟨i, typedAt, indexVal _ _ converted⟩
      · simp [prog, args] at run

/-- Key bytes in the decoded static table in the exact order of the runtime's
injective loaded index map. Legacy messages have no loaded lookups. -/
def KeyTable {count : Nat} (keys : Fin count ↪ PK) (m : Message) : Prop :=
  List.Forall₂
    (fun key raw => ∃ a : Array U8 32#usize, solana_pubkey.Pubkey.to_bytes key = .ok a ∧ a.val = raw)
    (List.ofFn (fun i => keys i)) m.keys

theorem Message.requiredWithinStatic {count : Nat} {keys : Fin count ↪ PK} {m : Message}
    (keyBytes : KeyTable keys m) (sanitized : m.sanitized = true) :
    m.required ≤ (List.ofFn (fun i => keys i)).length := by
  have len := keyBytes.length_eq
  have header := of_decide_eq_true ((Bool.and_eq_true_iff.mp sanitized).1)
  omega

/-- Two occurrences of the same wire account byte retain both positions
and name the same loaded index. -/
theorem Instruction.resolve_repeated_account {count : Nat} {ix : Instruction} {out : Compiled count}
    (run : ix.resolve count = some out) {i j : Nat} {b : U8}
    (first : ix.accounts[i]? = some b) (second : ix.accounts[j]? = some b) :
    ∃ a, out.2.1[i]? = some a ∧ out.2.1[j]? = some a := by
  obtain ⟨_, _, positions⟩ := resolve_accounts run
  obtain ⟨a, firstAt, firstVal⟩ := positions first
  obtain ⟨c, secondAt, secondVal⟩ := positions second
  have eq : c = a := Fin.ext (secondVal.trans firstVal.symm)
  exact ⟨a, firstAt, eq ▸ secondAt⟩

theorem fixture_resolves_repeated_payer :
    ∃ m out, decode fixtureBytes = some m ∧ m.resolve 2 = some [out] ∧
      out.2.1.map Fin.val = [0, 1, 0] := by
  obtain ⟨m, decoded, _, _, _⟩ := fixture_decodes
  have concrete : m = ⟨1, 0, 1, [List.replicate 32 3#u8, List.replicate 32 4#u8],
      List.replicate 32 5#u8, [⟨1#u8, [0#u8, 1#u8, 0#u8], [6#u8]⟩]⟩ :=
    Option.some.inj (decoded.symm.trans (by rfl))
  subst m
  have one : 1 ≤ Usize.max := by
    cases System.Platform.numBits_eq <;> simp [Usize.max, Usize.numBits, *]
  have fits : [6#u8].length ≤ Usize.max := one
  refine ⟨_, ⟨1, [0, 1, 0], Slice.from [6#u8] fits⟩, decoded, ?_, rfl⟩
  simp [Message.resolve, Instruction.resolve, loadedIndex, one]

#print axioms resolve_at
#print axioms Instruction.resolve_accounts
#print axioms Instruction.resolve_repeated_account
#print axioms Message.requiredWithinStatic
#print axioms fixture_resolves_repeated_payer

end AspisE2E.PortH.L5.Night.LegacyMessage
