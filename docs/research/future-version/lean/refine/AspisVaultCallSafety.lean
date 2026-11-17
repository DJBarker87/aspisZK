import AspisPoolLoggedRuntime28

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

/-- Exact SDK builder provenance for System CPIs. These are not Token builders. -/
inductive SystemBuilt (ix : solana_instruction.Instruction) : Prop where
  | create (payer account : solana_pubkey.Pubkey) (lamports space : U64) (owner : solana_pubkey.Pubkey)
      (h : solana_system_interface.instruction.create_account payer account lamports space owner = .ok ix)
  | transfer (payer account : solana_pubkey.Pubkey) (lamports : U64)
      (h : solana_system_interface.instruction.transfer payer account lamports = .ok ix)
  | allocate (account : solana_pubkey.Pubkey) (space : U64)
      (h : solana_system_interface.instruction.allocate account space = .ok ix)
  | assign (account owner : solana_pubkey.Pubkey)
      (h : solana_system_interface.instruction.assign account owner = .ok ix)
  | createSeed (payer account base : solana_pubkey.Pubkey) (seed : Str) (lamports space : U64)
      (owner : solana_pubkey.Pubkey)
      (h : solana_system_interface.instruction.create_account_with_seed payer account base seed lamports space owner = .ok ix)
  | allocateSeed (account base : solana_pubkey.Pubkey) (seed : Str) (space : U64) (owner : solana_pubkey.Pubkey)
      (h : solana_system_interface.instruction.allocate_with_seed account base seed space owner = .ok ix)
  | assignSeed (account base : solana_pubkey.Pubkey) (seed : Str) (owner : solana_pubkey.Pubkey)
      (h : solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ix)

def SafeIx (ix : solana_instruction.Instruction) : Prop :=
  SystemBuilt ix ∨ ∃ tag tail, ix.data.val = tag :: tail ∧ (tag = 12#u8 ∨ tag = 18#u8)

def instruction {R : Type} : CallRecord R → solana_instruction.Instruction
  | .invoke _ _ ix _ _ => ix
  | .invoke_signed _ _ ix _ _ _ => ix
  | .invoke_copy_v1 _ _ ix _ _ _ => ix
  | .invoke_copy_two_v1 _ _ ix _ _ _ _ => ix
  | .invoke_signed_copy_v1 _ _ ix _ _ _ _ => ix
  | .invoke_signed_copy_owner_and_account_v1 _ _ ix _ _ _ _ _ => ix
  | .invoke_signed_copy_two_v1 _ _ ix _ _ _ _ _ => ix

def GoodLog {R : Type} (state : R × List (CallRecord R)) : Prop :=
  ∀ record ∈ state.2, SafeIx (instruction record)

private theorem push_values {T : Type} (v out : alloc.vec.Vec T) (x : T)
    (h : alloc.vec.Vec.push v x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have he := Result.ok_injective h
    cases he
    simp only [alloc.vec.Vec.from_val,List.concat_eq_append]
  · exact False.elim (Result.fail_not_ok h)

private theorem extend_values {T : Type} (clone : core.clone.Clone T)
    (v out : alloc.vec.Vec T) (s : Slice T)
    (h : alloc.vec.Vec.extend_from_slice clone v s = .ok out) :
    ∃ tail, out.val = v.val ++ tail := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨xs,hxs,h⟩ := bind_ok_inv _ _ _ h
    have he := Result.ok_injective h
    cases he
    exact ⟨_,alloc.vec.Vec.from_val _ _⟩
  · exact False.elim (Result.fail_not_ok h)

theorem push_head (v out : alloc.vec.Vec U8) (tag x : U8) (tail : List U8)
    (hv : v.val = tag :: tail) (h : alloc.vec.Vec.push v x = .ok out) :
    ∃ rest, out.val = tag :: rest := by
  rw [push_values _ _ _ h,hv]
  exact ⟨_,rfl⟩

theorem extend_head (v out : alloc.vec.Vec U8) (tag : U8) (tail : List U8) (s : Slice U8)
    (hv : v.val = tag :: tail)
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok out) :
    ∃ rest, out.val = tag :: rest := by
  obtain ⟨rest,he⟩ := extend_values _ _ _ _ h
  rw [he,hv]
  exact ⟨_,rfl⟩

theorem initial_push (capacity : Usize) (tag : U8) (out : alloc.vec.Vec U8)
    (h : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 capacity) tag = .ok out) :
    out.val = [tag] := by
  exact push_values _ _ _ h

/-- Returned logging primitive: all entries are retained, including ProgramError. -/
theorem append_good {R A : Type} (initial final : R × List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (answer : A)
    (good : ∀ before after answer, SafeIx (instruction (record before after answer)))
    (hi : GoodLog initial)
    (h : appendCall initial.1 initial.2 call record = .ok (answer,final)) : GoodLog final := by
  unfold appendCall at h
  obtain ⟨⟨a,s⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  cases he
  intro entry member
  rcases List.mem_append.mp member with left | right
  · exact hi entry left
  · obtain rfl := List.mem_singleton.mp right
    exact good _ _ _

#check @append_good
#print axioms append_good
#check @push_head
#print axioms push_head
#check @extend_head
#print axioms extend_head
#check @initial_push
#print axioms initial_push
end AspisRefine.Pool.VaultConfig
