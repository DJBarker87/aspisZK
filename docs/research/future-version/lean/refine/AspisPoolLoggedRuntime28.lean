import AspisPoolHandlerExactCalls
import AspisPoolSeedCreationTrace

namespace AspisRefine.Pool.Logged28
open Aeneas Aeneas.Std AspisX2

/-- The runtime interface has exactly seven invoking methods and no non-invoking
methods. Keep each method's result type, ordered infos, seeds and copy indices. -/
inductive CallRecord (R : Type) where
  | invoke (before after : R) (instruction : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (result : core.result.Result Unit solana_program_error.ProgramError)
  | invoke_signed (before after : R) (instruction : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
      (result : core.result.Result Unit solana_program_error.ProgramError)
  | invoke_copy_v1 (before after : R) (instruction : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo) (index : Usize)
      (result : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
  | invoke_copy_two_v1 (before after : R) (instruction : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
      (result : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
  | invoke_signed_copy_v1 (before after : R) (instruction : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
      (result : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
  | invoke_signed_copy_owner_and_account_v1 (before after : R) (instruction : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (ownerIndex accountIndex : Usize)
      (result : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
  | invoke_signed_copy_two_v1 (before after : R) (instruction : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (first second : Usize)
      (result : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)

/-- Preserve Aeneas abort/divergence. On a returned runtime result (including a
ProgramError), append exactly one record. An outer abort has no returned state
in this emitted interface, so it cannot return a retained log. -/
def appendCall {R A : Type} (before : R) (log : List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) :
    Result (A × (R × List (CallRecord R))) := do
  let (answer, after) ← call
  Result.ok (answer, (after, log ++ [record before after answer]))

def logged {R : Type} (inst : processor.PoolCpiRuntimeV1 R) :
    processor.PoolCpiRuntimeV1 (R × List (CallRecord R)) where
  invoke := fun s instruction infos =>
    appendCall s.1 s.2 (inst.invoke s.1 instruction infos)
      (fun before after answer => .invoke before after instruction infos answer)
  invoke_signed := fun s instruction infos seeds =>
    appendCall s.1 s.2 (inst.invoke_signed s.1 instruction infos seeds)
      (fun before after answer => .invoke_signed before after instruction infos seeds answer)
  invoke_copy_v1 := fun s instruction infos index =>
    appendCall s.1 s.2 (inst.invoke_copy_v1 s.1 instruction infos index)
      (fun before after answer => .invoke_copy_v1 before after instruction infos index answer)
  invoke_copy_two_v1 := fun s instruction infos first second =>
    appendCall s.1 s.2 (inst.invoke_copy_two_v1 s.1 instruction infos first second)
      (fun before after answer => .invoke_copy_two_v1 before after instruction infos first second answer)
  invoke_signed_copy_v1 := fun s instruction infos seeds index =>
    appendCall s.1 s.2 (inst.invoke_signed_copy_v1 s.1 instruction infos seeds index)
      (fun before after answer => .invoke_signed_copy_v1 before after instruction infos seeds index answer)
  invoke_signed_copy_owner_and_account_v1 := fun s instruction infos seeds ownerIndex accountIndex =>
    appendCall s.1 s.2 (inst.invoke_signed_copy_owner_and_account_v1 s.1 instruction infos seeds ownerIndex accountIndex)
      (fun before after answer => .invoke_signed_copy_owner_and_account_v1 before after instruction infos seeds ownerIndex accountIndex answer)
  invoke_signed_copy_two_v1 := fun s instruction infos seeds first second =>
    appendCall s.1 s.2 (inst.invoke_signed_copy_two_v1 s.1 instruction infos seeds first second)
      (fun before after answer => .invoke_signed_copy_two_v1 before after instruction infos seeds first second answer)

def eraseState {R A : Type} (v : A × (R × List (CallRecord R))) : A × R :=
  (v.1, v.2.1)

/-- A monadic projection, retaining both Aeneas failure constructors exactly. -/
def Projects {A B : Type} (erase : A → B) (left : Result A) (right : Result B) : Prop :=
  (do let value ← left; Result.ok (erase value)) = right

theorem projects_refl {A : Type} (x : Result A) : Projects id x x := by
  simp only [Projects, id_eq, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_pure]

theorem projects_return {A B : Type} (erase : A → B) (a : A) :
    Projects erase (.ok a) (.ok (erase a)) := by
  simp only [Projects, bind_tc_eq, bind_ok]

/-- Composition for arbitrary monadic structure; no handler equations assumed. -/
theorem projects_bind {A B C D : Type} (erase : A → B) (out : C → D)
    (x : Result A) (y : Result B) (f : A → Result C) (g : B → Result D)
    (head : Projects erase x y)
    (tail : ∀ a, Projects out (f a) (g (erase a))) :
    Projects out (x >>= f) (y >>= g) := by
  unfold Projects at *
  rw [← head]
  simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
  apply congrArg (Aeneas.Std.bind x)
  funext a
  exact tail a

theorem appendCall_projects {R A : Type} (r : R) (log : List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) :
    Projects eraseState (appendCall r log call record) call := by
  simp only [Projects, appendCall, bind_tc_eq, Aeneas.Std.bind_assoc,
    Aeneas.Std.uncurry, bind_ok, eraseState, Prod.mk.eta, Aeneas.Std.bind_pure]

/-- Exact append equation, including failed Solana calls that return ProgramError. -/
theorem appendCall_returned {R A : Type} (r s : R) (log : List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (a : A)
    (h : call = .ok (a,s)) :
    appendCall r log call record = .ok (a,(s,log ++ [record r s a])) := by
  simp only [h, appendCall, bind_tc_eq, bind_ok, Aeneas.Std.uncurry]

#print axioms projects_bind
#print axioms appendCall_projects
#print axioms appendCall_returned
end AspisRefine.Pool.Logged28
