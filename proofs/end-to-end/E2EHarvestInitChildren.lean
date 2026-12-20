import E2EPortHL5NightRoot
import E2EHarvestProducerReadback
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisRefine.BorrowFix6Corrected AspisRefine.State.Fold8
open AspisE2E.ForestBase AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.Assembly.DS.PortS AspisE2E.PortH


open AspisRefine.Pool.VaultConfig



open AspisRefine.BorrowFix1

/-- Each occurrence can have its own frame even if two records are identical. -/
def initChild (u : InvocationPostState) (s : SignedInvocationPostState)
    (event : InvokeRecord RS) (child : Execution21) : Prop :=
  match event with
  | .inr _ => False
  | .inl c =>
    (∃ signers body, child = .call c.instruction c.infos signers child.pre child.post c.succeeded body) ∧
    child.post = poolEffect u s child.pre c

theorem reached_init_copy {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {st finish : PhysicalAccountState} {children : List Execution21}
    (earlier : List (CallRecord RS)) (record : CallRecord RS) (later : List (Entry RS))
    (thread : Thread21 children st finish)
    (matched : List.Forall₂ (initChild u s)
      (invokes (earlier.map Entry.pool ++ Entry.pool record :: later)) children)
    (success : record.succeeded = true) :
    ∃ child, ReachedCall children earlier.length record.instruction record.infos child ∧
      child.post = poolEffect u s (fold u s v w st (earlier.map Entry.pool)) record := by
  induction earlier generalizing children st with
  | nil =>
    change List.Forall₂ _ (.inl record :: invokes later) children at matched
    cases matched with
    | @cons _ child _ _ head _ =>
      cases thread with
      | cons _ _ _ _ first _ =>
        obtain ⟨⟨signers, body, eq⟩, effectEq⟩ := head
        rw [success] at eq
        exact ⟨child, ⟨rfl, signers, _, _, body, eq⟩, by rw [← first]; exact effectEq⟩
  | cons c rest ih =>
    change List.Forall₂ _ (.inl c :: invokes (rest.map Entry.pool ++ Entry.pool record :: later)) children at matched
    cases matched with
    | @cons _ child _ _ head tail =>
      cases thread with
      | cons _ _ _ _ first next =>
        obtain ⟨found, ⟨atIndex, call⟩, post⟩ := ih next tail
        refine ⟨found, ⟨by simpa using atIndex, call⟩, ?_⟩
        have eq : child.post = poolEffect u s st c := by rw [← first]; exact head.2
        rw [eq] at post
        exact post

#print axioms reached_init_copy
end AspisE2E.PortH.L5
