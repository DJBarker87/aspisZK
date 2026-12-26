import Operational
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
noncomputable section

abbrev Handler := Parts → Result Block

/-- Keep the effect arbitrary, including failure and divergence, until after
the comparison with the emitted functions. -/
def dispatch (d : Handler) : aspis_core.digest.Digest32 SolanaDigest :=
  { sha with digest := fun _ p => d p, digest_into := fun _ p _ => d p }

def syscall : Handler := fun p =>
  Aeneas.Std.bind (solana_sha256_hasher.hashv p) solana_hash.Hash.to_bytes

theorem dispatch_syscall : dispatch syscall = sha := rfl

def Program.run (d : Handler) : {α : Type} → Program α → Result α
  | _, .silent r => r
  | _, .digest p => d p
  | _, .seq x f => Aeneas.Std.bind (x.run d) fun a => (f a).run d
  | _, .iter f a => loop (fun x => (f x).run d) a

variable {α β γ : Type} (d : Handler)

theorem run_if (p : Prop) [Decidable p] (x y : Program α) :
    (if p then x else y).run d = if p then x.run d else y.run d := by split <;> rfl

theorem run_dite (p : Prop) [Decidable p] (x : p → Program α) (y : ¬p → Program α) :
    (dite p x y).run d = dite p (fun h => (x h).run d) (fun h => (y h).run d) := by
  split <;> rfl

theorem run_option (o : Option α) (a : Program β) (b : α → Program β) :
    (Option.casesOn (motive := fun _ => Program β) o a b).run d =
    Option.casesOn (motive := fun _ => Result β) o (a.run d) (fun x => (b x).run d) := by
  cases o <;> rfl

theorem run_result (o : core.result.Result α β) (a : α → Program γ) (b : β → Program γ) :
    (core.result.Result.casesOn (motive := fun _ => Program γ) o a b).run d =
    core.result.Result.casesOn (motive := fun _ => Result γ) o
      (fun x => (a x).run d) (fun x => (b x).run d) := by cases o <;> rfl

theorem run_branch (o : core.ops.control_flow.ControlFlow α β)
    (a : β → Program γ) (b : α → Program γ) :
    (core.ops.control_flow.ControlFlow.casesOn (motive := fun _ => Program γ) o a b).run d =
    core.ops.control_flow.ControlFlow.casesOn (motive := fun _ => Result γ) o
      (fun x => (a x).run d) (fun x => (b x).run d) := by cases o <;> rfl

#print axioms dispatch_syscall
#print axioms run_if
#print axioms run_dite
#print axioms run_option
#print axioms run_result
#print axioms run_branch
end
end V2.Refine
