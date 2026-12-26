import P9.Session

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange Observer
open scoped Classical
set_option autoImplicit false

variable (p : Public) (d : Digest) (b : Payload) (f : Fin 8 → Frames)

def retrySlot := prior (old (order (1,0)))

theorem retryInput (x : AllWords) :
    (program p d b f).input retrySlot x = some (retry ++ octets (x (prior (old 0))) ++ [1]) := by
  have a : old (order (1,0)) = clock (.inl (order (1,0))) := rfl
  unfold retrySlot
  rw [a]
  simp only [program,prior,Equiv.symm_apply_apply,input,circuit,Extended.read]
  rfl

/-- The row side fixes the master word. The retry key consequently
cannot contain a uniformly varying field from the other side. -/
theorem fixedRetry (z : Draw) (x : Labels remainingSlots radix) :
    (program p d b f).input retrySlot (alloc.symm (z,x)) =
      some (retry ++ octets ((z.1 0).1 0) ++ [1]) := by
  rw [retryInput]
  have e := rows (alloc.symm (z,x)) 0 0
  rw [Equiv.apply_symm_apply] at e
  change (z.1 0).1 0 = alloc.symm (z,x) (prior (old 0)) at e
  rw [← e]

theorem incompatible {S V Z : Type} {q : ℕ}
    (c : Circuit Bytes S V Draw Z radix remainingSlots internal q)
    (prog : c.toProgram = program p d b f) (split : c.split = alloc)
    (z : Draw) : IsEmpty (Wiring c z) := by
  constructor
  intro w
  let k := retry ++ octets ((z.1 0).1 0) ++ [1]
  have e (i : Digest) : w.field retrySlot k = i := by
    apply w.protects (fun _ => i) retrySlot k
    rw [prog,split]
    exact fixedRetry p d b f z _
  have h := (e 0).symm.trans (e 1)
  exact (show (0 : Digest) ≠ 1 by decide) h

#print axioms retryInput
#print axioms fixedRetry
#print axioms incompatible
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
