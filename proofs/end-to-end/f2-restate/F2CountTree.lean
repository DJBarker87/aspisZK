import F2Reduction
import F2HOne

/-! Interpret a two-oracle tree as a public query program, retaining the exact list
of explicit key derivation queries. The erased program alone cannot bound this list. -/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Count

open HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame
open AspisE2E.WitnessHardnessN1 AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal AspisE2E.F2Reduction

abbrev Point := Key × Option Key

variable {Ctx Req Pub R S : Type}

abbrev Tree (Ctx Req Pub R : Type) := Inter (Ctx × Req) Pub R

def push (p : Tree Ctx Req Pub R) (f : R → S) : Tree Ctx Req Pub S :=
  match p with
  | .done r => .done (f r)
  | .pub q k => .pub q (fun x => push (k x) f)
  | .kdf q k => .kdf q (fun x => push (k x) f)

def erase (F : Point → Key) : Tree Ctx Req Pub R → Program (Ctx × Req) (Option Pub) R
  | .done r => .done r
  | .pub q k => .ask q (fun x => erase F (k x))
  | .kdf q k => erase F (k (F q))

theorem erase_push (F : Point → Key) (p : Tree Ctx Req Pub R) (f : R → S) :
    erase F (push p f) = (erase F p).bind (fun z => .done (f z)) := by
  induction p with
  | done => rfl
  | pub q k ih => simp only [push, erase, Program.bind, ih]
  | kdf q k ih => exact ih (F q)

theorem push_queries (O : Ctx × Req → Option Pub) (F : Point → Key)
    (p : Tree Ctx Req Pub R) (f : R → S) :
    (push p f).kdfQs O F = p.kdfQs O F := by
  induction p with
  | done => rfl
  | pub q k ih => exact ih (O q)
  | kdf q k ih => simp only [push, Inter.kdfQs, ih]

/-- Erasure retains the whole public tree, including branches on none. -/
theorem qeval_erase (O : Ctx → Req → Option Pub) (F : Point → Key) (p : Tree Ctx Req Pub R) :
    qeval O (erase F p) = p.eval (Function.uncurry O) F := by
  induction p with
  | done => rfl
  | pub q k ih => simp only [erase, qeval, Inter.eval, Function.uncurry, ih]
  | kdf q k ih => exact ih (F q)

/-- A separate evaluator returning the explicit query trace in the public program's leaf. -/
def record (F : Point → Key) : Tree Ctx Req Pub R → Program (Ctx × Req) (Option Pub) (R × List Point)
  | .done r => .done (r, [])
  | .pub q k => .ask q (fun x => record F (k x))
  | .kdf q k => (record F (k (F q))).bind fun z => .done (z.1, q :: z.2)

theorem qeval_record (O : Ctx → Req → Option Pub) (F : Point → Key) (p : Tree Ctx Req Pub R) :
    qeval O (record F p) =
      (((qeval O (erase F p)).1, qs F (p.toKQ (Function.uncurry O))), (qeval O (erase F p)).2) := by
  simp only [Inter.qs_toKQ]
  induction p with
  | done => rfl
  | pub q k ih => simp only [record, erase, qeval, Inter.kdfQs, Function.uncurry, ih]
  | kdf q k ih => simp only [record, erase, qeval_bind_done, ih, Inter.kdfQs]

/-- The test tree performs n explicit queries before returning its original program. -/
def prepend (x : Point) (p : Tree Ctx Req Pub R) : Nat → Tree Ctx Req Pub R
  | 0 => p
  | n+1 => .kdf x (fun _ => prepend x p n)

theorem prepend_spec (x : Point) (p : Tree Ctx Req Pub R) (n : Nat)
    (O : Ctx × Req → Option Pub) (F : Point → Key) :
    erase F (prepend x p n) = erase F p ∧
    (prepend x p n).kdfQs O F = List.replicate n x ++ p.kdfQs O F := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    exact ⟨ih.1, by rw [prepend, Inter.kdfQs, ih.2, List.replicate_succ, List.cons_append]⟩

/-- No budget read from an erased public tree bounds all of its counted refinements,
even with a fixed answering function for each oracle. -/
theorem no_erased_bound (x : Point) (p : Tree Ctx Req Pub R)
    (O : Ctx × Req → Option Pub) (F : Point → Key)
    (budget : Program (Ctx × Req) (Option Pub) R → Nat) :
    ∃ p' : Tree Ctx Req Pub R, erase F p' = erase F p ∧
      budget (erase F p') < (p'.kdfQs O F).length := by
  let n := budget (erase F p) + 1
  obtain ⟨he, hq⟩ := prepend_spec x p n O F
  refine ⟨prepend x p n, he, ?_⟩
  rw [he, hq, List.length_append, List.length_replicate]
  unfold n
  omega

#print axioms erase_push
#print axioms push_queries
#print axioms qeval_erase
#print axioms qeval_record
#print axioms prepend_spec
#print axioms no_erased_bound
end AspisE2E.F2Count
