import P9.Retain

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false

structure Continuation (S V : Type) where
  start : Visible internal radix → S
  ask : S → Bytes
  update : S → Digest → S
  finish : S → PMF V
  abort : PMF V

variable {S V : Type} (p : Public) (d : Digest) (b : Payload) (f : Fin 8 → Frames)
  (r : Continuation S V) (q : ℕ)

def session : Session Bytes S V radix internal q where
  hide := hide
  saved := saved p d b f
  start := r.start
  ask := r.ask
  update := r.update
  finish := r.finish
  abort := r.abort

/-- This split is for the cache comparison alone. It keeps the whole
table on the label side, including every field used as a key. -/
def full : Circuit Bytes S V Unit Unit radix internal internal q where
  toProgram := program p d b f
  split := (Equiv.punitProd AllWords).symm
  observe _ := ()
  publicView _ := session p d b f r q
  start x := r.start (projectVisible x)


def wiring (z : Unit) : Wiring (full p d b f r q) z where
  pin i := sourceAt f (address.symm i)
  field i k := fieldAt f k (address.symm i)
  separate x inj i j k hi hj := address.symm.injective (distinctKeys p d b f x inj _ _ k hi hj)
  protects x i k h := pinAt p d b f x i k h
  start x := rfl
  publicEntry x k y h := by
    simp only [full,session] at h
    exact publicEntry p d b f x k y h
  hidden x i k h g := by
    simp only [full,session] at g
    exact hidden p d b f x i k h g

variable {a : ℕ} (h : History Bytes radix a)

theorem afterQueries :
    Close (experiment (execute h (full p d b f r q)))
      (experiment (programmed h (session p d b f r q)))
      (Lazy.cost internal internal a q / (radix : ℝ)) := by
  have hc := coupled h (full p d b f r q) (wiring p d b f r q)
  rw [PMF.bind_map,Function.comp_def] at hc
  have e : (fun z => applyPublic h (full p d b f r q).publicView ((full p d b f r q).observe z)) =
      fun _ : Unit => experiment (programmed h (session p d b f r q)) := rfl
  rw [e,PMF.bind_const] at hc
  exact hc

#print axioms wiring
#print axioms afterQueries
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
