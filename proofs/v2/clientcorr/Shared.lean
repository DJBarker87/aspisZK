import Identity13

noncomputable section
namespace V2.KeysProof.R13.Identity
open V2.ZK3
open scoped Classical
set_option maxHeartbeats 650000

abbrev Oracle (p : ℕ) := B32 → Stream p
variable {p n q : ℕ} {V : Type}

/-- The continuation sees a whole block per read. Public side information
independent of the private seeds and rows can be fixed before running it. -/
inductive Observer (p : ℕ) (V : Type) : ℕ → Type
  | stop {k} (out : PMF V) : Observer p V k
  | ask {k} (key : B32) (ctr : Fin 10) (more : Row p → Observer p V k) :
      Observer p V (k+1)

def eval (o : Oracle p) : ∀ {k}, Observer p V k → PMF V
  | _, .stop v => v
  | _, .ask s c more => eval o (more (o s c))

def queries (o : Oracle p) : ∀ {k}, Observer p V k → Fin k → B32
  | _, .stop _ => fun _ _ => 0
  | _, .ask s c more => Fin.cons s (queries o (more (o s c)))

theorem replay (o a : Oracle p) (u : Observer p V q)
    (same : ∀ j, a (queries o u j) = o (queries o u j)) : eval a u = eval o u := by
  induction u with
  | stop => rfl
  | ask s c more ih =>
    have first : a s = o s := by simpa [queries] using same 0
    rw [eval,eval,first]
    apply ih
    intro j
    simpa [queries] using same j.succ

def patch (o : Oracle p) (t : Tape p n) : Oracle p := fun s =>
  if h : ∃ i, t.1 i = s then fun j => t.2 (h.choose,j) else o s

def privateRows (o : Oracle p) (s : Seeds n) : Flags p n := fun ij => o (s ij.1) ij.2

theorem atSeed (o : Oracle p) (t : Tape p n) (inj : Function.Injective t.1) :
    privateRows (patch o t) t.1 = t.2 := by
  funext ⟨i,j⟩
  have e : ∃ k, t.1 k = t.1 i := ⟨i,rfl⟩
  simp only [privateRows, patch, dite_eq_left e, inj e.choose_spec]

def switch (z : Oracle p × Tape p n) : Oracle p × Tape p n :=
  if Function.Injective z.2.1 then
    (patch z.1 z.2, z.2.1, privateRows z.1 z.2.1)
  else z

theorem switchTwice : Function.Involutive (switch (p := p) (n := n)) := by
  rintro ⟨o,t⟩
  by_cases inj : Function.Injective t.1
  · simp only [switch,ite_eq_left inj,atSeed o t inj]
    congr 1
    funext s
    by_cases h : ∃ i, t.1 i = s
    · simp only [patch,dite_eq_left h, privateRows,h.choose_spec]
    · simp only [patch,dite_eq_right h]
  · simp only [switch,ite_eq_right inj]

/-- If ten blocks run short, the continuation may inspect all the
remaining randomness, including the shared oracle. -/
def real (u : Vector p n → Observer p V q) (fallback : Oracle p → Seeds n → PMF V)
    (o : Oracle p) (s : Seeds n) : PMF V :=
  let t : Tape p n := (s,privateRows o s)
  if h : Sufficient t then eval o (u (material t h)) else fallback o s

variable [NeZero p]
theorem sharedIdentity (u : Vector p n → Observer p V q)
    (fallback : Oracle p → Seeds n → PMF V) :
    Close ((uniformOfFintype (Oracle p)).bind fun o =>
      (uniformOfFintype (Seeds n)).bind (real u fallback o))
      ((uniformOfFintype (Oracle p)).bind fun o =>
        (uniformOfFintype (Vector p n)).bind fun x => eval o (u x)) (loss p n q) := by
  let F := fun z : Oracle p × Tape p n => real u fallback z.1 z.2.1
  have law : ((uniformOfFintype (Oracle p)).bind fun o =>
        (uniformOfFintype (Seeds n)).bind (real u fallback o)) =
      ((uniformOfFintype (Oracle p)).bind fun o =>
        (uniformOfFintype (Tape p n)).bind fun t => F (switch (o,t))) := by
    have perm : ((uniformOfFintype (Oracle p × Tape p n)).bind fun z => F (switch z)) =
        (uniformOfFintype (Oracle p × Tape p n)).bind F :=
      V2.SimSound3.bind_uniform_equiv switchTwice.toPerm F
    rw [V2.SimSound3.uniform_prod_bind (fun z => F (switch z)), perm,
        ← V2.SimSound3.uniform_prod_bind F]
    congr 1
    funext o
    rw [← V2.SimSound3.uniform_prod_bind (fun t : Tape p n => F (o,t))]
    simp only [F, PMF.bind_const]
  rw [law]
  apply V2.SimSound3.Close.bind_right _ _ _ _ (by unfold loss; positivity)
  intro o _
  apply generator (fun x => queries o (u x))
  intro t ready avoid inj
  have same : ∀ j, patch o t (queries o (u (material t ready)) j) =
      o (queries o (u (material t ready)) j) := by
    intro j
    exact dite_eq_right (fun e => avoid e.choose j e.choose_spec)
  have value : ∀ a : Tape p n, a = t →
      (if h : Sufficient a then eval (patch o t) (u (material a h))
       else fallback (patch o t) t.1) = eval (patch o t) (u (material t ready)) := by
    rintro _ rfl
    exact dite_eq_left ready
  simp only [F,switch,ite_eq_left inj,real]
  refine (value (t.1,privateRows (patch o t) t.1) (Prod.ext rfl (atSeed o t inj))).trans ?_
  exact replay o _ _ same

#print axioms sharedIdentity
#print axioms switchTwice
#print axioms replay
end V2.KeysProof.R13.Identity
