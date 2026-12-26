import Shared13

noncomputable section
namespace V2.KeysProof.R13.Identity
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical

variable {p n q : ℕ} {V : Type}

def privateTable (base : Oracle p) (s : Seeds n) : Flags p n := fun z => base (s z.1) z.2

/-- Exchange the private rows with their positions in a single public table.
On duplicate seeds leave the entire sample unchanged. -/
def swapRows (z : Oracle p × Tape p n) : Oracle p × Tape p n :=
  if Function.Injective z.2.1 then
    (table z.1 z.2, z.2.1, privateTable z.1 z.2.1)
  else z

theorem swapRowsTwice : Function.Involutive (swapRows (p:=p) (n:=n)) := by
  rintro ⟨base,s,rows⟩
  by_cases hs : Function.Injective s
  · simp only [swapRows, ite_eq_left hs]
    refine Prod.ext ?_ (Prod.ext rfl (privateRows base (s,rows) hs))
    funext x j
    change table _ (s, privateTable base s) x j = base x j
    by_cases h : ∃ i, s i = x
    · simp only [table,dite_eq_left h,privateTable,Classical.choose_spec h]
    · simp only [table,dite_eq_right h]
  · simp only [swapRows, ite_eq_right hs]

def realRead (r : Vector p n → Reader p V q) (short : PMF V)
    (base : Oracle p) (s : Seeds n) : PMF V :=
  let u : Tape p n := (s,privateTable base s)
  if h : Sufficient u then Reader.eval base (r (material u h)) else short

theorem oracleLaw [NeZero p] (r : Vector p n → Reader p V q) (short : PMF V) :
    Close ((uniformOfFintype (Oracle p)).bind fun base =>
      (uniformOfFintype (Seeds n)).bind (realRead r short base))
      ((uniformOfFintype (Oracle p)).bind fun base =>
        (uniformOfFintype (Vector p n)).bind fun x => Reader.eval base (r x)) (loss p n q) := by
  let f := fun z : Oracle p × Tape p n => realRead r short z.1 z.2.1
  have orig : (uniformOfFintype (Oracle p × Tape p n)).bind f =
      (uniformOfFintype (Oracle p)).bind fun base =>
        (uniformOfFintype (Seeds n)).bind (realRead r short base) := by
    rw [← V2.SimSound3.uniform_prod_bind]
    apply congrArg (PMF.bind _)
    funext base
    rw [← V2.SimSound3.uniform_prod_bind]
    simp only [f,PMF.bind_const]
  rw [← orig, ← V2.SimSound3.bind_uniform_equiv swapRowsTwice.toPerm f,
    ← V2.SimSound3.uniform_prod_bind]
  apply V2.SimSound3.Close.bind_right _ _ _ _ (by unfold loss; positivity)
  intro base _
  apply generator (fun x => Reader.path base (r x))
  intro t h avoid inj
  change realRead r short (swapRows (base,t)).1 (swapRows (base,t)).2.1 = _
  have eq : privateTable (table base t) t.1 = t.2 := privateRows base t inj
  simp only [swapRows,ite_eq_left inj]
  unfold realRead
  rw [eq,Prod.mk.eta]
  exact (dite_eq_left h).trans (publicRows base t _ avoid)

#print axioms swapRowsTwice
#print axioms oracleLaw
end V2.KeysProof.R13.Identity
