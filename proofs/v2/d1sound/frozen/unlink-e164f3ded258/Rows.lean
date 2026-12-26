import unlink.Campaign

noncomputable section
namespace V2Model.FG.Unlink
open V2.Sound Chain Chain.Stage Capacity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {n : ℕ} {O : Type} {c : Reader n O} (a : Plan c) (v : View n) (o : O)

def coordinate : Index n → Slot n
  | (i,owner) => .inl i
  | (i,mid) => .inl ((a.route v o).ownerAt i)
  | (i,serial) => .inr (i,mid)
  | (i,change) | (i,recipient) => .inr (i,serial)
  | (i,commit) => .inr (i,change)

local notation "X" => call a v o
local notation "C" => coordinate a v o

def shift (i : Index n) : Tail :=
  if i.2 = commit then (a.base v o i.1).1 else 0

theorem projection (h : Tape n) (i : Index n) :
    select (back i.2) (X h i) = shift a v o i + h (C i) := by
  rcases i with ⟨j,t⟩
  cases t <;> simp [select,back,call,shift,coordinate,keys]

theorem capacity (x y : Tape n) (i : Index n) (f : back i.2 = false) :
    (X x i).2.1 = (X y i).2.1 := by
  rcases i with ⟨j,t⟩
  cases t <;> first | rfl | cases f

/-- Owner and first nullifier calls share the key. Both squeezes share
the final capacity. The domain words distinguish each pair. -/
theorem same (h : Tape n) (i j : Index n) (eq : C i = C j)
    (e : X h i = X h j) : i = j := by
  have d := congrFun (congrArg (fun w : W => w.2.1) e) 0
  have b := congrFun (congrArg (fun w : W => w.1) e) 0
  have nd : (0x41530001 : M) ≠ 0x41530002 := by decide
  have nd' : domain false ≠ domain true := tags.1
  rcases i with ⟨k,r⟩
  rcases j with ⟨l,t⟩
  have inj : ∀ x y, (a.route v o).ownerAt x = (a.route v o).ownerAt y ↔ x = y :=
    fun _ _ => (a.route v o).ownerAt.injective.eq_iff
  cases r <;> cases t <;> simp only [coordinate,Sum.inl.injEq,Sum.inr.injEq,inj] at eq
  all_goals cases eq; try rfl
  · exact (nd d).elim
  · exact (nd d.symm).elim
  · exact (nd' (add_left_cancel (a := (v (k,serial)).1 0) b)).elim
  · exact (nd' (add_left_cancel (a := (v (k,serial)).1 0) b.symm)).elim

private theorem singleRead {q : Tape n → Prop} (u : Slot n)
    (test : ∀ a b, (∀ j, j ≠ u → a j = b j) → q a → q b → a u = b u) : Single q := by
  refine ⟨u,fun a b e ha hb => funext fun i => ?_⟩
  by_cases hi : i = u
  · subst i
    exact test a b e ha hb
  · exact e _ hi

theorem horizontal (i j : Index n) (le : back j.2 = true → back i.2 = true) :
    Single fun h => i ≠ j ∧ X h i = X h j := by
  apply singleRead (C i)
  intro x y rest ha hb
  have ne : C j ≠ C i := fun e => ha.1 (same a v o x i j e.symm ha.2)
  have keep : select (back i.2) (X x j) = select (back i.2) (X y j) := by
    by_cases eq : back i.2 = back j.2
    · rw [eq,projection,projection,rest _ ne]
    · have t : back i.2 = true := by cases hi : back i.2 <;> cases hj : back j.2 <;> simp_all
      have f : back j.2 = false := by cases hj : back j.2 <;> simp_all
      rw [t]
      exact capacity a v o x y j f
  rw [← ha.2,← hb.2,projection,projection] at keep
  exact add_left_cancel keep

theorem sparse [NeZero n] : Regular X (answer v) (fun _ => False) where
  input i w := by
    apply singleRead (C i)
    intro a b _ ha hb
    have r := congrArg (select (back i.2)) (ha.trans hb.symm)
    rw [projection,projection] at r
    exact add_left_cancel r
  output i w := by
    apply singleRead (.inr i)
    intro a b _ ha hb
    have r := congrArg (recover i) (ha.trans hb.symm)
    rw [read,read] at r
    exact (Prod.mk.inj r).1
  inputs i j := by
    by_cases l : back j.2 = true → back i.2 = true
    · exact horizontal a v o i j l
    · have r := horizontal a v o j i (fun hi => (l (fun _ => hi)).elim)
      simpa only [ne_comm,eq_comm] using r
  outputs i j := by
    apply singleRead (.inr i)
    intro x y rest ha hb
    have e : answer v x j = answer v y j := by
      have ne : (Sum.inr j : Slot n) ≠ .inr i := fun e => ha.1 (Sum.inr.inj e).symm
      simp only [answer,rest _ ne]
    have r := congrArg (recover i) (ha.2.trans (e.trans hb.2.symm))
    rw [read,read] at r
    exact (Prod.mk.inj r).1
  guess := singleRead (.inl 0) (fun _ _ _ a => a.elim)

#print axioms same
#print axioms sparse
end V2Model.FG.Unlink
