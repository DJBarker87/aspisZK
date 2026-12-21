import fgred.Chain

noncomputable section
namespace V2Model.FG
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Chain
open Capacity Stage

variable {n : ℕ}

def port : Index n → Slot n
  | (i,owner) | (i,mid) => .inl i
  | (i,serial) => .inr (i,mid)
  | (i,change) | (i,recipient) => .inr (i,serial)
  | (i,commit) => .inr (i,change)

def back : Stage → Bool
  | serial | change | recipient => true
  | _ => false

variable (s : Setup n) (v : View n) (p : Public n)
local notation "X" => request s v p

def select (b : Bool) (w : W) : Tail := if b then w.2.1 else w.1

def delta (p : Public n) (i : Index n) : Tail :=
  if i.2 = commit then (p.base i.1).1 else 0

theorem projection (h : Tape n) (i : Index n) :
    select (back i.2) (X h i) = delta p i + h (port i) := by
  rcases i with ⟨j,t⟩
  cases t <;> simp [select,back,request,delta,port,keys]

theorem capacity (a b : Tape n) (i : Index n) (f : back i.2 = false) :
    (X a i).2.1 = (X b i).2.1 := by
  rcases i with ⟨j,t⟩
  cases t <;> first | rfl | cases f

/-- Owner and first nullifier calls share the key. Both squeezes share
the final capacity. The domain words distinguish each pair. -/
theorem same (h : Tape n) (i j : Index n) (eq : port i = port j)
    (e : X h i = X h j) : i = j := by
  have a := congrFun (congrArg (fun w : W => w.2.1) e) 0
  have b := congrFun (congrArg (fun w : W => w.1) e) 0
  have nd : (0x41530001 : M) ≠ 0x41530002 := by decide
  have nd' : domain false ≠ domain true := tags.1
  rcases i with ⟨k,r⟩
  rcases j with ⟨l,t⟩
  cases r <;> cases t <;> simp only [port] at eq <;> cases eq <;> try rfl
  · exact (nd a).elim
  · exact (nd a.symm).elim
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
  apply singleRead (port i)
  intro a b rest ha hb
  have ne : port j ≠ port i := fun e => ha.1 (same s v p a i j e.symm ha.2)
  have keep : select (back i.2) (X a j) = select (back i.2) (X b j) := by
    by_cases eq : back i.2 = back j.2
    · rw [eq,projection,projection,rest _ ne]
    · have t : back i.2 = true := by cases hi : back i.2 <;> cases hj : back j.2 <;> simp_all
      have f : back j.2 = false := by cases hj : back j.2 <;> simp_all
      rw [t]
      exact capacity s v p a b j f
  rw [← ha.2,← hb.2,projection,projection] at keep
  exact add_left_cancel keep

theorem regular : Regular X (answer v) (win p) where
  input i w := by
    apply singleRead (port i)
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
    · exact horizontal s v p i j l
    · have r := horizontal s v p j i (fun hi => (l (fun _ => hi)).elim)
      simpa only [ne_comm,eq_comm] using r
  outputs i j := by
    apply singleRead (.inr i)
    intro a b rest ha hb
    have e : answer v a j = answer v b j := by
      have ne : (Sum.inr j : Slot n) ≠ .inr i := fun e => ha.1 (Sum.inr.inj e).symm
      simp only [answer,rest _ ne]
    have r := congrArg (recover i) (ha.2.trans (e.trans hb.2.symm))
    rw [read,read] at r
    exact (Prod.mk.inj r).1
  guess := singleRead (.inr (p.target,change)) (fun _ _ _ a b => a.trans b.symm)

theorem size : Fintype.card Stage = 6 := by decide

set_option synthInstance.maxSize 4096

private theorem count {A B J L : Type} [Fintype A] [Fintype B] [Fintype J] [Fintype L]
    [DecidableEq J] [DecidableEq L] :
    Fintype.card (J ⊕ L → A) * Fintype.card (L → B) =
    Fintype.card (J → A) * Fintype.card (L → A × B) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_sum, Fintype.card_prod, pow_add, mul_pow, mul_assoc]

theorem split :
    Fintype.card (Tape n) * Fintype.card (View n) =
      Fintype.card (Key n) * Fintype.card (Index n → W) := by
  exact count (J := Fin n) (L := Index n) (A := Tail) (B := Visible)

/-- The public log counts every forward or inverse call, including repeats.
The remaining receipt includes SHA blocks, setup, retries and extraction. -/
def metered {k : ℕ} (p : Public n) (extra : Work.Receipt k) :=
  Work.charge (p.calls.map fun _ => Work.Call.permute (k := k) .outside) +
    extra.total + 6*n

theorem meter {k : ℕ} (r : Work.Receipt k) :
    metered p r = p.calls.length + r.total + 6*n := by
  simp [metered,Work.charge,Work.price,List.map_const']

theorem limbs : Fintype.card Tail = V2.Sound.p ^ 6 := by
  have m (q : ℕ) [NeZero q] : Nat.card (ZMod q) = q :=
    Nat.card_eq_fintype_card.trans (ZMod.card q)
  rw [Fintype.card_fun,Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact congrArg (fun x : ℕ => x ^ 6) (m V2.Sound.p)

def losses {A I K D V B P : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype K] [Fintype D] [Fintype V]
    (G : Game A I K D V B P) := ((misses G)ᶜ).card

private theorem abstractBound {A I K D V B P : Type} [Fintype A] [Fintype I]
    [Fintype K] [Fintype D] [Fintype V] [Fintype B] [Nonempty A]
    (G : Game A I K D V B P) (R : ℕ)
    (sz : Nat.card (K → D) * Nat.card V = Nat.card B * Nat.card (I → A))
    (good : ∀ t ∈ transcripts G, Regular (G.x t.1 t.2) (G.y t.1) (G.win t.1 t.2))
    (cap : ∀ w π, exclusions (Fintype.card I) (G.log (G.play w π)).length ≤ R) :
    losses G * Fintype.card D ≤ R * Nat.card (Equiv.Perm A × B) := by
  rw [Nat.card_eq_fintype_card]
  refine probability G R ?_ good ?_
  · simpa only [Nat.card_eq_fintype_card] using sz
  · intro t ht
    obtain ⟨⟨w,π⟩,_,rfl⟩ := Finset.mem_image.mp ht
    exact cap w π

theorem scale :
    Nat.card (Tape n) * Nat.card (View n) = Nat.card (Key n) * Nat.card (Index n → W) := by
  simp only [Nat.card_eq_fintype_card]
  exact split

variable (c : Client s)

/-- Uniform shared permutation and fresh independent six-word key prefixes.
The other four words of every key may be fixed and known. -/
theorem d1Privacy {k Q u : ℕ} (r : View n → Oracle → Work.Receipt k)
    (paid : ∀ v π, metered (c.play v π) (r v π) ≤ Q + u) :
    losses (game s c) * V2.Sound.p ^ 6 ≤
      exclusions (6*n) (Q+u-6*n) * Nat.card (Oracle × Key n) := by
  rw [← limbs]
  refine abstractBound (game s c) (exclusions (6*n) (Q+u-6*n)) (scale (n := n)) ?_ ?_
  · exact fun t _ => regular s t.1 t.2
  · intro w π
    have h := paid w π
    rw [meter] at h
    change exclusions (Fintype.card (Fin n × Stage)) (c.play w π).calls.length ≤ _
    rw [Fintype.card_prod,Fintype.card_fin,size,Nat.mul_comm n 6]
    have l : (c.play w π).calls.length ≤ Q+u-6*n := by omega
    unfold exclusions
    exact Nat.add_le_add (Nat.mul_le_mul_left _ l)
      (Nat.add_le_add (Nat.mul_le_mul_left _ l) le_rfl)

#print axioms meter
#print axioms limbs
#print axioms d1Privacy
#print axioms same
#print axioms regular
#print axioms split
end Chain
end V2Model.FG
