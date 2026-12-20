import Priv.P10.Secret
import P5.Rows

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Secret
open PMF
open scoped Classical
set_option autoImplicit false

/-- The player can select the next payment and its entire continuation
after observing any response, including a sampler error. -/
inductive Play (K Z V I : Type) (U m : ℕ) [NeZero U] (ε : ℝ) : ℕ → ℕ → Type where
  | done (v : PMF V) : Play K Z V I U m ε 0 0
  | ask {n q} (k : K) (next : Fin U → Play K Z V I U m ε n q) :
      Play K Z V I U m ε n (q+1)
  | pay {n q} (b : Batch K Z U m I) (sim : PMF Z)
      (law : Close ((uniformOfFintype (Labels m U)).map b.emit) sim ε)
      (next : Z → Play K Z V I U m ε n q) : Play K Z V I U m ε (n+1) q

variable {K Z V I : Type} {U m a q n : ℕ} [NeZero U] {ε : ℝ}
local notation "Game" => Play K Z V I U m ε
local notation "H" => K → Fin U
local notation "W" => Labels m U

def dry : {n q : ℕ} → Game n q → (Fin n → W) → (H) → PMF V
  | _,_,.done v,_,_ => v
  | _,_,.ask k t,x,f => dry (t (f k)) x f
  | _,_,.pay b _ _ t,x,f => dry (t (b.emit (x 0))) (Fin.tail x) f

def keys : {n q : ℕ} → Game n q → (Fin n → W) → (H) → Fin q → K
  | _,_,.done _,_,_ => Fin.elim0
  | _,_,.ask k t,x,f => Fin.cons k (keys (t (f k)) x f)
  | _,_,.pay b _ _ t,x,f => keys (t (b.emit (x 0))) (Fin.tail x) f

theorem localised (t : Game n q) (x : Fin n → W) (f g : H)
    (h : ∀ j, g (keys t x f j) = f (keys t x f j)) : dry t x g = dry t x f := by
  induction t with
  | done => rfl
  | ask k t ih =>
    have first : g k = f k := h 0
    rw [dry,dry,first]
    exact ih _ x fun j => h j.succ
  | pay b _ _ t ih => exact ih _ (Fin.tail x) h

def suffix (t : Z → Game n q) (x : Fin n → W) : Tail K Z V U q where
  result z := dry (t z) x
  trace z := keys (t z) x
  localised z := localised (t z) x

def ideal (t : Game n q) (f : H) :=
  (uniformOfFintype (Fin n → W)).bind fun x => dry t x f

def simulation : {n q : ℕ} → Game n q → (H) → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask k t,f => simulation (t (f k)) f
  | _,_,.pay _ sim _ t,f => sim.bind fun z => simulation (t z) f

theorem payIdeal (b : Batch K Z U m I) (sim : PMF Z) (law)
    (t : Z → Game n q) (f : H) :
    ideal (.pay b sim law t) f = experiment fun w => ideal (t (b.emit w)) f := by
  rw [ideal,Lazy.split (Fin.consEquiv (fun _ : Fin (n+1) => W)).symm]
  simp only [Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,dry,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem mix {A : Type} [Fintype A] (p : PMF A) {f g : A → PMF V} {δ : ℝ}
    (ok : ∀ x, Close (f x) (g x) δ) : Close (p.bind f) (p.bind g) δ := by
  apply (mixture p f g (fun _ => δ) ok).mono
  rw [avg,← Finset.sum_mul,mass,one_mul]

theorem simulate (t : Game n q) (f : H) :
    Close (ideal t f) (simulation t f) (n * ε) := by
  induction t with
  | done v =>
    simp only [ideal,dry,bind_const,simulation,Nat.cast_zero,zero_mul]
    exact Close.same _
  | ask k t ih => exact ih _
  | @pay n q b sim law t ih =>
    rw [payIdeal,simulation,Nat.cast_succ,add_mul,one_mul]
    have later := mix (uniformOfFintype W) (f := fun w => ideal (t (b.emit w)) f)
      (g := fun w => simulation (t (b.emit w)) f) (fun _ => ih _)
    refine later.trans ?_
    intro test
    have r := law (fun z => (simulation (t z) f).bind test)
    rw [bind_map] at r
    rw [bind_bind,bind_bind]
    exact r

#print axioms localised
#print axioms payIdeal
#print axioms simulate
end V2.ZK.Hybrid.Lazy.Secret
