import P5.Packing

noncomputable section
namespace V2.Sound.RO.Exchange.Partial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

variable {X Y : Type}
def outside (s : Finset Y) (f : X → Y) : (n : ℕ) → (Fin n → Option X) → Option (Outside s)
  | 0,_ => none
  | n+1,x => do
    let u ← x 0
    if h : f u ∈ s then outside s f n (Fin.tail x) else some ⟨f u,h⟩

theorem outside_ok (s : Finset Y) (f : X → Y) (n : ℕ)
    (x : Fin n → Option X) (y : Fin n → X)
    (same : ∀ i v, x i = some v → v = y i) (a : Outside s) (ok : outside s f n x = some a) :
    outsideDraw s f n y = some a := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [outside] at ok
    cases e : x 0 with
    | none => simp [e] at ok
    | some u =>
      obtain rfl := same 0 u e
      simp only [e,Option.bind_eq_bind,Option.bind_some] at ok
      rw [outsideDraw]
      split
      · rename_i h
        rw [dif_pos h] at ok
        exact ih _ _ (fun i => same i.succ) ok
      · rename_i h
        rwa [dif_neg h] at ok

def scan {J : Type} : (n : ℕ) → (Fin n → Option J) → Finset J → Option (Finset J)
  | 0,_,s => some s
  | n+1,x,s => if s.card = 21 then some s else do
    let u ← x 0
    scan n (Fin.tail x) (insert u s)

theorem scan_ok {J : Type} (n : ℕ) (x : Fin n → Option J) (y : Fin n → J)
    (same : ∀ i v, x i = some v → v = y i) (s a : Finset J) (ok : scan n x s = some a) :
    collect n y s = a := by
  induction n generalizing s with
  | zero => exact Option.some.inj ok
  | succ n ih =>
    rw [scan] at ok
    rw [collect]
    split
    · rename_i h
      rw [if_pos h] at ok
      exact Option.some.inj ok
    · rename_i h
      rw [if_neg h] at ok
      cases e : x 0 with
      | none => simp [e] at ok
      | some u =>
        obtain rfl := same 0 u e
        simp only [e,Option.bind_eq_bind,Option.bind_some] at ok
        exact ih _ _ (fun i => same i.succ) _ ok

def unpack (x : Fin 8 → Option Digest) (i : Fin 64) : Option Line₁ :=
  let j := (finProdFinEquiv (m := 8) (n := 8)).symm i
  (x j.1).map fun u => (word.symm ((finFunctionFinEquiv (m := 2^32) (n := 8)).symm u j.2)).1

theorem unpack_ok (x : Fin 8 → Option Digest) (y : Fin 64 → Line₁) (d : Fin 64 → Fin 2048)
    (same : ∀ i v, x i = some v → v = scanWords (y,d) i) :
    ∀ i v, unpack x i = some v → v = y i := by
  intro i v
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv (m := 8) (n := 8)).surjective i
  unfold unpack
  simp only [Equiv.symm_apply_apply]
  cases hu : x j with
  | none =>
    intro h
    change none = some v at h
    cases h
  | some u =>
    intro h
    have hv : (word.symm ((finFunctionFinEquiv (m := 2^32) (n := 8)).symm u k)).1 = v :=
      Option.some.inj h
    subst hv
    rw [same j u hu]
    change (word.symm ((finFunctionFinEquiv (m := 2^32) (n := 8)).symm
      (finFunctionFinEquiv (fun r : Fin 8 => word (y (finProdFinEquiv (j,r)),
        d (finProdFinEquiv (j,r))))) k)).1 = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

#print axioms outside_ok
#print axioms scan_ok
#print axioms unpack_ok
end V2.Sound.RO.Exchange.Partial
