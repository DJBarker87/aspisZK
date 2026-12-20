import P4.Erasure

open scoped Classical
noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF

variable {U n m a q : ℕ} {K S V : Type}

/-- Ordinary external reads use the background function. Only the keys
already asked are in the initial cache. -/
structure History (K : Type) (U a : ℕ) where
  base : K → Fin U
  prior : Fin a → K

/-- A slot either draws a private coin or reads a key determined by
earlier answers. A repeat consumes a slot and discards the spare coin. -/
structure Program (K : Type) (U m : ℕ) where
  input : Fin m → Labels m U → Option K
  causal : ∀ i x y, (∀ j, j < i → x j = y j) → input i x = input i y

abbrev Cache (K : Type) (U : ℕ) := K → Option (Fin U)

variable (h : History K U a) (g : Program K U m)

def initial : Cache K U :=
  fun k => if ∃ j, h.prior j = k then some (h.base k) else none

def step (i : Fin m) (w y : Labels m U) (c : Cache K U) :=
  match g.input i y with
  | none => (Function.update y i (w i), c)
  | some k =>
    let r := (c k).getD (w i)
    (Function.update y i r, Function.update c k (some r))

def run [NeZero U] (w : Labels m U) : ℕ → Labels m U × Cache K U
  | 0 => (fun _ => 0, initial h)
  | t+1 =>
    let z := run w t
    if ht : t < m then step g ⟨t,ht⟩ w z.1 z.2 else z

def Fresh (w : Labels m U) :=
  (∀ i j k, g.input i w = some k → g.input j w = some k → i = j) ∧
  ∀ i j, g.input i w ≠ some (h.prior j)

def lookup (w : Labels m U) (k : K) :=
  if hi : ∃ i, g.input i w = some k then w hi.choose else h.base k

theorem replay [NeZero U] (w : Labels m U) (ok : Fresh h g w) :
    (run h g w m).1 = w ∧
    (fun k => ((run h g w m).2 k).getD (h.base k)) = lookup h g w := by
  have inv (t : ℕ) (ht : t ≤ m) :
      (∀ i : Fin m, i.val < t → (run h g w t).1 i = w i) ∧
      (∀ i : Fin m, ∀ k, i.val < t → g.input i w = some k →
        (run h g w t).2 k = some (w i)) ∧
      (∀ k, (∀ i : Fin m, i.val < t → g.input i w ≠ some k) →
        (run h g w t).2 k = initial h k) := by
    induction t with
    | zero => exact ⟨fun i hi => by omega, fun i k hi => by omega, fun _ _ => rfl⟩
    | succ t ih =>
      obtain ⟨ans,stored,other⟩ := ih (by omega)
      let j : Fin m := ⟨t,ht⟩
      have same := g.causal j (run h g w t).1 w (fun i hi => ans i hi)
      have clear (k) (hk : g.input j w = some k) : (run h g w t).2 k = none := by
        rw [other k, initial, if_neg]
        · rintro ⟨l,rfl⟩
          exact ok.2 j l hk
        · intro i hi he
          exact (ne_of_lt (show i < j from hi)) (ok.1 i j _ he hk)
      have update (i : Fin m) (hi : i.val < t+1) :
          Function.update (run h g w t).1 j (w j) i = w i := by
        by_cases e : i = j
        · subst i; exact Function.update_self ..
        · rw [Function.update_of_ne e]
          exact ans i (by have : j.val = t := rfl; omega)
      rw [run, dif_pos (show t < m from ht), step, same]
      cases hk : g.input j w with
      | none =>
        refine ⟨update, ?_, fun k hk' => other k (fun i hi => hk' i (by omega))⟩
        intro i k hi he
        have ne : i ≠ j := by rintro rfl; rw [hk] at he; contradiction
        exact stored i k (by have : j.val = t := rfl; omega) he
      | some k =>
        simp only [clear k hk, Option.getD_none]
        refine ⟨update, ?_, ?_⟩
        · intro i l hi he
          by_cases e : l = k
          · subst l
            rw [ok.1 i j _ he hk, Function.update_self]
          · rw [Function.update_of_ne e]
            have ne : i ≠ j := by
              rintro rfl
              exact e (Option.some.inj (he.symm.trans hk))
            exact stored i l (by have : j.val = t := rfl; omega) he
        · intro l hl
          have ne : l ≠ k := by rintro rfl; exact hl j (Nat.lt_succ_self t) hk
          rw [Function.update_of_ne ne]
          exact other l fun i hi => hl i (by omega)
  obtain ⟨ans,stored,other⟩ := inv m le_rfl
  refine ⟨funext fun i => ans i i.isLt, ?_⟩
  funext k
  unfold lookup
  split
  · rename_i e
    rw [stored e.choose k e.choose.isLt e.choose_spec]; rfl
  · rename_i e
    rw [other k (fun i _ hi => e ⟨i,hi⟩),initial]
    split <;> rfl

#print axioms replay
end V2.ZK.Hybrid.Lazy
