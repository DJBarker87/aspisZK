import Loops

namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096

theorem returned {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | div => simp at h
  | vis e k => simp at h
  | ret a => exact ⟨a,rfl,by simpa only [bind_ok] using h⟩

variable {S T : Type}
def Sim (R : S → S → Prop) (x y : Result S) :=
  ∀ a, x = .ok a → ∃ b, y = .ok b ∧ R a b

theorem same {R : S → S → Prop} {x : Result T} {f g : T → Result S}
    (h : ∀ a, Sim R (f a) (g a)) : Sim R (Std.bind x f) (Std.bind x g) := by
  intro a ha
  obtain ⟨b,hb,hf⟩ := returned ha
  rw [hb,bind_ok]
  exact h b _ hf

theorem thenSim {R : S → S → Prop} {Q : T → T → Prop} {x y : Result T} {f g : T → Result S}
    (h : Sim Q x y) (k : ∀ a b, Q a b → Sim R (f a) (g b)) :
    Sim R (Std.bind x f) (Std.bind y g) := by
  intro a ha
  obtain ⟨b,hb,hf⟩ := returned ha
  obtain ⟨c,hc,bc⟩ := h _ hb
  rw [hc,bind_ok]
  exact k _ _ bc _ hf

theorem pureSim {R : S → S → Prop} {x y : S} (h : R x y) : Sim R (.ok x) (.ok y) := by
  intro a ha
  exact ⟨y,rfl,Result.ok_injective ha ▸ h⟩

theorem simulation {run : Run S} {one} (it : Iterates run one) (R : S → S → Prop)
    (each : ∀ i x y, R x y → Sim R (one i x) (one i y))
    (a b : Usize) (le : a.val ≤ b.val) (x y : S) (rel : R x y) :
    Sim R (run a b x) (run a b y) := by
  suffices ∀ n : Nat, ∀ i : Usize, n+i.val = b.val → ∀ u v, R u v →
      Sim R (run i b u) (run i b v) from this (b.val-a.val) a (by omega) x y rel
  intro n
  induction n with
  | zero =>
    intro i h u v uv
    rw [UScalar.val_eq_imp i b (by omega),it.empty,it.empty]
    exact pureSim uv
  | succ n ih =>
    intro i h u v uv
    have lt : i.val < b.val := by omega
    rw [it.next i b lt,it.next i b lt]
    apply thenSim (each i u v uv)
    exact ih _ (by have := number i b lt; omega)

def pad (p : List U8) (u v : Output) := u.val = p ++ v.val
def paired (p : List U8) (u v : T × Output) := u.1 = v.1 ∧ pad p u.2 v.2

theorem extend (p : List U8) (u v : Output) (h : pad p u v) (s : Slice U8) :
    Sim (pad p) (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 u s)
      (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s) := by
  unfold alloc.vec.Vec.extend_from_slice
  split
  · rename_i fit
    have le : v.length ≤ u.length := by
      change v.val.length ≤ u.val.length
      rw [h,List.length_append]
      omega
    rw [dite_eq_left (show v.length + s.length ≤ Usize.max by omega)]
    apply same
    intro a
    apply pureSim
    simp [pad,alloc.vec.Vec.from_val,show u.val = _ from h,List.append_assoc]
  · intro a ha
    simp at ha

theorem innerPad (i : Usize) (v : Roots) (p : List U8) (n : Usize) (x y : Roots × Output)
    (rel : paired p x y) :
    Sim (paired p) (innerRun i v 0#usize n x) (innerRun i v 0#usize n y) := by
  apply simulation (innerIter i v) _ _ _ _ (Nat.zero_le _) _ _ rel
  rintro j ⟨a,u⟩ ⟨b,w⟩ ⟨eq,h⟩
  change a = b at eq
  subst b
  simp only [innerStep,lift,bind_ok,uncurry]
  apply same
  intro
  apply same
  intro
  apply same
  intro
  apply thenSim (extend p u w h _)
  exact fun _ _ e => pureSim ⟨rfl,e⟩

#print axioms innerPad
end V2.ClientProof.Interval
