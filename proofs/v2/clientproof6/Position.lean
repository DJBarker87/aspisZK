import RoundStores
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical fullRound24 internalRound24 intRc24 extRc24)
open V2.ClientProof.Matrix (Rate Aux States)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option pp.maxSteps 140
open AspisV2Client aspis_statement.poseidon24
open V2.ClientProof.Matrix
open V2.ClientProof.Interval (inc number)
open aspis_statement.pool_v1.f5w24_trace

def peek {n : Usize} (a : Table n) (c r : Nat) : Option U32 :=
  (a.val[c]?).bind fun v => v.val[r]?

variable {n : Usize} {a b d : Table n} {i j : Usize} {x : U32} {v : Col}

theorem found {α : Type} {xs : Array α n} {y : α}
    (h : Array.index_usize xs i = .ok y) : xs.val[i.val]? = some y := by
  have l : i.val < xs.val.length := by
    by_contra! bad
    simp [Array.index_usize,List.getElem?_eq_none bad] at h
  rw [List.getElem?_eq_getElem l]
  exact congrArg some (Result.ok_injective
    ((Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem l)).symm.trans h))

def Writes (a b : Table n) (r k : Nat) (xs : List U32) :=
  (∀ c < k, peek b c r = xs[c]?) ∧
  (∀ c, k ≤ c → peek b c r = peek a c r) ∧
  ∀ c l, l ≠ r → peek b c l = peek a c l

def Many (a b : Table n) (r k w : Nat) (f : Nat → List U32) :=
  (∀ t < k, ∀ c < w, peek b c (r+t) = (f t)[c]?) ∧
  ∀ c l, l < r ∨ r+k ≤ l → peek b c l = peek a c l

theorem beginRow (a : Table n) (r : Nat) (xs : List U32) : Writes a a r 0 xs :=
  ⟨by intro _ h; omega,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem beginRows (a : Table n) (r w : Nat) (f : Nat → List U32) : Many a a r 0 w f :=
  ⟨by intro _ h; omega,fun _ _ _ => rfl⟩

theorem nextRow {r k w : Nat} {f : Nat → List U32}
    (h : Many a b r k w f) (u : Writes b d (r+k) w (f k)) : Many a d r (k+1) w f := by
  constructor
  · intro t ht c hc
    by_cases e : t = k
    · subst t; exact u.1 _ hc
    exact (u.2.2 _ _ (by omega)).trans (h.1 _ (by omega) _ hc)
  intro c l hl
  exact (u.2.2 _ _ (by omega)).trans (h.2 _ _ (by omega))

theorem nextCell {xs : List U32} {r : Nat}
    (h : Writes a b r i.val xs) (g : Fits b)
    (hv : Array.index_mut_usize b i = .ok (v,b.set i))
    (e : j.val = r) (lt : j.val < 1024) (get : xs[i.val]? = some x) :
    Writes a (b.set i (v.set j x)) r (i.val+1) xs := by
  subst r
  obtain ⟨w,hw,eq⟩ := Interval.returned (by
    unfold Array.index_mut_usize at hv
    exact hv : Std.bind (Array.index_usize b i) (fun z => Result.ok (z,b.set i)) = .ok (v,b.set i))
  have same : w = v := congrArg Prod.fst (Result.ok_injective eq)
  subst w
  have f := found hw
  have l : i.val < b.val.length := by
    by_contra! bad; simp [List.getElem?_eq_none bad] at f
  have m : j.val < v.val.length := by rw [(g _ (List.mem_of_getElem? f)).1]; exact lt
  refine ⟨?_,?_,?_⟩
  · intro c hc
    by_cases z : i.val = c
    · subst c
      simp only [peek,Array.set_val_eq,List.getElem?_set_self l,Option.bind_some,
        alloc.vec.Vec.set_val_eq,List.getElem?_set_self m,get]
    rw [← h.1 c (by omega)]
    simp only [peek,Array.set_val_eq,List.getElem?_set_ne z]
  · intro c hc
    rw [← h.2.1 c (by omega)]
    simp only [peek,Array.set_val_eq,List.getElem?_set_ne (show i.val ≠ c by omega)]
  intro c t ht
  rw [← h.2.2 c t ht]
  by_cases z : i.val = c
  · subst c
    simp only [peek,Array.set_val_eq,List.getElem?_set_self l,f,Option.bind_some,
      alloc.vec.Vec.set_val_eq,List.getElem?_set_ne (Ne.symm ht)]
  simp only [peek,Array.set_val_eq,List.getElem?_set_ne z]

def stateWords (rows : States) (i : Nat) := (rows.val[i]?.getD Construction.zeroState).val
def auxWords (aux : Aux) (i : Nat) := (triple aux i).val

end V2.ClientProof.Round
