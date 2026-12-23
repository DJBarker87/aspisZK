import AirStep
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

def value (rows : States) (i : Nat) :=
  state24OfArray (rows.val[i]?.getD Construction.zeroState)

def triple (aux : Aux) (q : Nat) := aux.val[q]?.getD (Array.repeat 3#usize 0#u32)
def extras (aux : Aux) (r : Nat) :=
  if r < 2 then Array.repeat 3#usize 0#u32 else triple aux (r-2)

structure History (start : State24) (rate : Rate) (n : Nat) (rows : States) (aux : Aux) (s : State24) : Prop where
  init : value rows 0 = start
  last : value rows n = s
  good : ∀ r < n, Correct r (value rows r) (value rows (r+1)) (extras aux r) rate

theorem updated {α : Type} {n : Usize} {a b : Array α n} {i : Usize} {x : α}
    (h : Array.update a i x = .ok b) : b.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · simp [Result.fail] at h
  cases Result.ok_injective h
  rw [Array.from_val]

theorem rowSet {a b : States} {i : Usize} {x : State}
    (h : Array.update a i x = .ok b) (lt : i.val < 12) :
    value b i.val = state24OfArray x ∧ ∀ j < i.val, value b j = value a j := by
  have len : i.val < a.val.length := by rw [a.property]; exact lt
  constructor
  · simp only [value,updated h,List.getElem?_set_self len,Option.getD_some]
  intro j hj
  simp only [value,updated h,List.getElem?_set_ne (show i.val ≠ j by omega)]

theorem advance {start s : State24} {rate : Rate} {n : Nat} {a b : States} {u v : Aux}
    {i : Usize} {x : State} (h : History start rate n a u s)
    (put : Array.update a i x = .ok b) (index : i.val = n+1) (lt : n < 11)
    (keep : ∀ r < n, extras v r = extras u r)
    (step : Correct n s (state24OfArray x) (extras v n) rate) :
    History start rate (n+1) b v (state24OfArray x) := by
  obtain ⟨last,prior⟩ := rowSet put (by omega)
  rw [index] at last prior
  refine ⟨(prior _ (by omega)).trans h.init,last,?_⟩
  intro r hr
  by_cases e : r = n
  · subst r; rw [last,prior _ hr,h.last]; exact step
  rw [prior _ hr,prior _ (by omega),keep _ (by omega)]
  exact h.good _ (by omega)

theorem recorded {a b : Aux} {q j : Usize} {s : State} {x : U32} {u v : RowAux}
    (lt : q.val < 4) (lj : j.val < 3)
    (read : Array.index_usize s 0#usize = .ok x)
    (get : Array.index_mut_usize a q = .ok (u,a.set q))
    (set : Array.update u j x = .ok v) (new : a.set q v = b) :
    wordAt (triple b q.val).val j.val = state24OfArray s 0 ∧
    (∀ k < j.val, wordAt (triple b q.val).val k = wordAt (triple a q.val).val k) ∧
    ∀ k < q.val, triple b k = triple a k := by
  subst b
  have l : q.val < a.val.length := by rw [a.property]; exact lt
  have m : j.val < u.val.length := by rw [u.property]; exact lj
  have e := Funds5P.InitState.array_index_usize_eq a q _ (List.getElem?_eq_getElem l)
  simp only [Array.index_mut_usize,e,bind_tc_ok,Result.ok.injEq,Prod.mk.injEq,and_true] at get
  have old : triple a q.val = u := by rw [triple,List.getElem?_eq_getElem l,Option.getD_some,get]
  have w : triple (a.set q v) q.val = v := by
    simp only [triple,Array.set_val_eq,List.getElem?_set_self l,Option.getD_some]
  rw [w,old,updated set]
  refine ⟨?_,?_,?_⟩
  · have l0 : (0#usize).val < s.val.length := by rw [s.property]; decide
    have z := Result.ok_injective ((Funds5P.InitState.array_index_usize_eq s 0#usize _
      (List.getElem?_eq_getElem l0)).symm.trans read)
    simp only [wordAt,List.getElem?_set_self m,Option.getD_some,← z]
    rfl
  · intro k hk; simp only [wordAt,List.getElem?_set_ne (show j.val ≠ k by omega)]
  intro k hk; simp only [triple,Array.set_val_eq,List.getElem?_set_ne (show q.val ≠ k by omega)]

end V2.ClientProof.Round
