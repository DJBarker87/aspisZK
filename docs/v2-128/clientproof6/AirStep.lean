import RoundMap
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

abbrev RowAux := Array U32 3#usize
def MatchAux (z : Payment.State) (a : RowAux) :=
  ∀ j : Fin 3, z (24+j.val) = embed (wordAt a.val j.val)

def MatchRate (x : Payment.State) (rate : Rate) :=
  ∀ i < 14, x i = embed (wordAt rate.val i)

def Correct (r : Nat) (s t : State24) (a : RowAux) (rate : Rate) :=
  ∀ z x : Payment.State, Represents z s →
    (r = 0 → MatchRate x rate) → (2 ≤ r → r ≤ 5 → MatchAux z a) →
    Represents (Payment.step r z x).1 t ∧ Payment.pack (Payment.step r z x).2 0 = 0

theorem packedZero (z : Payment.State) (h : ∀ i : Fin 4, z i.val = 0) : Payment.pack z 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp only [Nat.zero_add,h i,mul_zero]

variable {s t : State24} {a : RowAux} {rate : Rate}

theorem initial (h : t = ext 1 (ext 0 (Perm.extLinear24 (absorb s rate.val 0 14)))) :
    Correct 0 s t a rate := by
  intro z x hz hx _
  rw [h]
  refine ⟨full 1 (full 0 (linear ?_)),packedZero _ (fun _ => rfl)⟩
  intro i
  by_cases lt : i.val < 14
  · simp only [absorb,Nat.zero_add,lt,ite_true,hz i,hx rfl _ lt,map_add]
  simp only [absorb,lt,ite_false,hz i]

theorem second (h : t = ext 3 (ext 2 s)) : Correct 1 s t a rate := by
  intro z x hz _ _
  rw [h]
  exact ⟨full _ (full _ hz),packedZero _ (fun _ => rfl)⟩

theorem finalPair (r : Nat) (lo : 9 ≤ r)
    (h : t = ext (4+2*(r-9)+1) (ext (4+2*(r-9)) s)) : Correct r s t a rate := by
  intro z x hz _ _
  simp only [Payment.step,ite_eq_right (show r ≠ 0 by omega),ite_eq_right (show r ≠ 1 by omega),
    ite_eq_right (show ¬ r ≤ 5 by omega),ite_eq_right (show ¬ r ≤ 8 by omega),h]
  exact ⟨full _ (full _ hz),packedZero _ (fun _ => rfl)⟩

theorem innerPair (r : Nat) (lo : 6 ≤ r) (hi : r ≤ 8)
    (h : t = int (16+2*(r-6)+1) (int (16+2*(r-6)) s)) : Correct r s t a rate := by
  intro z x hz _ _
  simp only [Payment.step,ite_eq_right (show r ≠ 0 by omega),ite_eq_right (show r ≠ 1 by omega),
    ite_eq_right (show ¬ r ≤ 5 by omega),ite_eq_left hi,h]
  exact ⟨inner _ (inner _ hz rfl) rfl,packedZero _ (fun _ => rfl)⟩

theorem innerFour (r : Nat) (lo : 2 ≤ r) (hi : r ≤ 5)
    (i : Nat) (idx : i = 4*(r-2)) (u v w : State24)
    (e : u = int i s) (f : v = int (i+1) u) (g : w = int (i+2) v) (k : t = int (i+3) w)
    (a0 : wordAt a.val 0 = u 0) (a1 : wordAt a.val 1 = v 0) (a2 : wordAt a.val 2 = w 0) :
    Correct r s t a rate := by
  intro z x hz _ extra
  have aux := extra lo hi
  have p : Represents (Payment.partialRound i z (z 0)) u := e.symm ▸ inner i hz rfl
  have h0 : z 24 = embed (u 0) := (aux 0).trans (congrArg embed a0)
  have l0 := h0.trans (p 0).symm
  have q : Represents (Payment.partialRound (i+1) (Payment.partialRound i z (z 0)) (z 24)) v :=
    f.symm ▸ inner (i+1) p l0
  have h1 : z 25 = embed (v 0) := (aux 1).trans (congrArg embed a1)
  have l1 := h1.trans (q 0).symm
  have y := inner (i+2) q l1
  rw [← g] at y
  have h2 : z 26 = embed (w 0) := (aux 2).trans (congrArg embed a2)
  have l2 := h2.trans (y 0).symm
  simp only [Payment.step,ite_eq_right (show r ≠ 0 by omega),ite_eq_right (show r ≠ 1 by omega),
    ite_eq_left hi,← idx,Payment.quad]
  refine ⟨k.symm ▸ inner (i+3) y l2,packedZero _ ?_⟩
  intro j
  fin_cases j
  · exact sub_eq_zero.mpr l0
  · exact sub_eq_zero.mpr l1
  · exact sub_eq_zero.mpr l2
  rfl

theorem packed (r : Nat) (h : Correct (r%16) s t a rate) (z next x : Payment.State)
    (hz : Represents z s) (hn : Represents next t) (hx : r%16 = 0 → MatchRate x rate)
    (ha : 2 ≤ r%16 → r%16 ≤ 5 → MatchAux z a) (j : Nat) :
    Payment.poseidon r z next x j = 0 := by
  obtain ⟨v,p⟩ := h z x hz hx ha
  unfold Payment.poseidon
  split
  · by_cases small : j < 6
    · rw [ite_eq_left small]
      apply sub_eq_zero.mpr
      apply Finset.sum_congr rfl
      intro i _
      let c : Fin 24 := ⟨4*j+i.val,by omega⟩
      exact congrArg (_ * ·) ((hn c).trans (v c).symm)
    rw [ite_eq_right small]
    exact p
  rfl

#print axioms innerFour
#print axioms packed
end V2.ClientProof.Round
