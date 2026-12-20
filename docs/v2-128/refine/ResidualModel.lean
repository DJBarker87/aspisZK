import DenseFour
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


end
end V2.Refine

namespace V2.Sound.IOP.Payment
noncomputable section
def partialRound (r : ℕ) (z : State) (u : F) : State :=
  let y := fun i => if i = 0 then (u + ((partialConstants[r]?.getD 0 : ℕ) : F))^5 else z i
  let s := ∑ j : Fin 24, y j.val
  fun i => if i = 0 then s-2*y 0 else s+2^(i-1)*y i

def quad (r : ℕ) (z : State) : State × State :=
  let u := partialRound r z (z 0)
  let v := partialRound (r+1) u (z 24)
  let w := partialRound (r+2) v (z 25)
  (partialRound (r+3) w (z 26),fun i => match i with
    | 0 => z 24-u 0
    | 1 => z 25-v 0
    | 2 => z 26-w 0
    | _ => 0)

def step (localRow : ℕ) (z flipped : State) : State × State :=
  if localRow = 0 then
    (full 1 (full 0 (external fun i => if i < 14 then z i+flipped i else z i)),0)
  else if localRow = 1 then (full 3 (full 2 z),0)
  else if localRow ≤ 5 then quad (4*(localRow-2)) z
  else if localRow ≤ 8 then
    let r := 16+2*(localRow-6)
    let u := partialRound r z (z 0)
    (partialRound (r+1) u (u 0),0)
  else
    let r := 4+2*(localRow-9)
    (full (r+1) (full r z),0)

variable (l : State)
def evaluatePoseidon24Quad (b : F) (z next flipped : State) (g : ℕ) : F :=
  let q := fourRounds (quadRC l) z
  let w := l 2 + l 3 + l 4 + l 5
  if g < 6 then
    let residual := fun a => pack next g - pack a g
    b * (l 0 * residual (step 0 z flipped).1 +
      (l 1 + l 9 + l 10) * residual
        (externalRound (fullRC l 1) (externalRound (fullRC l 0) z)) +
      w * residual q.1 +
      (l 6 + l 7 + l 8) * residual (twoRounds (doubleRC l) z))
  else b * (w * pack q.2 0)

end
end V2.Sound.IOP.Payment

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


def SevenPrefix (out : Seven) (v : Vector24) (n : ℕ) :=
  ∀ i < n, ∃ a, out.val[i]? = some a ∧ CanonF a ∧ absF a = v i

theorem seven_extend {out : Seven} {v : Vector24} {g : Usize} (lt : g.val < 7)
    (before : SevenPrefix out v g.val) {q : Quintic} (cq : CanonF q) (eq : absF q = v g.val) :
    ∃ u, Array.update out g q = Result.ok u ∧ SevenPrefix u v (g.val+1) := by
  have len : g.val < out.val.length := by rw [out.property]; exact lt
  refine ⟨Aeneas.Std.Array.set out g q,by simp [Array.update,Aeneas.Std.Array.set,List.getElem?_eq_getElem len],?_⟩
  intro i hi
  by_cases h : i = g.val
  · subst i
    exact ⟨q,by simp [Aeneas.Std.Array.set,lt],cq,eq⟩
  obtain ⟨a,ea,ca,ra⟩ := before i (by omega)
  exact ⟨a,by simp [Aeneas.Std.Array.set,Ne.symm h,ea],ca,ra⟩

def firstRoundPair (z flipped : Vector24) :=
  full 1 (full 0 (external fun i => if i < 14 then z i + flipped i else z i))

def fullRoundPair (l z : Vector24) :=
  externalRound (fullRC l 1) (externalRound (fullRC l 0) z)

def lowFull (l : Vector24) := l 1 + l 9 + l 10
def lowQuad (l : Vector24) := l 2 + l 3 + l 4 + l 5
def lowDouble (l : Vector24) := l 6 + l 7 + l 8

structure Weighted (l : Vector24) (a b c d : Quintic) : Prop where
  ca : CanonF a
  cb : CanonF b
  cc : CanonF c
  cd : CanonF d
  va : absF a = l 0
  vb : absF b = lowFull l
  vc : absF c = lowQuad l
  vd : absF d = lowDouble l

#print axioms seven_extend
end
end V2.Refine
