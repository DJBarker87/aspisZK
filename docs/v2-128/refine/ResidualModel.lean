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

-- Uses V2.Sound.IOP.Payment.{partialRound,quad,step,evaluatePoseidon24Quad} from P6/P8.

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
