import Couple.Coupled
import Couple.Monitor

noncomputable section
namespace V2Model.B3.Retry
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Cost2 V2.Sound.RO V2.Sound.RO.Exchange V2.ZK5 V2.ZK5.Hybrid.Lazy V2.MultiRho5
open V2.ZK5.Campaign V2.ZK5.Campaign.Seeded V2.ZK5.Campaign.Seeded.Online
open Wire Joint Attempted V2.ZK5.Honest V2.Stopping5 PrivateDraws
open Forest Forest.Derivation Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local notation "E" => v2EquivF_comp

/-- First successful digest at or after the current counter, then resume
at the following digest. Exhaustion of the counter is a model error. -/
def longer (block : ℕ → Digest) : (n : ℕ) → ℕ → Option (Fin n → Pair)
  | 0,_ => some Fin.elim0
  | n+1,c =>
    if h : ∃ j, c ≤ j ∧ j < 2^64 ∧ (first8Digest (block j)).isSome then
      let j := Nat.find h
      (longer block n (j+1)).map (Fin.cons (α := fun _ => Pair) (fun _ => block j))
    else none

variable (H : Hash) (p : Public) (d s : Digest)

def capped := permSeed Order.layout E p d H s

/-- The eight surplus legacy slots only occur in the comparison experiment.
On a private sampling error, use the exact legacy prefix and scan whole
trace blocks until the first success. Retain both F candidates at each row. -/
def fallback (i : Fin 8) : Option Observer.Expansion :=
  let a := row H p d s i
  let x := Forest.tapes ((capped H p d s).expansion i)
  if a 1 ≠ 0 ∧ a 2 ≠ 0 ∧ a 3 ≠ 0 ∧
      (∀ j : Fin 21353, j.val < 21345 → (baseWord (x.1 j)).isSome) ∧
      (∀ j, (pairRead E (x.2.2 j)).isSome) then
    let block := fun j => H (noise ++ octets (tagWord H p d s (i,0)) ++ le64 j)
    (longer block 8246 0).map fun values =>
      Forest.tapes.symm (x.1,fun j => values (Order.visitOrder (Concrete.source.symm j)),x.2.2)
  else none

def revised : Coins where
  expansion i := if (capped H p d s).ok i then (capped H p d s).expansion i
    else (fallback H p d s i).getD (fun _ => 0)
  ok i := if (capped H p d s).ok i then true else (fallback H p d s i).isSome
  salt := saltWord H p d s

theorem same (i : Fin 8) (ok : (capped H p d s).ok i = true) :
    (capped H p d s).expansion i = (revised H p d s).expansion i ∧
    (capped H p d s).ok i = (revised H p d s).ok i := by
  simp only [revised,ok,ite_true,and_self]

theorem unchanged (c : Online.Request) :
    let a := capped H p d s
    let b := revised H p d s
    visit E H c a 7 le_rfl = visit E H c b 7 le_rfl ∨
      serialise (visit E H c a 7 le_rfl) = .failedSeed := by
  intro a b
  rw [visitEq,visitEq]
  let l := logOf E H c a
  have finishSame (i : Fin 8) (hl : live E a l i) (hv : ¬ (verdict E l i).isLeft) :
      resultOf E H c a = resultOf E H c b := by
    have prefixA : CoinsAgreeUpto a b i.val := by
      refine ⟨fun j hj => same H p d s j ?_,fun _ _ _ => rfl⟩
      rcases lt_or_eq_of_le (show j ≤ i from hj) with lt|rfl
      · exact (hl.2 _ lt).1
      · exact hl.1
    exact (fill_and_finish_indep_after_stop E c a b H i prefixA ⟨hl.2,.inr hv⟩).2.1
  by_cases win : ∃ i, live E a l i ∧ verdict E l i = .inr (some (challenges (replies l i)))
  · obtain ⟨i,hl,hv⟩ := win
    exact .inl (finishSame i hl (by rw [hv]; exact Bool.false_ne_true))
  by_cases scan : ∃ i, live E a l i ∧ verdict E l i = .inr none
  · obtain ⟨i,hl,hv⟩ := scan
    exact .inl (finishSame i hl (by rw [hv]; exact Bool.false_ne_true))
  by_cases ok : ∀ i, a.ok i = true
  · have agree : a = b := by
      have e := funext fun i => (same H p d s i (ok i)).1
      have o := funext fun i => (same H p d s i (ok i)).2
      exact congrArg₂ (fun u v => Coins.mk u v (saltWord H p d s)) e o
    exact .inl (congrArg (resultOf E H c) agree)
  right
  change serialise (finish E a l) = _
  rw [finish,dite_eq_right win,ite_eq_right scan,ite_eq_right ok]
  rfl

#print axioms unchanged
end V2Model.B3.Retry
