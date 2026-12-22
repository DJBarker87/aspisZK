import Bridge9
import Decide9

noncomputable section
namespace V2.Coupling.R3.Risk
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange MultiRho3
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Lower7
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
attribute [local irreducible] StrictRank.check Trial.pointsOf Concrete.blocks MultiRho3.logOf

variable (e : Fin orderF ≃ F) (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest)
  (w : Coins) (l : Log) (i : Fin 8)
local notation "z₀" => (challenges (replies l i))
local notation "p₀" => (Trial.pointsOf e Trial.Domain.node (Trial.remaining z₀))

-- Countermodel for the implication between two postconditions only.
-- No equality between this abstract return sequence and the Rust run is claimed.
theorem insufficient (hl : live e w l i) :
    ∃ t, (∀ j, Classified H p s j (t j)) ∧ ¬AtLive e w l t := by
  by_cases left : (verdict e l i).isLeft
  · refine ⟨fun _ => .ok (.Err .Transcript),fun _ => .inr (.inl rfl),fun a => ?_⟩
    cases Result.ok_injective (a.reject i hl left)
  refine ⟨fun _ => .ok (.Err .Rejected),fun _ => .inl rfl,fun a => ?_⟩
  cases h : verdict e l i with
  | inl r => rw [h] at left; exact left rfl
  | inr r =>
    cases r with
    | none => cases Result.ok_injective (a.scan i hl h)
    | some z =>
      obtain ⟨ready,_,_,eq⟩ := (StrictRank.publishes e Trial.Domain.node z₀ z).mp h
      obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp ready.2.1
      rw [← eq] at h
      obtain ⟨_,_,run,_⟩ := a.emit i hl h q hq
      cases Result.ok_injective run

def balancedSuccess :=
  circles e (z₀).1.1 ≠ none ∧ chooseSet (z₀).1.2 ≠ none ∧
  StrictRank.basis e z₀ ∧ StrictRank.four (Concrete.blocks p₀) ∧ passes p₀

theorem winner :
    verdict e l i = .inr (some z₀) ↔ balancedSuccess e l i ∧ ¬indicator p₀ := by
  constructor
  · intro win
    have ready := ((StrictRank.publishes e Trial.Domain.node _ _).mp win).1
    obtain ⟨⟨basis,four⟩,strictP⟩ := (afterScan e z₀ ready.1 ready.2.1).mp win
    have cols := (exactTest p₀).mp strictP
    exact ⟨⟨ready.1,ready.2.1,basis,four,cols.1⟩,cols.2⟩
  · rintro ⟨⟨c,q,b,f,t⟩,no⟩
    exact accept e z₀ c q b f t no

variable (t : Fin 8 → Retry5.Trial)
def published := ∃ v ranks, t i = .ok (.Ok (v,ranks))
def lower := live e w l i ∧ published i t ∧ balancedSuccess e l i ∧ indicator p₀

theorem lowerFault (h : lower e w l i t) :
    fault e w l t i ∧ Module.finrank M (span p₀) < dim p₀ := by
  obtain ⟨hl,⟨v,r,out⟩,⟨c,q,b,f,ok⟩,flag⟩ := h
  have no := mt (winner e l i).mp (fun h => h.2 flag)
  have left : (verdict e l i).isLeft := by
    cases h : verdict e l i with
    | inl => rfl
    | inr a =>
      cases a with
      | some y =>
        have eq := ((StrictRank.publishes e Trial.Domain.node z₀ y).mp h).2.2.2
        rw [← eq] at h
        exact False.elim (no h)
      | none =>
        unfold verdict StrictRank.check at h
        dsimp only [Trial.model,Concrete.attempt] at h
        rw [ite_eq_right c,ite_eq_right q] at h
        split_ifs at h; cases h
  exact ⟨⟨hl,.inl ⟨left,by rw [out]; simp⟩⟩,(remaining e z₀ c q b f ok no).2⟩

-- Both sides published, so the discrepancy is in the serialisation.
def content := fault e w l t i ∧ published i t ∧ verdict e l i = .inr (some z₀)
def stop := fault e w l t i ∧ ¬lower e w l i t ∧ ¬content e w l i t

theorem splitFault : fault e w l t i ↔ lower e w l i t ∨ stop e w l i t ∨ content e w l i t := by
  constructor
  · intro h
    by_cases a : lower e w l i t
    · exact .inl a
    by_cases b : content e w l i t
    · exact .inr (.inr b)
    exact .inr (.inl ⟨h,a,b⟩)
  · rintro (a|b|c)
    · exact (lowerFault e w l i t a).1
    · exact b.1
    · exact c.1

#print axioms insufficient
#print axioms winner
#print axioms lowerFault
#print axioms splitFault
end V2.Coupling.R3.Risk
