import P14.Product
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


variable (e : Fin orderF ≃ F) (i : Fin 8)
theorem iid (E : Record8 → Prop) (T : Option Info → PMF Bool) :
    let q := (uniformOfFintype Observer.Bundle).map (history e)
    yes (q.bind (selectTest (event i E) (current i T))) =
    yes (q.bind (indicator (event i E))) *
      yes ((uniformOfFintype Observer.Sample).bind fun b => T (entry e b)) := by
  refine independentAt i (history e) (event i E) (current i T) (fun b => T (entry e b))
    (fun b d h => pastEq i E (entry e ∘ b) (entry e ∘ d) (fun j hj => congrArg (entry e) (h j hj.ne))) ?_
  intro b h
  have ok := h.2
  simp only [current,history,stopped] at ok ⊢
  split at ok
  next good => rw [if_pos good,Option.getD_some,Function.comp_apply]
  · contradiction

theorem later (R : Finset Bytes) (c : Request) (h : Store) (S : Finset Bytes)
    (all : TrialHash.complete R) (past : coversStore S h)
    (E : Record8 → Prop) (T : Option Info → PMF Bool) :
    let p := (uniformOfFintype AllWords).map (hashedHistory e R c h)
    let massE := yes (p.bind (indicator (event i E)))
    0 < massE →
    |yes (p.bind (selectTest (event i E) (current i T))) / massE -
      yes ((uniformOfFintype Observer.Sample).bind fun b => T (entry e b))| ≤
      2 * TrialHash.cost S.card / massE := by
  intro p massE pos
  exact conditioned _ _ _ _ _ _ (joint e R c h S all past) (iid e i E T) pos

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
