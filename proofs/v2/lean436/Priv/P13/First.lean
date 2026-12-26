import Priv.P13.Sampler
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
namespace TrialHash
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


variable (e : Fin orderF ≃ F) {a : Online.Input} (v : Witness a)
local notation "μ" => uniformOfFintype AllWords
include v in
theorem drawLoss : chance μ (fun x => (coinsAt e x).ok 0 ≠ true) ≤ Strict.loss := by
  let u := (byQuery 0).2
  let fail := failedDraw e v u
  have eq : ((μ).bind fun x => PMF.pure (fail (byQuery x).1)) =
      (uniformOfFintype Observer.Bundle).bind (fun t => PMF.pure (fail t)) := by
    rw [split byQuery]
    simp only [Equiv.apply_symm_apply,PMF.bind_const]
  have cmp := samplerLoss e v u
  change yes ((uniformOfFintype Observer.Bundle).bind (fun t => PMF.pure (fail t))) ≤ _ at cmp
  rw [← eq,yes_bind] at cmp
  refine le_trans ?_ cmp
  apply meanMono
  intro x
  dsimp only
  split
  next no =>
    have h : fail (byQuery x).1 = true := firstError e v u _ no
    simp [h,yes]
  · exact ENNReal.toReal_nonneg

def firstProof : Result → Bool
  | .proof i _ => decide (i = 0)
  | _ => false

variable (w : Coins) (l : Log)
def liveSignal := if w.ok 0 then some (signal (verdict e l 0)) else none
def success : Option (Reason ⊕ Bool) → Bool
  | some (.inr b) => b
  | _ => false

theorem passed (i : Fin 8)
    (ok : verdict e l i = .inr (some (challenges (replies l i)))) :
    firstProof (serialise (conclude l i)) = decide (i = 0) := by
  have hs : chooseSet (challenges (replies l i)).1.2 ≠ none :=
    ((StrictRank.publishes e Trial.Domain.node _ _).mp ok).1.2.1
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hs
  rw [conclude,hs]; rfl

attribute [local irreducible] StrictRank.check
theorem succeeds :
    success (liveSignal e w l) = true ↔ live e w l 0 ∧
      verdict e l 0 = .inr (some (challenges (replies l 0))) := by
  have live0 : live e w l 0 ↔ w.ok 0 = true :=
    ⟨fun h => h.1,fun h => ⟨h,fun j lt => False.elim (Fin.not_lt_zero j lt)⟩⟩
  rw [live0,liveSignal]
  split
  next ok =>
    obtain ⟨z,eq⟩ : ∃ z, verdict e l 0 = z := ⟨_,rfl⟩
    rcases z with r|(_|j)
    · simp [eq,signal,success]
    · simp [eq,signal,success]
    · have h : challenges (replies l 0) = j :=
        ((StrictRank.publishes e Trial.Domain.node _ _).mp eq).2.2.2
      rw [← h] at eq
      simp [eq,signal,success,ok]
  next no => simp [success,no]

attribute [local irreducible] conclude verdict
theorem firstResult : firstProof (serialise (finish e w l)) = success (liveSignal e w l) := by
  rw [Bool.eq_iff_iff,succeeds,finish]
  split
  next ok =>
    have h := ok.choose_spec
    rw [passed e l _ h.2,decide_eq_true_eq]
    constructor
    · intro eq
      rw [eq] at h
      exact h
    · intro first
      by_contra ne
      have bad := (h.1.2 0 (Fin.pos_of_ne_zero ne)).2
      rw [first.2] at bad
      contradiction
  next no =>
    have absent := fun t => no (Exists.intro 0 t)
    split_ifs <;> simp [serialise,firstProof] <;> exact fun a b => absent ⟨a,b⟩

#print axioms drawLoss
#print axioms succeeds
#print axioms firstResult
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
