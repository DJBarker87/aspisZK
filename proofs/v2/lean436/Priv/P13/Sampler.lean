import Priv.P13.Publication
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


open Observer PrivateDraws Sound.IOP
variable (e : Fin orderF ≃ F) {a : Online.Input} (v : Witness a) (u : Rest)
local notation "node" => Trial.Domain.node
local notation "d" => Trial.model e node
local notation "μ" => uniformOfFintype Trial.Pool
local notation "g" => StrictRank.check e node

def failedDraw (t : Bundle) :=
  Checked.observe e node (Payment.relation a.statement v.1)
    (Trial.payment a.statement e node v.1 (v.2.2.1 u)) v.2.1
    (fun _ _ _ _ => false) (fun _ _ => false) (fun _ => true) 8 t []

theorem readAll {X K : Type} {n : ℕ} (f : X → Option K) (t : Fin n → X)
    (h : ∃ y : Fin n → K, List.ofFn (f ∘ t) = List.ofFn (some ∘ y)) :
    ∀ j, (f (t j)).isSome := by
  obtain ⟨y,hy⟩ := h
  intro j
  have eq : f (t j) = some (y j) := congrFun (List.ofFn_injective hy) j
  rw [eq]; rfl

attribute [local irreducible] Forest.tapes Trial.model StrictRank.check
theorem firstError (t : Bundle) (no : (material e t).ok 0 ≠ true) : failedDraw e v u t = true := by
  simp only [material,supply,usable] at no
  rw [failedDraw,Checked.observe]
  simp only [readVec]
  split_ifs with a b c p q r <;> try rfl
  exact (no (if_pos ⟨a,b,c,readAll _ _ p,readAll _ _ q,readAll _ _ r⟩)).elim

theorem noFailure (n : ℕ) (rs : List Reason) :
    retry μ g (fun _ _ => PMF.pure false) n rs = PMF.pure false := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    rw [retry]
    refine Eq.trans ?_ (PMF.bind_const μ (PMF.pure false))
    apply congrArg (PMF.bind μ)
    funext i
    cases g i <;> simp [ih]

theorem samplerLoss :
    yes ((uniformOfFintype Bundle).bind fun t => PMF.pure (failedDraw e v u t)) ≤ Strict.loss := by
  have b := StrictRank.stopped a.statement e node v.1 (v.2.2.1 u) v.2.1
    (fun _ _ _ _ => PMF.pure false) (fun _ _ => PMF.pure false) (fun _ => PMF.pure true)
  have h := b (fun z => PMF.pure z)
  have same : simulated (publicData d) (fun _ _ _ _ => PMF.pure false)
      (fun _ _ => PMF.pure false) =
      (fun (_ : List Reason) (_ : Option (Option Trial.Pool)) => PMF.pure false) := by
    funext rs t
    rcases t with _|(_|j)
    · rfl
    · rfl
    · simp only [simulated,terminal,simTape]; unfold dummy; simp only [bind_const]
  rw [same,PMF.bind_pure,PMF.bind_pure,noFailure,show yes (PMF.pure false) = 0 by simp [yes],sub_zero] at h
  unfold failedDraw
  rw [Checked.observation]
  exact (le_abs_self _).trans h

#print axioms firstError
#print axioms samplerLoss
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
