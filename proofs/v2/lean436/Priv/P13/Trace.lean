import Priv.P13.HashStep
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

variable (R : Finset Bytes) (e : Fin orderF ≃ F) (w : Coins) (x : AllWords) (c : Request)
def clearAt (h : Store) (r : ℕ) :=
  ∀ i k, r ≤ rank i → beforeGuard i → origin x k i → h k = none
def complete (R : Finset Bytes) := ∀ k, capKey k → k ∈ R

theorem advance (l : Log) (h : Store) (i : Event) (u : Option Bytes)
    (inj : Function.Injective x) (all : complete R) (old : labels e w x l (rank i))
    (free : clearAt x h (rank i))
    (valid : beforeGuard i → u = none ∧ ¬active e w l i ∨ ∃ k, u = some k ∧ origin x k i) :
    let d := x (Online.slot i)
    let k := askKey c u
    let v := Deferred.response R h k d
    labels e w x (record l i u v) (rank i+1) ∧
    clearAt x (if u.isSome then save R h k d else h) (rank i+1) := by
  intro d k v
  constructor
  · intro j hj earlyJ a
    have before : active e w l j := by
      refine stable _ _ _ _ _ ?_ a earlyJ
      intro z hz
      exact (Function.update_of_ne (show z ≠ i by rintro rfl; omega) _ _).symm
    by_cases eq : j = i
    · subst j
      obtain ⟨-,bad⟩|⟨b,rfl,o⟩ := valid earlyJ
      · contradiction
      have mem := all b (pinned x b i o).1
      have fr := free _ _ le_rfl earlyJ o
      simp only [answer,record,Function.update_self,v,k,askKey,d,Deferred.response,fr,
        if_pos mem,Option.getD_some,Option.getD_none,Option.map_some]
    · have ne : rank j ≠ rank i := fun z => eq (order.injective (Fin.ext z))
      rw [answer,record,Function.update_of_ne eq]
      exact old j (by omega) earlyJ before
  · intro j b hj earlyJ o
    have earlyI : beforeGuard i := (show rank i ≤ rank j by omega).trans earlyJ
    have fr := free _ _ (by omega : rank i ≤ rank j) earlyJ o
    rcases valid earlyI with ⟨rfl,_⟩|⟨a,rfl,ha⟩
    · exact fr
    · have ne : b ≠ a := by
        rintro rfl
        have := originInj x inj b i j earlyI earlyJ ha o
        subst j; omega
      simp only [Option.isSome_some,if_true,save,k,askKey,Option.getD_some,Function.update_of_ne ne,fr]

attribute [local irreducible] next labels clearAt
theorem replay (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (r : ℕ)
    (clocked : ∀ k, rank (p k) = r+k.val) (salt : salts w x) (inj : Function.Injective x)
    (all : complete R) (old : labels e w x l r) (free : clearAt x h r) :
    labels e w x (replaySlots R e c w m p l h (fun k => x (Online.slot (p k)))).1 (r+m) := by
  induction m generalizing l h r with
  | zero => exact old
  | succ m ih =>
    have now : rank (p 0) = r := by simpa using clocked 0
    subst r
    have both := advance R e w x c l h (p 0) (next e c w l (p 0)) inj all old free
      (fun b => nextStep e w x c l _ salt b old)
    rw [replaySlots,show rank (p 0)+(m+1) = rank (p 0)+1+m by omega]
    exact ih (Fin.tail p) _ _ _ (fun k => by rw [Fin.tail,clocked,Fin.val_succ]; omega) both.1 both.2

#print axioms advance
#print axioms replay
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
