import Priv.P13.Trace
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

theorem unequal {X Y : Type} (s : Finset Y) (g : X → Y) (n : ℕ) (x y : Fin n → X)
    (ne : outsideDraw s g n x ≠ outsideDraw s g n y) :
    ∃ j, x j ≠ y j ∧ ∀ k < j, g (x k) ∈ s := by
  induction n with
  | zero => exact False.elim (ne rfl)
  | succ n ih =>
    by_cases eq : x 0 = y 0
    · rw [outsideDraw,outsideDraw,← eq] at ne
      split at ne
      next h =>
        obtain ⟨j,b,c⟩ := ih _ _ ne
        refine ⟨j.succ,b,?_⟩
        intro k
        cases k using Fin.cases with
        | zero => exact fun _ => h
        | succ k => exact fun hk => c k (Fin.succ_lt_succ_iff.mp hk)
      · contradiction
    · exact ⟨0,eq,fun k h => False.elim (Fin.not_lt_zero k h)⟩

theorem found {X Y : Type} (s : Finset Y) (g : X → Y) (n : ℕ) (x : Fin n → X)
    (ok : outsideDraw s g n x ≠ none) : ∃ j, g (x j) ∉ s := by
  induction n with
  | zero => exact False.elim (ok rfl)
  | succ n ih =>
    rw [outsideDraw] at ok
    split at ok
    · obtain ⟨j,h⟩ := ih _ ok
      exact ⟨j.succ,h⟩
    · exact ⟨0,by assumption⟩

variable (e : Fin orderF ≃ F)
def aligned (x y : Prefix) :=
  ∀ k : Fin 245, k.val ≤ 220 → enabled e x k.val → openSlot e x k.val → x k = y k
def blockDraw (x : Prefix) (i : Fin 3) :=
  outsideDraw Record.excluded (reduce e) 16 ((challenges x).1.1 i)
def ready (x : Prefix) := ∀ i, blockDraw e x i ≠ none

theorem inOrder (x y : Prefix) (agree : aligned e x y) (i : Fin 3)
    (prev : ∀ j < i, blockDraw e x j ≠ none) : blockDraw e x i = blockDraw e y i := by
  by_contra bad
  obtain ⟨k,diff,stop⟩ := unequal _ _ _ _ _ bad
  have le : k ≤ (stops e x).outside i := by
    by_contra! lt
    exact stoppedEarly (trigger e x i) k lt (stop _ lt)
  apply diff
  apply agree (number (.inl (i,k))) (by simp only [number]; omega)
  · constructor
    · intro j h
      exact found _ _ _ _ (prev j (by simp only [number] at h; omega))
    · intro h; simp only [number] at h; omega
  · rw [openSlot,(squeezeSlots _ i k 0).1,if_pos (Fin.le_def.mp le)]
    exact nofun

theorem allBlocks (x y : Prefix) (agree : aligned e x y) (good : ready e x ∨ ready e y) :
    blockDraw e x = blockDraw e y := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply inOrder e x y agree
    intro j lt
    rcases good with a|a
    · exact a j
    · rw [ih j lt]; exact a j

theorem allReady (x : Prefix) (ok : circles e (challenges x).1.1 ≠ none) : ready e x := by
  unfold circles RO.triple at ok
  split at ok
  next good =>
    intro i
    unfold blockDraw
    rw [good.choose_spec i]; exact nofun
  · contradiction

theorem tripleMap {A B : Type} (g : A → Option B) (x : Fin 3 → A) :
    RO.triple g x = RO.triple id (g ∘ x) := by
  unfold RO.triple
  simp only [Function.comp_apply,id_eq]

theorem tripleCongr {A B : Type} (g : A → Option B) (x y : Fin 3 → A)
    (same : ∀ i, g (x i) = g (y i)) : RO.triple g x = RO.triple g y := by
  rw [tripleMap g x,tripleMap g y]
  exact congrArg (RO.triple id) (funext same)

attribute [local irreducible] outsideDraw challenges reduce
theorem sameCircle (x y : Prefix) (agree : aligned e x y) :
    circles e (challenges x).1.1 = circles e (challenges y).1.1 := by
  by_cases h : circles e (challenges x).1.1 ≠ none ∨ circles e (challenges y).1.1 ≠ none
  · have eq := allBlocks e x y agree (h.imp (allReady e x) (allReady e y))
    unfold circles
    apply tripleCongr
    intro i
    exact congrFun eq i
  · push Not at h
    exact h.1.trans h.2.symm
#print axioms unequal
#print axioms found
#print axioms inOrder
#print axioms allBlocks
#print axioms allReady
#print axioms tripleMap
#print axioms tripleCongr
#print axioms sameCircle
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
