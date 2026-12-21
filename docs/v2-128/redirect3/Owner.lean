import redirect3.Lists
import redirect3.Reduction

noncomputable section
namespace V2Model.Redirect3.Ideal
open FG.Capacity FG.Unlink Finset V2.Redirect2 V2.Campaign
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {A J K D U B P S : Type} [Fintype A] [Fintype J] [Fintype K] [Fintype D]
  [Fintype U] [Fintype B] [Fintype S] {h n r k : ℕ}

abbrev Test (D : Type) (h k : ℕ) := (Fin h → D) → (Fin k → Option D) → Prop

/-- In a slice we fix external coins but sample one permutation and all
secret key coordinates. The key slots do not enter the public algorithm. -/
def events (G : FG.Capacity.Game A J K D U B P) (port : Fin h → K) (a : Guess U P D k)
    (E : Test D h k) :=
  univ.filter fun z : Equiv.Perm A × B => ∃ v w, G.keys w = z.2 ∧ real G z.1 v w ∧
    E (w ∘ port) (a v (G.play v z.1))

def matchKey : Test D h k := fun x b => ∃ i j, b i = some (x j)

omit [Fintype J] in
theorem subset (G : FG.Capacity.Game A J K D U B P) (port : Fin h → K) (a : Guess U P D k) :
    events G port a matchKey ⊆ (misses (batch G port a))ᶜ := by
  intro z hz
  obtain ⟨v,w,e,p,yes⟩ := (mem_filter.mp hz).2
  apply mem_compl.mpr
  intro no
  obtain ⟨v',w',e',p',miss⟩ := (mem_filter.mp no).2
  obtain ⟨rfl,rfl⟩ := deterministic G p p' (e.trans e'.symm)
  exact miss yes

structure Coins (S : Type) [Fintype S] where
  weight : S → ℝ
  pos : ∀ s, 0 ≤ weight s
  total : ∑ s, weight s = 1

variable (coins : Coins S) (G : S → FG.Capacity.Game A J K D U B P)
    (port : Fin h → K) (a : S → Guess U P D k)
    (part : Key → D) (μ : PMF (Sample h n r)) (out : Sample h n r → Answers k)

/-- Equality of the projected laws is required in the ideal model.
The projection retains every key prefix and every candidate prefix jointly. -/
def Realises :=
  ∀ E : Test D h k, mass μ (fun z => E (part ∘ z.1)
    (fun i => (out z i).map (part ∘ keyPart))) =
    ∑ s, coins.weight s * chance (events (G s) port (a s) E)

theorem ownerBound [Nonempty A] [Nonempty B] [Nonempty D] (R : ℕ)
    (sz : Nat.card (K → D) * Nat.card U = Nat.card B * Nat.card (J → A))
    (ctrl : ∀ s, Controlled (G s) R)
    (law : Realises coins G port a part μ out) :
    mass μ (fun z => guessed z.1 (out z)) ≤ ((R+k*h : ℕ) : ℝ) / Fintype.card D := by
  have sub : mass μ (fun z => guessed z.1 (out z)) ≤
      mass μ (fun z => matchKey (part ∘ z.1) (fun i => (out z i).map (part ∘ keyPart))) := by
    apply V2.SimSound3.yes_pure_decide_le
    rintro z ⟨i,y,eq,j,same⟩
    exact ⟨i,j,by simp only [eq,Option.map_some,Function.comp_apply,same]⟩
  refine sub.trans ?_
  rw [law]
  refine (sum_le_sum (s := univ) fun s _ => mul_le_mul_of_nonneg_left
    (le_trans (b := chance ((misses (batch (G s) port (a s)))ᶜ)) ?_
      (listBound (G s) port (a s) R sz (ctrl s))) (coins.pos s)).trans_eq ?_
  · unfold chance
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset _ _ _)))
      (Nat.cast_nonneg _)
  · rw [← Finset.sum_mul,coins.total,one_mul]

#print axioms subset
#print axioms ownerBound
end V2Model.Redirect3.Ideal
