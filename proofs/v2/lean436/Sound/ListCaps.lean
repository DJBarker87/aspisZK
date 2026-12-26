import Sound.Johnson
import Sound.Opening

open Finset Polynomial
open scoped Classical
noncomputable section
namespace V2.Sound

/-- The list bound is independent of the curve degree and of the
correlated-agreement hypothesis. -/
inductive Parameters : ℕ → ℕ → ℕ → ℕ → Prop where
  | circle : Parameters 8388608 1024 101951 469
  | first : Parameters 2097152 255 25488 460
  | second : Parameters 524288 63 6372 436

theorem floors {n d T L : ℕ} (h : Parameters n d T L) :
    d ≤ T ∧ n*d < T^2 ∧ n*(T-d)/(T^2-n*d) = L := by
  cases h <;> simp only [sq] <;> omega

variable {I J K : Type} [Fintype I] [Field K] {n d T L : ℕ}

theorem caps (h : Parameters n d T L) (len : Fintype.card I = n)
    (x : I → K) (inj : Function.Injective x) (W : I → J → K) :
    ∃ s : Finset (J → K[X]), ↑s = matching x W d T ∧ s.card ≤ L := by
  subst n
  obtain ⟨hd,strict,eq⟩ := floors h
  rw [← eq]
  exact full_list x inj W hd strict

/-- All thirty columns must agree on the same set. -/
theorem circle_candidates (x : Circle → K) (inj : Function.Injective x)
    (W : Circle → Fin 30 → K) :
    ∃ t : Candidates K, ↑t.list = matching x W 1024 101951 := by
  have len : Fintype.card Circle = 8388608 := by
    simp only [Circle, Line₁, Line₂, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨s,eq,cap⟩ := caps Parameters.circle len x inj W
  have deg (u) (hu : u ∈ s) := (show u ∈ matching x W 1024 101951 from eq ▸
    (show u ∈ (↑s : Set _) from hu)).1
  exact ⟨⟨s,cap,deg⟩,eq⟩

#print axioms floors
#print axioms caps
#print axioms circle_candidates
end V2.Sound
