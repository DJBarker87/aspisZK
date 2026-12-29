import B12UniformLaws
import Mathlib.Data.Fintype.CardEmbedding

noncomputable section
namespace V2.Coupling.NK.R3
open Sound.RO ZK3 ZK3.Honest ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical
set_option autoImplicit false

/-- Exclude the seed coordinates of all retained records, even for different statements. -/
def clearSeeds {J : Type} (old : Finset Digest) (s : J → Digest) : Prop :=
  Function.Injective s ∧ ∀ i, s i ∉ old

def birthday (h m : ℕ) : ℝ :=
  1 - ((radix - h).descFactorial m : ℝ) / (radix : ℝ)^m

variable (J : Type) [Fintype J] [DecidableEq J] (old : Finset Digest)

theorem safeCount :
    Fintype.card {s : J → Digest // clearSeeds old s} =
      (radix - old.card).descFactorial (Fintype.card J) := by
  let E : {s : J → Digest // clearSeeds old s} ≃ (J ↪ {d : Digest // d ∉ old}) :=
    { toFun := fun s =>
        ⟨fun j => ⟨s.val j,s.property.2 j⟩,fun _ _ h => s.property.1 (congrArg Subtype.val h)⟩
      invFun := fun f =>
        ⟨fun j => (f j).val,fun _ _ h => f.injective (Subtype.ext h),fun j => (f j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr E,Fintype.card_embedding_eq,
      Fintype.card_subtype_compl (fun d => d ∈ old)]
  simp [Digest]

theorem exactBirthday :
    chance (uniformOfFintype (J → Digest)) (fun s => ¬ clearSeeds old s) =
      birthday old.card (Fintype.card J) := by
  have pos : (0 : ℝ) < Fintype.card (J → Digest) := Nat.cast_pos.mpr Fintype.card_pos
  have le := Fintype.card_subtype_le (clearSeeds (J := J) old)
  rw [chance_uniform_eq,← Fintype.card_subtype,Fintype.card_subtype_compl,
    Nat.cast_sub le,sub_div,div_self pos.ne',safeCount,Fintype.card_fun]
  simp [birthday,Digest]

theorem masters (n : ℕ) :
    chance (uniformOfFintype (Fin n → Digest)) (fun s => ¬ Function.Injective s) =
      birthday 0 n := by
  have h := exactBirthday (Fin n) ∅
  rw [Finset.card_empty,Fintype.card_fin] at h
  have eq : (fun s : Fin n → Digest => ¬ Function.Injective s) =
      fun s => ¬ clearSeeds ∅ s := by
    funext s
    exact propext (not_congr ⟨fun hs => ⟨hs,fun i => Finset.notMem_empty _⟩,And.left⟩)
  rw [eq]
  exact h

/-- The continuations may be random and depend on the whole vector.
The only comparison needed here is agreement on clear vectors. -/
theorem addReservationCost {V : Type} (real plain : (J → Digest) → PMF V)
    (sim : PMF V) (δ : ℝ)
    (eq : ∀ s, clearSeeds old s → real s = plain s)
    (bound : Close ((uniformOfFintype (J → Digest)).bind plain) sim δ) :
    Close ((uniformOfFintype (J → Digest)).bind real) sim (δ + birthday old.card (Fintype.card J)) := by
  rw [add_comm,← exactBirthday]
  unfold chance
  refine Close.trans ?_ bound
  apply mixture
  intro s
  by_cases h : clearSeeds old s
  · simp only [h,not_true_eq_false,ite_false,eq s h]
    exact Close.same _
  · simp only [h,not_false_eq_true,ite_true]
    exact Close.one _ _

#print axioms safeCount
#print axioms exactBirthday
#print axioms masters
#print axioms addReservationCost
end V2.Coupling.NK.R3
