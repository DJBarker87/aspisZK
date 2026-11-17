import AspisRRCampaignAccounting

/-! Finite GLOBAL envelopes. Their inclusion/law for the adaptive simulator
is a source/probability join, not supplied by these counting results. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.GlobalCharge
open AspisRR.CampaignAccounting AspisV8R19.DuplexFrames

/-- At most one exceptional label value per query/target pair. The same
preimage event is charged globally, independently of candidate enumeration. -/
def hitEnvelope {Label : Type} [DecidableEq Label] (Q L : Nat)
    (hit : Fin L → Fin Q → Label) : Finset Label :=
  Finset.univ.biUnion fun i => Finset.univ.image (hit i)

theorem global_hit_card {Label : Type} [DecidableEq Label] (Q L : Nat)
    (hit : Fin L → Fin Q → Label) :
    (hitEnvelope Q L hit).card ≤ L * Q := by
  calc
    _ ≤ ∑ i : Fin L, (Finset.univ.image (hit i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin L, Q := Finset.sum_le_sum (fun i _ =>
      Finset.card_image_le.trans (by simp))
    _ = _ := by simp

theorem global_hit_fraction {Label : Type} [DecidableEq Label] [Fintype Label]
    (Q L : Nat) (hit : Fin L → Fin Q → Label) :
    ((hitEnvelope Q L hit).card : ℚ) / Fintype.card Label ≤
      (Q : ℚ) * L / Fintype.card Label := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := global_hit_card Q L hit
  exact_mod_cast (by simpa [Nat.mul_comm] using h)

/-- Three full 2^18-leaf forests for the published attempt. Internal rejected
attempts need the separate factor eight unless their contribution is erased. -/
def leafLabelsPerAttempt : Nat := 3 * 262144

theorem including_final_le_Q_H {Candidate : Type} [DecidableEq Candidate]
    (decode : Bytes → Option Candidate) (queries : List Bytes) (final : Candidate)
    (Q_H : Nat) (hq : queries.length ≤ Q_H) :
    (insert final (tested decode queries)).card ≤ Q_H + 1 :=
  (including_final_le decode queries final).trans (Nat.add_le_add_right hq 1)

/-- Coverage is summed over candidates; the global preimage and collision
charges appear once. This is arithmetic, not a game-event inclusion. -/
theorem coverage_plus_global (Q_H : Nat) (T : Nat) (coverage preimage collision : ℚ)
    (ht : T ≤ Q_H + 1) (hc : 0 ≤ coverage) :
    (T : ℚ) * coverage + preimage + collision ≤
      ((Q_H : ℚ) + 1) * coverage + preimage + collision := by
  have h : (T : ℚ) ≤ (Q_H : ℚ) + 1 := by exact_mod_cast ht
  have hm := mul_le_mul_of_nonneg_right h hc
  linarith only [hm]

#check @global_hit_card
#print axioms global_hit_card
#check @global_hit_fraction
#print axioms global_hit_fraction
#check @including_final_le_Q_H
#print axioms including_final_le_Q_H
#check @coverage_plus_global
#print axioms coverage_plus_global
end AspisRR.GlobalCharge
end
