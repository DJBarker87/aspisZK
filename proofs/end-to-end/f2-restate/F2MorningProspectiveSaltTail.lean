import F2MorningProspectiveSaltLaw

/-! Exact exhaustion tail for a fresh proposal law. An actual fixed-hash
accepting salt gives a weak quantitative bound without a new ROM premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open scoped BigOperators
open Classical HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.T1AssemblyPivot (indicator)
open AspisE2E.WitnessHardnessN1 (Key p8)
open AspisE2E.F2WitnessIdeal (card_key_q)
open AspisRR.RealHidden (mass_zero mass_nonneg)
open AspisRefine.HonestWallet (SentinelSalt)
open AspisV8R15.ExactTowerBase (M31Exact)

attribute [local irreducible] Finset.univ

theorem prospectiveSalt_exhausted_mass (candidates : Law (Option Key))
    (commit : Key → Key) (n : Nat) :
    (tapeLaw candidates n).mass
        (fun tape => (firstSaltCandidate commit (List.ofFn tape)).1 = .exhausted) =
      ((push candidates (saltTerminalProposal commit)).mass (fun r => r = none)) ^ n := by
  rw [prospectiveSalt_output_mass candidates commit n (fun r => r = .exhausted)]
  have hz : (push candidates (saltTerminalProposal commit)).mass
      (terminalEvent (fun r => r = .exhausted)) = 0 := by
    rw [mass_push]
    apply mass_zero
    intro x hx
    cases x with
    | none => cases hx
    | some s =>
      by_cases hs : (commit s) 7 = 0 <;> simp [saltTerminalProposal, terminalEvent, hs] at hx
  rw [hz]
  simp [indicator]

private theorem uniformKey_point_mass (w : Key) :
    (uniformLaw Key).mass (fun s => s = w) = 1 / p8 := by
  rw [uniformLaw_mass_card, card_key_q]
  have he : (Finset.univ.filter fun s : Key => s = w) = {w} := by
    ext s
    simp
  have hc : (Finset.univ.filter fun s : Key => s = w).card = 1 := by
    rw [he, Finset.card_singleton]
  congr 1
  have hc' : ((Finset.univ.filter fun s : Key => s = w).card : ℚ) = 1 := by exact_mod_cast hc
  convert hc' using 1
  apply congrArg (fun f : Finset Key => (f.card : ℚ))
  ext s
  simp

private theorem uniformKey_reject_le_of_accepting (commit : Key → Key) (s : Key)
    (hAccept : (commit s) 7 ≠ 0) :
    (uniformLaw Key).mass (fun t => (commit t) 7 = 0) ≤ 1 - 1 / p8 := by
  have hmono : (uniformLaw Key).mass (fun t => (commit t) 7 = 0) ≤
      (uniformLaw Key).mass (fun t => t ≠ s) :=
    AspisRR.RealDelivered.mass_mono_support _ _ _ (fun t _ ht he => hAccept (he ▸ ht))
  have hsplit :
      (uniformLaw Key).mass (fun t => t = s) + (uniformLaw Key).mass (fun t => t ≠ s) = 1 := by
    simp only [mass_expectation, ← expectation_add]
    have h : (fun t : Key => indicator (t = s) + indicator (t ≠ s)) = fun _ => 1 := by
      funext t
      by_cases hEq : t = s <;> simp [indicator, hEq]
    rw [h, expectation_const]
  rw [uniformKey_point_mass s] at hsplit
  linarith

/-- For a fixed owner, value and asset with one confirmed accepting salt,
fresh uniform candidates give the stated exhaustion-tail bound. This
adds no assumption on the fixed hash beyond that accepting witness. -/
theorem fixedHash_salt_exhausted_tail (owner : Key) (value asset : M31Exact) (n : Nat)
    (hSalt : SentinelSalt owner value asset) :
    (tapeLaw (push (uniformLaw Key) some) n).mass
      (fun tape => (firstSaltCandidate (R0P.noteCommitment owner value asset) (List.ofFn tape)).1 =
        .exhausted) ≤ (1 - 1 / p8) ^ n := by
  obtain ⟨s, hs⟩ := hSalt
  rw [prospectiveSalt_exhausted_mass, mass_push, mass_push]
  have he : (fun t : Key => saltTerminalProposal (R0P.noteCommitment owner value asset) (some t) = none) =
      (fun t => R0P.noteCommitment owner value asset t 7 = 0) := by
    funext t
    apply propext
    unfold saltTerminalProposal
    split <;> simp_all
  rw [he]
  exact pow_le_pow_left₀ (mass_nonneg _ _) (uniformKey_reject_le_of_accepting _ _ hs) _

#print axioms prospectiveSalt_exhausted_mass
#print axioms fixedHash_salt_exhausted_tail
end AspisE2E.F2Morning
