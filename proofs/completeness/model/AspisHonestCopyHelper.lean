import AspisHonestPlacedClosure

/-! W1, part 1: the copy family at the run's own challenges (lam, chi), not chi = 0.

The Rust prover builds helper column 26 after lam and chi
(`pair_forest_semantic_oracle.rs` `build_pool_v1_pair_forest_copy_helper_v1`, the LogUp helper):
on a copy-active row it is the producer fractions minus the consumer fractions of that row's two
slots, `pw0/(chi-p0) + pw1/(chi-p1) - cw0/(chi-c0) - cw1/(chi-c1)`; on inactive rows it is the
hiding padding (`h1_padding`, `apply_pool_v1_pair_forest_mask_material_v1`). `withHelper` writes
exactly that column and leaves every other cell unchanged.

The only premise is that chi is off the row poles (`OffPole`): every slot value of every active row
differs from chi. When it fails the native `no_pole` check refuses the attempt (`Rejected`, a retry),
so this is the pole term of the completeness refusal event, not an assumption about honest data.
No family other than the copy family reads column 26 (`rowOpenings` reads columns 0..15). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCopyHelper
open R0P
variable {K : Type} [Field K]
attribute [local instance] Classical.propDecidable

/-- The LogUp helper value of row `b`. -/
def rowHelper (pub : Public K) (lam chi : K) (A : Trace K) (b : Fin 1024) : K :=
  copyRowWeights pub b CopyLink.producer 0 / (chi - copyRowValues A lam b CopyLink.producer 0) +
  copyRowWeights pub b CopyLink.producer 1 / (chi - copyRowValues A lam b CopyLink.producer 1) -
  copyRowWeights pub b CopyLink.consumer 0 / (chi - copyRowValues A lam b CopyLink.consumer 0) -
  copyRowWeights pub b CopyLink.consumer 1 / (chi - copyRowValues A lam b CopyLink.consumer 1)

/-- Column 26: the helper on active rows, the padding on inactive rows. -/
def withHelper (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K) : Trace K :=
  fun c b => if c.val = 26 then (if CopyActiveRow b then rowHelper pub lam chi A b else pad b)
    else A c b

/-- chi differs from every slot value of every copy-active row. -/
def OffPole (lam chi : K) (A : Trace K) : Prop :=
  ∀ b, CopyActiveRow b → ∀ s : Fin 2,
    chi ≠ copyRowValues A lam b CopyLink.producer s ∧ chi ≠ copyRowValues A lam b CopyLink.consumer s

theorem withHelper_low (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (c : Fin 29) (b : Fin 1024) (hc : c.val ≠ 26) : withHelper pub lam chi pad A c b = A c b := by
  simp only [withHelper, if_neg hc]

theorem rowOpenings_withHelper (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (b : Fin 1024) : rowOpenings (withHelper pub lam chi pad A) b = rowOpenings A b := by
  unfold rowOpenings
  congr 1 <;> funext c <;> apply withHelper_low <;> simp <;> omega

/-- Every non-copy family is unchanged by the helper column. -/
theorem holds_withHelper (f : Family K) (pub : Public K) (lam chi : K) (pad : Fin 1024 → K)
    (A : Trace K) : Holds f pub (withHelper pub lam chi pad A) ↔ Holds f pub A := by
  unfold Holds
  simp only [rowOpenings_withHelper]

theorem endpoint_withHelper (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (tag : Nat) (e : CopyEndpoint) :
    copyEndpointTuple (withHelper pub lam chi pad A) tag e = copyEndpointTuple A tag e := by
  unfold copyEndpointTuple
  congr 2
  funext c
  apply withHelper_low
  simp only [Fin.coe_castLE]
  omega

theorem rowValues_withHelper (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (b : Fin 1024) (ep : CopyLink → CopyEndpoint) (s : Fin 2) :
    copyRowValues (withHelper pub lam chi pad A) lam b ep s = copyRowValues A lam b ep s := by
  unfold copyRowValues
  simp only [endpoint_withHelper]

theorem balance_withHelper (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K) :
    CopyLinkBalance pub (withHelper pub lam chi pad A) ↔ CopyLinkBalance pub A := by
  unfold CopyLinkBalance copyProducerTuple copyConsumerTuple
  simp only [endpoint_withHelper]

/-- The copy family holds at the run's own lam and chi, for every trace, off the row poles. -/
theorem copy_holds_helper (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hpole : OffPole lam chi A) : CHolds copyFamily pub lam chi (withHelper pub lam chi pad A) := by
  rw [copy_holds_iff]
  intro b hb
  right
  simp only [rowValues_withHelper]
  have h26 : withHelper pub lam chi pad A 26 b = rowHelper pub lam chi A b := by
    simp only [withHelper, Fin.isValue, if_pos hb]
    rfl
  rw [h26]
  obtain ⟨hp0, hc0⟩ := hpole b hb 0
  obtain ⟨hp1, hc1⟩ := hpole b hb 1
  have dp0 : chi - copyRowValues A lam b CopyLink.producer 0 ≠ 0 := sub_ne_zero.mpr hp0
  have dp1 : chi - copyRowValues A lam b CopyLink.producer 1 ≠ 0 := sub_ne_zero.mpr hp1
  have dc0 : chi - copyRowValues A lam b CopyLink.consumer 0 ≠ 0 := sub_ne_zero.mpr hc0
  have dc1 : chi - copyRowValues A lam b CopyLink.consumer 1 ≠ 0 := sub_ne_zero.mpr hc1
  unfold rowHelper
  field_simp
  ring

/-- With the muted copy residual, `withHelper` satisfies `CHolds copyFamily` unconditionally
for EVERY `(lam, chi)` (including poles, where `0⁻¹ = 0` in `Field` matches the total helper
and `copyDenomProd = 0` mutes the row). -/
theorem copy_holds_helper_unconditional (pub : Public K) (lam chi : K) (pad : Fin 1024 → K)
    (A : Trace K) : CHolds copyFamily pub lam chi (withHelper pub lam chi pad A) := by
  rw [copy_holds_iff]
  intro b hb
  by_cases hden : copyDenomProd (copyRowsAt pub lam (withHelper pub lam chi pad A) b) chi = 0
  · exact Or.inl hden
  · right
    simp only [copyDenomProd, copyRowsAt, rowValues_withHelper] at hden ⊢
    have h26 : withHelper pub lam chi pad A 26 b = rowHelper pub lam chi A b := by
      simp only [withHelper, Fin.isValue, if_pos hb]
      rfl
    rw [h26]
    have dp0 : chi - copyRowValues A lam b CopyLink.producer 0 ≠ 0 :=
      fun h => hden (by simp [h])
    have dp1 : chi - copyRowValues A lam b CopyLink.producer 1 ≠ 0 :=
      fun h => hden (by simp [h])
    have dc0 : chi - copyRowValues A lam b CopyLink.consumer 0 ≠ 0 :=
      fun h => hden (by simp [h])
    have dc1 : chi - copyRowValues A lam b CopyLink.consumer 1 ≠ 0 :=
      fun h => hden (by simp [h])
    unfold rowHelper
    field_simp
    ring

#print axioms copy_holds_helper
#print axioms holds_withHelper
#print axioms balance_withHelper
end AspisRefine.HonestCopyHelper
