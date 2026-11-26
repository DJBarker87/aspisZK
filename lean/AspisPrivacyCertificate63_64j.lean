import AspisPrivacyCertificate63_64h
import AspisPrivacyCertificate63_64i

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate39P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 Finset.univ

/-- The whole-call classification retains a consumed tape or coin witness.
Discarded cells are replaced by a window-avoiding State; the exact simulator
is unchanged. ADDED guard_added and c2width_added are input-validity premises. -/
theorem consumedOperandCover64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128) :
    ConsumedOperandCover64 s0 store publish0 := by
  intro x u a hidden_added
  obtain ⟨z, avoid⟩ := window_avoid64 s0.publicInput.pubBytes.length a
  let v := eraseUnused64 s0 store publish0 x u z
  have same : sim62 s0 store publish0 (sharedHash62 s0 store x) v =
      sim62 s0 store publish0 (sharedHash62 s0 store x) u := sim_eraseUnused64 s0 store publish0 x u z
  have hidden_v : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v) a := by
    rw [same]
    exact hidden_added
  obtain ⟨j, _, member⟩ := wholeCallCover62 s0 store publish0 guard_added c2width_added outputReads62
    (sharedHash62 s0 store x) v a hidden_v.1 hidden_v.2.1 (by
      have ho := hidden_v.2.2
      cases hr : (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 with
      | none => trivial
      | some o => simp only [hr] at ho ⊢; exact ho)
  cases j with
  | inl i =>
    by_cases consumed : tapeConsumed64 s0 store publish0 x u i.val
    · refine ⟨.inl i, consumed, ?_⟩
      simpa only [v, eraseUnused64, if_pos consumed] using member
    · exact False.elim (avoid (by simpa only [v,eraseUnused64,if_neg consumed,windows57] using member))
  | inr cn =>
    refine ⟨.inr cn, trivial, ?_⟩
    exact member

/-- SelectedCoverRemaining62 at the consumption-filtered candidate, with no
new code-construction premise. Stability and output/path blindness are separate. -/
theorem selectedCover_consumed64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128) :
    SelectedCoverRemaining62 s0 store publish0 (consumedInventory64 s0 store publish0) :=
  (selectedCover_consumed_iff64 s0 store publish0).mpr
    (consumedOperandCover64 s0 store publish0 guard_added c2width_added)

#print axioms consumedOperandCover64
#print axioms selectedCover_consumed64
end PTOP.AspisPrivacyCertificate62
