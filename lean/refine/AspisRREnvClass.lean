import AspisRREnvCore
import CampaignBound

/-! Implication from the soundness-lane structural campaign class (`AspisRREnv.InClass` /
`AspisRREnv.CampBounded`) to the privacy-lane syntactic bound (`ManySpend.CampaignBound.CBounded`).
Confirms both sides use the same `HonestCall.Campaign` constant. -/

set_option autoImplicit false
noncomputable section

namespace AspisRREnv

open Classical
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.CampaignBound

theorem progReadsBounded_queries {Q A R : Type} :
    ∀ (code : Program Q A R) (q : Nat),
      ProgReadsBounded q code → ∀ H : Q → A, queries H code ≤ q
  | .done _, q, _, H => by
    simp only [queries]
    exact Nat.zero_le q
  | .ask q0 next, 0, h, _ => False.elim h
  | .ask q0 next, q + 1, h, H => by
    simp only [ProgReadsBounded] at h
    simp only [queries]
    have hle := progReadsBounded_queries (next (H q0)) q (h (H q0)) H
    omega

theorem campBounded_cBounded
    {Public Witness Request Publication Q A Ctx : Type}
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (q k n : Nat),
      CampBounded q k n C →
      CBounded C q k n 0 := by
  induction C with
  | stop _ =>
    intro _ _ _ _
    trivial
  | ask _ next ih =>
    intro q k n h
    cases q with
    | zero => exact False.elim h
    | succ q =>
      simp only [CampBounded] at h
      simp only [CBounded]
      exact ⟨Nat.succ_pos q, fun a => ih a q k n (h a)⟩
  | call _ _ next ih =>
    intro q k n h
    cases n with
    | zero => exact False.elim h
    | succ n =>
      simp only [CampBounded] at h
      simp only [CBounded]
      exact ⟨Nat.succ_pos n, fun x => ih x q k n (h x)⟩
  | prove _ _ _ _ =>
    intro _ _ _ h
    exact False.elim h
  | submit code next ih =>
    intro q k n h
    cases k with
    | zero => exact False.elim h
    | succ k =>
      simp only [CampBounded] at h
      obtain ⟨q1, q2, hq12, hcode, hnext⟩ := h
      simp only [CBounded]
      refine ⟨Nat.succ_pos k, q1, by omega, progReadsBounded_queries code q1 hcode, fun v => ?_⟩
      exact cbounded_mono (next v) q2 k n 0 (q - q1) k n 0
        (ih v q2 k n (hnext v)) (by omega) (le_refl k) (le_refl n) (le_refl 0)
  | advance _ next ih =>
    intro q k n h
    simp only [CampBounded] at h
    simp only [CBounded]
    exact ih q k n h

theorem inClass_cBounded
    {Public Witness Request Publication Q A Ctx : Type}
    (b : HonestCall.Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hC : InClass b C) :
    CBounded C b.work b.submissions b.calls 0 :=
  campBounded_cBounded C b.work b.submissions b.calls hC

end AspisRREnv

#check @AspisRREnv.progReadsBounded_queries
#check @AspisRREnv.campBounded_cBounded
#check @AspisRREnv.inClass_cBounded
#print axioms AspisRREnv.progReadsBounded_queries
#print axioms AspisRREnv.campBounded_cBounded
#print axioms AspisRREnv.inClass_cBounded
