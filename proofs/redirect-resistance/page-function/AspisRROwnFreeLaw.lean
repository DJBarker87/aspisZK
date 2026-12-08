import AspisRROwnFreeInline

/-! Step (3): Finite-law mass equality between `ownRealLog` and `ctxRealLog` on `inlineFree`,
and generic bound transfer from `CtxCampaign` in `CtxInClass` to `OwnCampaign` in `OwnInClass`. -/

set_option autoImplicit false

noncomputable section

namespace AspisRROwnFree

open Classical
open HonestCall AspisRR.RealCoupling AspisRR.RealStatement AspisRR.BlitzEvent AspisRR.RustGame

section Law

variable {Secrets Public Witness W Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

theorem law_mass_congr_iff {T : Type} (law : HonestCall.Law T) (p q : T → Prop)
    (h : ∀ x, p x ↔ q x) :
    law.mass p = law.mass q := by
  unfold HonestCall.Law.mass
  congr 1
  apply List.map_congr_left
  intro z _
  by_cases hp : p z.1
  · simp [hp, (h z.1).mp hp]
  · simp [hp, show ¬ q z.1 from fun hq => hp ((h z.1).mpr hq)]

/-- For every finite law of draws, every verdict function, and every own-prover family,
the redirect mass of `C` equals the redirect mass of `inlineFree contextStep own C c 0`. -/
theorem own_redirect_mass_eq_ctx
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (c : Ctx) (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) :
    law.mass (fun d => RedirectContract P V (ownRealLog P contextStep pubOf verdict own c C d)) =
      law.mass (fun d => RedirectContract P V
        (ctxRealLog P contextStep pubOf verdict c (inlineFree contextStep own C c 0) d)) :=
  law_mass_congr_iff law _ _
    (redirectContract_ownRealLog_iff_ctxRealLog P V contextStep pubOf verdict own c C)

/-- Generic bound transfer (pointwise on the inlined campaign): any bound `B` on the
inlined `CtxCampaign` (using `CtxInClass b`) yields the same bound `B` for `C`. -/
theorem own_redirect_mass_le_of_inline_bound
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (b : HonestCall.Budget) (c : Ctx)
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (B : ℚ)
    (hC : OwnInClass own b C)
    (hB : CtxInClass b (inlineFree contextStep own C c 0) →
      law.mass (fun d => RedirectContract P V
        (ctxRealLog P contextStep pubOf verdict c (inlineFree contextStep own C c 0) d)) ≤ B) :
    law.mass (fun d => RedirectContract P V (ownRealLog P contextStep pubOf verdict own c C d)) ≤ B := by
  rw [own_redirect_mass_eq_ctx]
  exact hB (ctxInClass_inlineFree contextStep own b C c 0 hC)

/-- Generic bound transfer (over `CtxInClass b`): any bound `B : CtxCampaign → ℚ` valid
for every `CtxCampaign` in `CtxInClass b` yields `B (inlineFree contextStep own C c 0)`
for every `OwnCampaign` in `OwnInClass own b`. -/
theorem own_redirect_mass_le_of_ctxClass_bound
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (b : HonestCall.Budget) (c : Ctx)
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (B : CtxCampaign Public Request Publication Sub Q A Ctx → ℚ)
    (hC : OwnInClass own b C)
    (hB : ∀ C' : CtxCampaign Public Request Publication Sub Q A Ctx, CtxInClass b C' →
      law.mass (fun d => RedirectContract P V (ctxRealLog P contextStep pubOf verdict c C' d)) ≤ B C') :
    law.mass (fun d => RedirectContract P V (ownRealLog P contextStep pubOf verdict own c C d)) ≤
      B (inlineFree contextStep own C c 0) :=
  own_redirect_mass_le_of_inline_bound P V contextStep pubOf verdict own b c C law
    (B (inlineFree contextStep own C c 0)) hC (hB (inlineFree contextStep own C c 0))

end Law

#check @own_redirect_mass_eq_ctx
#check @own_redirect_mass_le_of_inline_bound
#check @own_redirect_mass_le_of_ctxClass_bound
#print axioms own_redirect_mass_eq_ctx
#print axioms own_redirect_mass_le_of_inline_bound
#print axioms own_redirect_mass_le_of_ctxClass_bound

end AspisRROwnFree
