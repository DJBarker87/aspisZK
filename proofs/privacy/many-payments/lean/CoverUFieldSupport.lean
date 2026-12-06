import CoverFieldSupport

/-! The ideal U projection has unconditional mask preimages once its public
rank gate passes. Unlike the full field record, this projection requires no
terminal degree, witness validity or helper-clear premise. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP.EarlyRows
open PTOP PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {F E A B Ch : Type} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
variable {n m nq : Nat}

/-- Translation preserves surjectivity of an additive source. -/
theorem affine_surjective {X Y : Type} [AddGroup X] [AddGroup Y]
    (f : X →+ Y) (onto : Function.Surjective f) (offset y : Y) :
    ∃ x, f x + offset = y := by
  obtain ⟨x,hx⟩ := onto (y-offset)
  exact ⟨x,by rw [hx,sub_add_cancel]⟩

/-- Affine surjectivity of the U source, for any typed witness offset. -/
theorem u_masks_realized (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (c : Public F E Ch n m nq) (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (T : Columns F n) (hT : T ∈ typedColumns base)
    (pass : specPassT pivot base aSource bSource c bTyped) (u : UT pivot base c) :
    ∃ b, sMT pivot base bSource c bTyped b + offsetT pivot base c T hT = u := by
  exact affine_surjective (sMT pivot base bSource c bTyped) pass.2.1
    (offsetT pivot base c T hT) u

/-- Every successful ideal U draw is attainable at ANY typed witness without
using validity at that draw's early helper challenges. A is unconstrained. -/
theorem fieldDraw_u_realized [Fintype F] [Fintype E] [Fintype A] [Fintype B]
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (T : Columns F n) (hT : T ∈ typedColumns base) (a : A)
    (seed : ↥(supportT pivot base terminal c)) (out : URecord F nq × V F E n m nq)
    (draw : ManySpend.PublicSampler.fieldDraw pivot base aSource bSource terminal bTyped c seed = some out) :
    ∃ b, (valueT pivot base aSource bSource terminal c bTyped T hT (a,b)).1.val = out.1 := by
  unfold ManySpend.PublicSampler.fieldDraw at draw
  split at draw
  · rename_i pass
    obtain ⟨b,hb⟩ := u_masks_realized pivot base aSource bSource c bTyped T hT pass seed.val.1
    refine ⟨b,?_⟩
    change (sMT pivot base bSource c bTyped b + offsetT pivot base c T hT).val = out.1
    rw [hb]
    exact congrArg Prod.fst (Option.some.inj draw)
  · cases draw

/-- The public rank gate and U image ignore the terminal challenge and eta.
Changing lambda/chi inside the challenge therefore preserves this gate. -/
theorem specPassT_challenge_invariant (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (c : Public F E Ch n m nq) (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (challenge : Ch) (eta : F) :
    specPassT pivot base aSource bSource {c with challenge := challenge,eta := eta} bTyped ↔
      specPassT pivot base aSource bSource c bTyped := Iff.rfl

end ManySpend.Cover
end
#print axioms ManySpend.Cover.u_masks_realized
#print axioms ManySpend.Cover.fieldDraw_u_realized
#print axioms ManySpend.Cover.specPassT_challenge_invariant

#print axioms ManySpend.Cover.affine_surjective
