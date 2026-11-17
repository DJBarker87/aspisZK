import AspisSemanticFinishMasked
import AspisSemanticBeginValues
import R3SemanticRemainingJoins
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisR1
open AspisRefine.SemanticTranscript
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] R0P.Mask.terminalZ R0P.Mask.maskClaimsR0
  semanticPublic arrayAt absQM31
/-- Representation-only replacement of the terminal inputs by the reader's
own public, challenges and matching data. -/
theorem masked_terminal_reader
    (sp : SemanticPublic) (sem : aspis_r1_cost_probe.r1_semantic.Verified Unit)
    (view : LiteralOpeningView.View)
    (decoded : R0P.Public SemanticPublicWire.M31) (data : MatchingSupport.Data AspisWideTower.WideExact)
    (epub : SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=SpendDataMap.mapPublic ExactBaseProjection.embed decoded)
    (cv : ∀ j : Fin 15, maskEmbed (absQM31 (beginChallengeAt sem.challenges j))=
      (view.semantic.map Prod.snd).getD j.val 0)
    (claims : ∀ (r : Fin 3) (l : Fin 29), maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) l))=data.Y ⟨r.val,by have := r.isLt; omega⟩ l)
    (extra : ∀ l : Fin 29, maskEmbed (absQM31 (arrayAt sem.extra l))=data.Y 3 l)
    (ea : ∀ j : Fin 10, maskEmbed (absQM31 (arrayAt sem.alpha j))=(view.semantic.map Prod.snd).getD (15+j.val) 0) :
R0P.Mask.terminalZ (R0P.Mask.maskClaimsR0 AspisR1.ConcretePackBasis.basis)
          (AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp))
          (maskEmbed (absQM31 sem.challenges.lambda)) (maskEmbed (absQM31 sem.challenges.chi))
          (maskEmbed (absQM31 sem.challenges.theta)) (maskEmbed (absQM31 sem.challenges.mu)) (maskEmbed (absQM31 sem.challenges.eta))
          (fun j => maskEmbed (absQM31 (arrayAt sem.challenges.zc j))) AspisR1.ConcretePackBasis.basis
          (fun r j => maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.extra j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.alpha j)))=R3SemanticRemainingJoins.terminal decoded view data := by
  have el : maskEmbed (absQM31 sem.challenges.lambda)=(view.semantic.map Prod.snd).getD 0 0 := by
    simpa only [beginChallengeAt,ite_true] using (cv ⟨0,by decide⟩)
  have ech : maskEmbed (absQM31 sem.challenges.chi)=(view.semantic.map Prod.snd).getD 1 0 := by
    simpa [beginChallengeAt] using (cv ⟨1,by decide⟩)
  have eth : maskEmbed (absQM31 sem.challenges.theta)=(view.semantic.map Prod.snd).getD 2 0 := by
    simpa [beginChallengeAt] using (cv ⟨2,by decide⟩)
  have emu : maskEmbed (absQM31 sem.challenges.mu)=(view.semantic.map Prod.snd).getD 13 0 := by
    simpa [beginChallengeAt] using (cv ⟨13,by decide⟩)
  have eeta : maskEmbed (absQM31 sem.challenges.eta)=(view.semantic.map Prod.snd).getD 14 0 := by
    simpa [beginChallengeAt] using (cv ⟨14,by decide⟩)
  have ezc (j : Fin 10) : maskEmbed (absQM31 (arrayAt sem.challenges.zc j))=
      (view.semantic.map Prod.snd).getD (3+j.val) 0 := by
    have hj := j.isLt
    simpa [beginChallengeAt,show 3+j.val≠0 by omega,show 3+j.val≠1 by omega,
      show 3+j.val≠2 by omega,show 3+j.val<13 by omega] using (cv ⟨3+j.val,by omega⟩)
  rw [epub,el,ech,eth,emu,eeta]
  unfold R3SemanticRemainingJoins.terminal
  simp_rw [ezc,claims,extra,ea]
  rfl
#print axioms masked_terminal_reader
end AspisRefine.Semantic
end
