import AspisSemBRecipientStep
import R0P.Digest
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase

private def semBPack (v : Fin 4 → QM31Exact) : QM31Exact :=
  R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU v

theorem semB_pack_add (v w : Fin 4 → QM31Exact) :
    semBPack (fun k => v k+w k)=semBPack v+semBPack w := by
  unfold semBPack R0P.poseidonPackingFormula
  ring

theorem semB_pack_scale (a : QM31Exact) (v : Fin 4 → QM31Exact) :
    semBPack (fun k => a*v k)=a*semBPack v := by
  unfold semBPack R0P.poseidonPackingFormula
  ring

theorem semB_pack_sum {α : Type} (xs : List α) (f : α → Fin 4 → QM31Exact) :
    semBPack (fun k => (xs.map (fun x => f x k)).sum)=
      (xs.map (fun x => semBPack (f x))).sum := by
  induction xs with
  | nil => simp [semBPack,R0P.poseidonPackingFormula]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [semB_pack_add,ih]

/-- Packing the unchanged ordered public-digest model is the sum of packed
call residuals. No native computation is asserted by this model theorem. -/
theorem semB_public_digest_pack_sum (pub : R0P.Public QM31Exact)
    (o : R0P.Openings QM31Exact) (s : R0P.CopySelectors QM31Exact) (j : Fin 2) :
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k : Fin 4 => R0P.publicDigestLanes pub o (R0P.copySelectorRow s)
          ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩)=
      ((R0P.digestKeys pub).map (fun key =>
        R0P.copySelectorRow s (R0P.digestRow pub key) *
          R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
            (fun k : Fin 4 =>
              o.z ⟨(R0P.digestStart pub key).val+(4*j.val+k.val),
                by have := (R0P.digestStart pub key).isLt; have := j.isLt; have := k.isLt; omega⟩-
              R0P.digestTarget pub key ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩))).sum := by
  simp only [R0P.publicDigestLanes,R0P.digest_fold_eq,zero_add]
  change semBPack (fun k => _)=_
  rw [semB_pack_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key hk
  exact semB_pack_scale _ _

#print axioms semB_pack_add
#print axioms semB_pack_scale
#print axioms semB_pack_sum
#print axioms semB_public_digest_pack_sum
end AspisRefine.Semantic
