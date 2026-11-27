import AspisSemanticSumcheckRecord
import AspisDigCausalRecords
import AspisSemanticSumcheckRounds
import R3SemanticEquationCore
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- Successive writes to coordinates 0..9 leave each earlier coordinate
unchanged. This is an array fact, with no arithmetic or model equation premise. -/
theorem ten_updates_final
    (arrays : Fin 11 → Array aspis_core.field.QM31 10#usize)
    (h : ∀ j : Fin 10, ∃ q, Array.update (arrays j.castSucc)
      (Usize.ofNat j.val (by have := j.isLt; scalar_tac)) q=.ok (arrays j.succ)) :
    ∀ j : Fin 10, arrayAt (arrays j.succ) j=arrayAt (arrays 10) j := by
  classical
  intro j
  obtain ⟨q,hq⟩ := h j
  obtain ⟨next,hn,en⟩ := state_array_update (arrays j.castSucc)
    (Usize.ofNat j.val (by have := j.isLt; scalar_tac)) q (by have := j.isLt; scalar_tac)
  have eqn : next=arrays j.succ := Result.ok_injective (hn.symm.trans hq)
  rw [eqn] at en
  have start : arrayAt (arrays j.succ) j=q := by rw [en]; simp
  have keep : ∀ k (hk : k ≤ 10), j.val<k → arrayAt (arrays ⟨k,by omega⟩) j=q := by
    intro k
    induction k with
    | zero => intro hk hj; omega
    | succ k ih =>
      intro hk hj
      let i : Fin 10 := ⟨k,by omega⟩
      obtain ⟨v,hv⟩ := h i
      obtain ⟨next,hn,en⟩ := state_array_update (arrays i.castSucc)
        (Usize.ofNat i.val (by have := i.isLt; scalar_tac)) v (by have := i.isLt; scalar_tac)
      have eqn : next=arrays i.succ := Result.ok_injective (hn.symm.trans hv)
      rw [eqn] at en
      by_cases he : j.val=k
      · have eji : j=i := Fin.ext he
        change arrayAt (arrays i.succ) j=q
        rw [← eji]
        exact start
      · have hl : j.val<k := by omega
        change arrayAt (arrays i.succ) j=q
        rw [en]
        simp only [UScalar.ofNat,UScalar.ofNatCore_val_eq,show j.val ≠ i.val from he,ite_false]
        exact ih (by omega) hl
  exact start.trans (keep 10 (by omega) j.isLt).symm

#print axioms ten_updates_final
end AspisRefine.Semantic

namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Semantic

/-- All ten equations on the unchanged strict reader polynomials. The initial
claim is the actual native row-14 decode/read; the terminal here is the actual
returned running value, still to be joined to the masked model terminal. -/
theorem semantic_rounds_strict_equations (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (xs : Fin 10 → SemanticCoefficientCodec.Coefficients)
    (hread : ∀ j : Fin 10, SemanticRecordCodec.decode ⟨15+j.val,by have := j.isLt; omega⟩
      (codecModelBytes (recordAt p (byteRow (15+j.val))))=
      some ⟨.polynomial (xs j),by simp only [SemanticRecordCodec.validRow]; omega⟩)
    (h : r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,alpha,out))) :
    ∃ vr init claim,
      r1_wire.Prefix.validated_record p 14#u8=.ok (.Ok vr) ∧
      r1_wire.ValidatedRecord.decode_k 1#usize vr 0#usize=.ok (.Ok init) ∧
      Array.index_usize init 0#usize=.ok claim ∧ CanonQM31 claim ∧ CanonQM31 running ∧
      (∀ j, CanonQM31 (arrayAt alpha j)) ∧
      R3SemanticEquationCore.Equations (maskEmbed (absQM31 claim)) (maskEmbed (absQM31 running))
        (fun j => maskEmbed (absQM31 (arrayAt alpha j)))
        (fun j => SemanticCoefficientCodec.polynomial (xs j)) := by
  obtain ⟨vr,init,rs,arrays,states,hvr,hinit,hstart,az,tz,rend,aend,tend,calls⟩ :=
    semantic_rounds_arithmetic_source H p t out running alpha h
  have updates : ∀ j : Fin 10, ∃ q, Array.update (arrays j.castSucc)
      (Usize.ofNat j.val (by have := j.isLt; scalar_tac)) q=.ok (arrays j.succ) := by
    intro j
    obtain ⟨_,_,q,_,_,_,_,hu,_⟩ := semantic_round_arithmetic_source H p
      (states j.castSucc) (states j.succ) (arrays j.castSucc) (arrays j.succ)
      (rs j.castSucc) (rs j.succ) _ (calls j)
    exact ⟨q,hu⟩
  have align := ten_updates_final arrays updates
  have step (j : Fin 10) :
      CanonQM31 (rs j.castSucc) ∧ CanonQM31 (rs j.succ) ∧
      CanonQM31 (arrayAt alpha j) ∧
      (SemanticCoefficientCodec.polynomial (xs j)).eval 0+
        (SemanticCoefficientCodec.polynomial (xs j)).eval 1=maskEmbed (absQM31 (rs j.castSucc)) ∧
      (SemanticCoefficientCodec.polynomial (xs j)).eval (maskEmbed (absQM31 (arrayAt alpha j)))=
        maskEmbed (absQM31 (rs j.succ)) := by
    let round := Usize.ofNat j.val (by have := j.isLt; scalar_tac)
    have hr : round.val<10 := by simpa only [round,UScalar.ofNat,UScalar.ofNatCore_val_eq] using j.isLt
    have roweq : U8.wrapping_add 15#u8 (UScalar.cast .U8 round)=byteRow (15+j.val) := by
      apply UScalar.val_eq_imp
      rw [semantic_round_row round hr]
      simp only [round,UScalar.ofNat,UScalar.ofNatCore_val_eq,byteRow]
      rw [Nat.mod_eq_of_lt (by have := j.isLt; omega : 15+j.val<256)]
    have hd : SemanticRecordCodec.decode ⟨15+round.val,by scalar_tac⟩
        (codecModelBytes (recordAt p (U8.wrapping_add 15#u8 (UScalar.cast .U8 round))))=
        some ⟨.polynomial (xs j),by simp only [SemanticRecordCodec.validRow]; omega⟩ := by
      rw [roweq]
      exact hread j
    obtain ⟨c0,c1,cq,boundary,value⟩ := semantic_round_strict_equations H p
      (states j.castSucc) (states j.succ) (arrays j.castSucc) (arrays j.succ)
      (rs j.castSucc) (rs j.succ) round hr (xs j) hd (calls j)
    have ae : arrayAt (arrays j.succ) ⟨round.val,by scalar_tac⟩=arrayAt alpha j := by
      rw [← aend]
      exact align j
    rw [ae] at cq value
    exact ⟨c0,c1,cq,boundary,value⟩
  refine ⟨vr,init,rs 0,hvr,hinit,hstart,(step 0).1,?_,fun j => (step j).2.2.1,?_,?_,?_⟩
  · rw [← rend]
    exact (step 9).2.1
  · exact (step 0).2.2.2.1
  · intro j
    exact (step j.succ).2.2.2.1.trans (step j.castSucc).2.2.2.2.symm
  · rw [← rend]
    exact (step 9).2.2.2.2

#print axioms semantic_rounds_strict_equations
end AspisRefine.SemanticTranscript
end
