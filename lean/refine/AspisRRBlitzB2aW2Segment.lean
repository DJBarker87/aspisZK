import AspisRRBlitzB2aW2Raw

/-! Syntactic localization of ONE invocation in ONE journal. This file does
not assume the model receipt it proves. The remaining owner is the scheduled
campaign interpreter, not the model verifier or the simulator provider. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW2
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealKSBridge AspisRR.BlitzB2a
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortStoredExperimentC4
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample O : Type}

/-- Exact syntactic residual for one submitted position and frozen table.
The submission marker immediately follows its actual external program, and
that ordinal occurs in no other verifier patch marker. Owner: interface lane. -/
def VerifierSegmentAt
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (H : Bytes → State)
    (J : List (Entry AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx ⊕ Aux Bytes State))
    (pos j : Nat) (pub : Input) (ps : List (Bytes × State × Nat)) : Prop :=
  ∃ st ss reads pre post,
    let z := (embed (external P (.verifier j) (verifyI D pub) st ss)).runFrom H ⟨ps,reads⟩
    J = (pre ++ z.journal) ++ (.inl (.event (.submitted j pub z.result.1)) :: post) ∧
    pos = (entries pre).length + (entries z.journal).length ∧
    (∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf pre) ∧
    (∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf post)

/-- Remaining raw transport for ONE journal PREFIX and ONE lane run. It is not a
verifier claim. For the final KS program its proof must use the programmed
submission bound: a zero-length KS campaign reads nothing. Owner: interface/KS. -/
def RawJournalEmbedding
    (J : List (Entry AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx ⊕ Aux Bytes State))
    (pos : Nat) (v : View Bytes State O) : Prop :=
  ∀ z ∈ pfTable ((marked J).take pos), z ∈ v.1

/-- Factorization plus ordinary journal transport imply the old frozen model
receipt; no cryptographic or provider conformance premise is used. -/
theorem segment_model_receipt
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (H : Bytes → State)
    (J : List (Entry AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx ⊕ Aux Bytes State))
    (pos j : Nat) (pub : Input) (ps : List (Bytes × State × Nat)) (q : Bytes) (k : Nat)
    (v : View Bytes State O)
    (segment : VerifierSegmentAt P D H J pos j pub ps)
    (submitted : (entries J)[pos]? = some (.event (.submitted j pub true)))
    (hit : Aux.patchedRead (.verifier j) q k ∈ auxOf J)
    (raw : RawJournalEmbedding J pos v) :
    (eval (effective ps H) (AspisR33.HitMass.verifier D dsep pub)).2 = true ∧
    q ∈ (verifierLog D (effective ps H) pub).map Prod.fst ∧
    ∀ a ∈ (verifierLog D (effective ps H) pub).map Prod.fst,
      findPatch ps a = none → (a,H a) ∈ v.1 := by
  obtain ⟨st,ss,reads,pre,post,hJ,hpos,hpre,hpost⟩ := segment
  let T := embed (external P (.verifier j) (verifyI D pub) st ss)
  let s : OracleState Bytes State := ⟨ps,reads⟩
  let z := T.runFrom H s
  change J = (pre ++ z.journal) ++ (.inl (.event (.submitted j pub z.result.1)) :: post) at hJ
  have event : z.result.1 = true := by
    rw [hJ,entries_append,entries_append,entries_inl,hpos,← List.length_append,
      List.getElem?_append_right (le_refl _),Nat.sub_self] at submitted
    exact (Event.submitted.inj (Entry.event.inj (Option.some.inj submitted))).2.2
  have localhit : Aux.patchedRead (.verifier j) q k ∈ auxOf z.journal := by
    rw [hJ,auxOf_append,auxOf_append] at hit
    simp only [auxOf,List.mem_append] at hit
    rcases hit with (h | h) | h
    · exact (hpre q k h).elim
    · exact h
    · exact (hpost q k h).elim
  have frozen := verifyI_frozen P D H j pub st ss s
  have read := external_patched_read P H (.verifier j) (verifyI D pub) st ss s q k localhit
  rw [verifyI,progRun_toHC] at read
  refine ⟨frozen.1.symm.trans event,read,?_⟩
  intro a ha hp
  obtain ⟨av,hav,he⟩ := List.mem_map.mp ha
  have consistent := FS.eval_consistent (effective ps H) (AspisR33.HitMass.verifier D dsep pub) av hav
  have avEq : av = (a,H a) := by
    apply Prod.ext he
    simpa only [he,effective,hp] using consistent
  have localraw : (a,H a) ∈ pfTable (marked z.journal) := by
    rw [external_raw P H (.verifier j) (verifyI D pub) st ss s,verifyI,progRun_toHC]
    apply List.mem_filter.mpr
    exact ⟨avEq ▸ hav,by simp only [s,hp,Option.isNone_none]⟩
  apply raw (a,H a)
  have marked_length (K : List (Entry AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx ⊕ Aux Bytes State)) :
      (marked K).length = (entries K).length := by
    simpa only [List.length_map] using congrArg List.length (marked_fst K)
  change (a,H a) ∈ pfTable ((marked J).take pos)
  rw [hJ,marked_append_inl,marked_append_run,hpos,← marked_length pre,← marked_length z.journal,
    ← List.length_append,List.take_left,pfTable_append]
  exact List.mem_append_right _ localraw

end AspisRR.BlitzB2aW2
#check AspisRR.BlitzB2aW2.segment_model_receipt
#print axioms AspisRR.BlitzB2aW2.segment_model_receipt
