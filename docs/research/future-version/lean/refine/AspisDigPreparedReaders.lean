import AspisPreparedSamplerFacts
import AspisDigQueriesModel
import AspisDigFinalRows
import AspisV8R19.Q22SamplerInvariants
import R1LiteralQueryRead
import R1SelectedChallengeMap

/-! Source-side composition of the query/rho tail. The start state is arbitrary;
this module does not identify it with causal transcript row 30. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1
attribute [local irreducible] Q22SamplerProgram.challengeRun

/-- The literal two-fold Prepared query/rho tail, on its whole successful
source domain. Its ordered queries and continuation state are the existing
Q22 program's, and rho is sampled from that continuation, without an extra
reseed. No causal-prefix state equation is assumed. -/
theorem prepared_end_readers
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (s : State) (v : verifier.View)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSampleEnd (dig H) v ⟨bytesOf s,()⟩ 31#u8
      gamma kappa alpha0 alpha1 = .ok (.Ok out)) :
    let a := H (RawTranscriptFrameBytes.absorb s 31 (FinalRows.framed v.final_message))
    let qr := (Q22SamplerProgram.challengeRun H a).2
    let b := (step H (H (RawTranscriptFrameBytes.absorb qr.2 32 (FinalRows.framed
      (Array.to_slice (Aeneas.Std.Array.empty U8)))))).1
    ∃ q : Fin 22 → Fin 262144,
      qr.1 = .ok (out.queries.val.map UScalar.val) ∧
      LiteralQueryRead.decode (out.queries.val.map UScalar.val) = some q ∧
      CanonQM31 out.rho ∧ absQM31 out.rho = SelectedChallengeMap.rhoOf (R0P.SemSource.semChal b) ∧
      out.gamma = gamma ∧ out.kappa = kappa ∧ out.alpha0 = alpha0 ∧ out.alpha1 = alpha1 := by
  dsimp only
  obtain ⟨r,st,hr,hm,hst⟩ := Transcript.queries_model Contract_arrayMap H s 31#u8 (by decide) v.final_message
  unfold Relation.preparedSampleEnd at h
  rw [hr] at h
  cases r with
  | Err e => simp [Transcript.queryFinishValue,bind_ok] at h
  | Ok qs =>
    simp only [Transcript.queryFinishValue,bind_ok] at h
    obtain ⟨⟨rho,t⟩,hrho,hout⟩ := Relation.bind_ok_inv _ _ _ h
    have he := Result.ok_injective hout
    cases he
    have canon := Relation.scalar_k_canonical (dig H) ⟨bytesOf st,()⟩ _ _ rho t hrho
    have hv := Transcript.scalar_k_model H st 32#u8 (by decide)
      (Array.to_slice (Aeneas.Std.Array.empty U8))
    have erow : U8.wrapping_add 31#u8 1#u8 = 32#u8 := by decide
    rw [erow] at hrho
    rw [hrho] at hv
    simp only [bind_tc_eq,bind_ok,Result.ok.injEq,Prod.mk.injEq] at hv
    have eqr : (Q22SamplerProgram.challengeRun H
        (H (RawTranscriptFrameBytes.absorb s 31 (FinalRows.framed v.final_message)))).2.1 =
        .ok (qs.val.map UScalar.val) := by
      simpa only [QueryScan.finishValue,Option.some.injEq, FinalRows.framed,
        show (31#u8).val = 31 from rfl] using hm.symm
    have valid := Q22SamplerInvariants.challenge_result_valid H
      (H (RawTranscriptFrameBytes.absorb s 31 (FinalRows.framed v.final_message)))
    rw [eqr] at valid
    dsimp only [Q22SamplerInvariants.ResultValid] at valid
    have dec : ∃ q, LiteralQueryRead.decode (qs.val.map UScalar.val) = some q := by
      unfold LiteralQueryRead.decode
      rw [dite_eq_left valid]
      exact ⟨_,rfl⟩
    obtain ⟨q,hq⟩ := dec
    refine ⟨q,eqr,hq,canon,?_,rfl,rfl,rfl,rfl⟩
    rw [SelectedChallengeMap.semChal_re]
    have hst' : st = (Q22SamplerProgram.challengeRun H
      (H (RawTranscriptFrameBytes.absorb s 31 (FinalRows.framed v.final_message)))).2.2 := by
      simpa only [FinalRows.framed, show (31#u8).val = 31 from rfl] using hst
    rw [← hst']
    simpa only [FinalRows.framed, show (32#u8).val = 32 from rfl] using hv.1

/-- Every source digest buffer represents a model state; no word-width
assumption or hash-origin premise is needed. -/
theorem digest_state_exists (a : DigestBytes) : ∃ s : State, bytesOf s = a := by
  have hl : a.val.length = 32 := a.property
  let s : State := fun i => byteOf (a.val[i.val]'(by omega))
  refine ⟨s, ?_⟩
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simpa only [bytesOf,Array.from_val,List.length_ofFn] using hl.symm
  · intro i hi hj
    simp only [bytesOf,Array.from_val,List.getElem_ofFn]
    apply UScalar.val_eq_imp
    rfl

/-- Successful emitted queries satisfy the strict literal decoder, preserving
all 22 indices in their original order. This covers arbitrary input buffers. -/
theorem queries_success_decode
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (t t' : transcript.Transcript Unit) (row : U8) (hr : row.val < 96)
    (payload : Slice U8) (qs : Array U32 22#usize)
    (h : transcript.Transcript.queries (dig H) t row payload = .ok (.Ok qs,t')) :
    ∃ q : Fin 22 → Fin 262144, LiteralQueryRead.decode (qs.val.map UScalar.val) = some q := by
  obtain ⟨s,hs⟩ := digest_state_exists t.state
  have ht : t = (⟨bytesOf s,()⟩ : transcript.Transcript Unit) := by
    cases t
    simpa only using congrArg (fun a => (⟨a,()⟩ : transcript.Transcript Unit)) hs.symm
  rw [ht] at h
  obtain ⟨r,st,he,hm,_⟩ := Transcript.queries_model Contract_arrayMap H s row hr payload
  rw [he] at h
  cases r with
  | Err e => simp [Transcript.queryFinishValue] at h
  | Ok xs =>
    have eqs : xs = qs := by
      have hh := Result.ok_injective h
      exact core.result.Result.Ok.inj (Prod.mk.inj hh).1
    subst xs
    have hv := Q22SamplerInvariants.challenge_result_valid H
      (H (RawTranscriptFrameBytes.absorb s row.val (FinalRows.framed payload)))
    have hres : (Q22SamplerProgram.challengeRun H
      (H (RawTranscriptFrameBytes.absorb s row.val (FinalRows.framed payload)))).2.1 =
        .ok (qs.val.map UScalar.val) := by
      simpa only [QueryScan.finishValue,Option.some.injEq,FinalRows.framed] using hm.symm
    rw [hres] at hv
    dsimp only [Q22SamplerInvariants.ResultValid] at hv
    unfold LiteralQueryRead.decode
    rw [dite_eq_left hv]
    exact ⟨_,rfl⟩

/-- The source query/rho tail rejects a failed query before returning samples. -/
theorem prepared_end_decode
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (v : verifier.View) (t : transcript.Transcript Unit)
    (row : U8) (hr : row.val < 96)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSampleEnd (dig H) v t row gamma kappa alpha0 alpha1 = .ok (.Ok out)) :
    ∃ q : Fin 22 → Fin 262144, LiteralQueryRead.decode (out.queries.val.map UScalar.val) = some q := by
  unfold Relation.preparedSampleEnd at h
  obtain ⟨⟨r,t'⟩,hq,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok qs =>
    obtain ⟨⟨rho,t''⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    have he := Result.ok_injective h
    cases he
    exact queries_success_decode Contract_arrayMap H t t' row hr v.final_message qs hq

/-- Both Prepared query positions (one-fold and two-fold) return legal ordered
query coordinates. No parser, field abstraction, or public parse premise. -/
theorem prepared_samples_decode
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSamples (dig H) sem v () = .ok (.Ok out)) :
    ∃ q : Fin 22 → Fin 262144, LiteralQueryRead.decode (out.queries.val.map UScalar.val) = some q := by
  unfold Relation.preparedSamples at h
  obtain ⟨state,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨t,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨⟨gamma,t1⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨bytes,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨⟨kappa,t2⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨⟨alpha0,t3⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨⟨alpha1,t4⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨i,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  split at h <;> exact prepared_end_decode Contract_arrayMap H v t4 _ (by decide)
    gamma kappa alpha0 alpha1 out h

/-- A successful Prepared.new returns the actual sampler fields, even when
its arithmetic continuation has other failure paths. No model-data premise. -/
theorem prepared_new_sampler_fields (H : Oracle) (sem : r1_semantic.Verified Unit)
    (v : verifier.View) (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    ∃ out : Relation.PreparedSamples,
      Relation.preparedSamples (dig H) sem v () = .ok (.Ok out) ∧
      p.rho = out.rho ∧ p.queries = out.queries ∧ p.state = out.state := by
  rw [Relation.prepared_new_split] at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok out =>
    unfold Relation.preparedFinish at h
    obtain ⟨powers,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨r,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r with
    | Err e => have he := Result.ok_injective h; cases he
    | Ok claim =>
      have he := Result.ok_injective h
      cases he
      exact ⟨out,hr,rfl,rfl,rfl⟩

/-- Canonicality is discharged directly from the emitted successful producer,
without assuming CanonSem, canonical claim arithmetic, or a model reader. -/
theorem prepared_new_rho_canonical (H : Oracle) (sem : r1_semantic.Verified Unit)
    (v : verifier.View) (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    CanonQM31 p.rho := by
  obtain ⟨out,hs,hr,_,_⟩ := prepared_new_sampler_fields H sem v scratch g p h
  rw [hr]
  exact Relation.SamplerFact_rho (dig H) sem v () out hs

/-- Native reader handoff on successful Prepared.new, independently of the
unproved identification with the causal transcript's readers. -/
theorem prepared_new_native_readers
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (sem : r1_semantic.Verified Unit)
    (v : verifier.View) (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    CanonQM31 p.rho ∧ ∃ q : Fin 22 → Fin 262144,
      LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some q := by
  obtain ⟨out,hs,_,hq,_⟩ := prepared_new_sampler_fields H sem v scratch g p h
  refine ⟨prepared_new_rho_canonical H sem v scratch g p h, ?_⟩
  rw [hq]
  exact prepared_samples_decode Contract_arrayMap H sem v out hs

#print axioms digest_state_exists
#print axioms queries_success_decode
#print axioms prepared_end_decode
#print axioms prepared_samples_decode
#print axioms prepared_new_native_readers
#print axioms prepared_new_sampler_fields
#print axioms prepared_new_rho_canonical
#print axioms prepared_end_readers
end AspisRefine.Messages
end
