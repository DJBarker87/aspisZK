import AspisDigPreparedCausalState
import AspisDigTailEntries

/-! Source Prepared.new query/rho fields at the causal transcript cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft
attribute [local irreducible] causalState AspisV8R19.Q22SamplerProgram.challengeRun

theorem prepared_model_tail
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (h : verifier.Prepared.new (dig H) sem source.1 () scratch = .ok (.Ok p,g)) :
    let b := codecModelBytes proof
    let parsed := Parser.abstractPackedParsed proof source
    (queryTail H mpub b parsed).1 = .ok (p.queries.val.map UScalar.val) ∧
    CanonQM31 p.rho ∧
    absQM31 p.rho = SelectedChallengeMap.rhoOf (rhoTail H mpub b parsed).1 ∧
    ∃ q : Fin 22 → Fin 262144, LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some q := by
  dsimp only
  obtain ⟨out,hs,hr,hq,_⟩ := prepared_new_sampler_fields H sem source.1 scratch g p h
  obtain ⟨gamma,kappa,alpha0,alpha1,ht⟩ := prepared_samples_causal_tail
    Contract_sliceArrayNe D E H pub mpub proof source sem out hpub hsource hsem hs
  have hend := prepared_end_readers Contract_arrayMap H
    (causalState H mpub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) 31)
    source.1 gamma kappa alpha0 alpha1 out ht
  dsimp only at hend
  have f31 := packed_viewSupplier_bytes Contract_sliceArrayNe D E mpub proof source H hsource 31 (by omega) (by omega)
  have f32 := packed_viewSupplier_bytes Contract_sliceArrayNe D E mpub proof source H hsource 32 (by omega) (by omega)
  simp only [viewSupplier,show (31 : Nat) ≠ 27 by omega,show (31 : Nat) ≠ 28 by omega,
    show (31 : Nat) ≠ 29 by omega,show (31 : Nat) ≠ 30 by omega,ite_false,ite_true] at f31
  simp only [viewSupplier,show (32 : Nat) ≠ 27 by omega,show (32 : Nat) ≠ 28 by omega,
    show (32 : Nat) ≠ 29 by omega,show (32 : Nat) ≠ 30 by omega,show (32 : Nat) ≠ 31 by omega,ite_false] at f32
  have nf31 : FinalRows.framed source.1.final_message = _ := (native_frame _).trans f31
  have nf32 : FinalRows.framed (Array.to_slice (Aeneas.Std.Array.empty U8)) =
      rowBytes (storedView (codecModelBytes proof) (Parser.abstractPackedParsed proof source)) 32 := by
    rw [native_frame]
    exact f32
  rw [nf31,nf32] at hend
  obtain ⟨q,eqr,dec,can,rho,_,_,_,_⟩ := hend
  refine ⟨?_,?_,?_,q,?_⟩
  · simpa only [queryTail,hq] using eqr
  · simpa only [hr] using can
  · simpa only [rhoTail,queryTail,hr] using rho
  · simpa only [hq] using dec

#print axioms prepared_model_tail
end AspisRefine.Messages
end
