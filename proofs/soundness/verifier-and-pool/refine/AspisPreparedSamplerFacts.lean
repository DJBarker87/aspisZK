import AspisSamplerCanonical

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

/-- Includes the one-fold zero branch and all aborting payload construction. -/
theorem second_alpha_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (v : verifier.View)
    (q : aspis_core.field.wide_exact.WideExact) (t' : transcript.Transcript H)
    (h : verifier.second_alpha D t v = .ok (q,t')) : CanonE q := by
  unfold verifier.second_alpha at h
  obtain ⟨i,_,h⟩ := bind_ok_inv _ _ _ h
  split at h
  · obtain ⟨cap,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨root,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨v1,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨v2,_,h⟩ := bind_ok_inv _ _ _ h
    exact scalar_canonical D t _ _ false q t' h
  · have he := Result.ok_injective h
    cases he
    exact e_zero_canon

/-- Successful query completion preserves the supplied fields and samples a
canonical rho. No behaviour of Array.map is used. -/
theorem prepared_end_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (v : verifier.View) (t : transcript.Transcript H) (row : U8)
    (g k a0 a1 : aspis_core.field.wide_exact.WideExact)
    (cg : CanonE g) (ck : CanonE k) (c0 : CanonE a0) (c1 : CanonE a1)
    (s : PreparedSamples)
    (h : preparedSampleEnd D v t row g k a0 a1 = .ok (.Ok s)) :
    CanonE s.gamma ∧ CanonE s.kappa ∧ CanonE s.alpha0 ∧ CanonE s.alpha1 ∧ CanonQM31 s.rho := by
  unfold preparedSampleEnd at h
  obtain ⟨⟨r,t5⟩,_,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok queries =>
    obtain ⟨⟨rho,t6⟩,hr,h⟩ := bind_ok_inv _ _ _ h
    have cr := scalar_k_canonical D t5 _ _ rho t6 hr
    have he := Result.ok_injective h
    cases he
    exact ⟨cg,ck,c0,c1,cr⟩

/-- All five sampler facts, on the whole successful emitted domain. -/
theorem prepared_samples_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.gamma ∧ CanonE s.kappa ∧ CanonE s.alpha0 ∧ CanonE s.alpha1 ∧ CanonQM31 s.rho := by
  unfold preparedSamples at h
  obtain ⟨state,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨t,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨g,t1⟩,hg,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨bytes,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨k,t2⟩,hk,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨a0,t3⟩,h0,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨a1,t4⟩,h1,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i,_,h⟩ := bind_ok_inv _ _ _ h
  have cg := scalar_canonical D t _ _ true g t1 hg
  have ck := scalar_canonical D t1 _ _ false k t2 hk
  have c0 := scalar_canonical D t2 _ _ false a0 t3 h0
  have c1 := second_alpha_canonical D t3 v a1 t4 h1
  split at h <;> exact prepared_end_canonical D v t4 _ g k a0 a1 cg ck c0 c1 s h

theorem SamplerFact_gamma {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.gamma := (prepared_samples_canonical D sem v hash s h).1

theorem SamplerFact_kappa {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.kappa := (prepared_samples_canonical D sem v hash s h).2.1

theorem SamplerFact_alpha0 {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.alpha0 := (prepared_samples_canonical D sem v hash s h).2.2.1

theorem SamplerFact_alpha1 {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.alpha1 := (prepared_samples_canonical D sem v hash s h).2.2.2.1

theorem SamplerFact_rho {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonQM31 s.rho := (prepared_samples_canonical D sem v hash s h).2.2.2.2

#print axioms second_alpha_canonical
#print axioms prepared_end_canonical
#print axioms prepared_samples_canonical
#print axioms SamplerFact_gamma
#print axioms SamplerFact_kappa
#print axioms SamplerFact_alpha0
#print axioms SamplerFact_alpha1
#print axioms SamplerFact_rho
end AspisRefine.Relation
