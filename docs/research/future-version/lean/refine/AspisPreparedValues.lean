import AspisPreparedClaim
import AspisDig

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower

noncomputable section

/-- Ordinary sampled values and transcript state; no proposition or proof fields. -/
structure PreparedSamples where
  gamma : aspis_core.field.wide_exact.WideExact
  kappa : aspis_core.field.wide_exact.WideExact
  alpha0 : aspis_core.field.wide_exact.WideExact
  alpha1 : aspis_core.field.wide_exact.WideExact
  rho : aspis_core.field.QM31
  queries : Array U32 22#usize
  state : Array U8 32#usize

def preparedSampleEnd {H : Type} (D : aspis_core.digest.Digest32 H)
    (v : verifier.View) (t : transcript.Transcript H) (row : U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact) :
    Result (core.result.Result PreparedSamples verifier.Error) := do
  let (r,t5) ← transcript.Transcript.queries D t row v.final_message
  match r with
  | .Err e => .ok (.Err e)
  | .Ok queries =>
    let (rho,t6) ← transcript.Transcript.scalar_k D t5 (U8.wrapping_add row 1#u8) (Array.to_slice (Aeneas.Std.Array.empty U8))
    .ok (.Ok ⟨gamma,kappa,alpha0,alpha1,rho,queries,t6.state⟩)

/-- The literal sampler prefix; sampling laws are deliberately outside this lane. -/
def preparedSamples {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H) :
    Result (core.result.Result PreparedSamples verifier.Error) := do
  let a ← r1_wire.SemanticTranscript.impl.state D sem.transcript
  let t ← transcript.Transcript.new D hash a v.variant
  let (gamma,t1) ← transcript.Transcript.scalar D t 27#u8 v.y1 true
  let a1 ← aspis_core.field.wide_exact.WideExact.to_le_bytes v.inactive
  let (kappa,t2) ← transcript.Transcript.scalar D t1 28#u8 (Array.to_slice a1) false
  let (alpha0,t3) ← transcript.Transcript.scalar D t2 29#u8 v.round0 false
  let (alpha1,t4) ← verifier.second_alpha D t3 v
  let i ← transport.Variant.folds v.variant
  if i = 2#usize then preparedSampleEnd D v t4 31#u8 gamma kappa alpha0 alpha1
  else preparedSampleEnd D v t4 30#u8 gamma kappa alpha0 alpha1

def preparedFinish {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (s : PreparedSamples) :
    Result ((core.result.Result verifier.Prepared verifier.Error) × Array aspis_core.field.wide_exact.WideExact 29#usize) := do
  let g ← weights.powers 29#usize s.gamma
  let r ← verifier.prepared_claim D sem v.y1 v.inactive g s.kappa
  match r with
  | .Err e => .ok (.Err e,g)
  | .Ok claim => .ok (.Ok {
      variant := v.variant, roots := sem.roots, gamma := s.gamma, kappa := s.kappa,
      alpha := Array.make 2#usize [s.alpha0,s.alpha1],rho := s.rho,queries := s.queries,
      semantic_alpha := sem.alpha,z := sem.z,claim := claim,state := s.state },g)

theorem bind_congr_right {α β : Type} (p : Result α) (f g : α → Result β)
    (h : ∀ a, f a = g a) : Aeneas.Std.bind p f = Aeneas.Std.bind p g :=
  congrArg (Aeneas.Std.bind p) (funext h)

/-- Exact all-input source decomposition, including query rejection and scratch state. -/
theorem prepared_new_split {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (scratch : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.Prepared.new D sem v hash scratch = (do
      let r ← preparedSamples D sem v hash
      match r with
      | .Err e => .ok (.Err e,scratch)
      | .Ok s => preparedFinish D sem v s) := by
  simp only [verifier.Prepared.new,preparedSamples,lift,bind_tc_eq,bind_ok,Aeneas.Std.bind_assoc,uncurry]
  apply bind_congr_right; intro state
  apply bind_congr_right; intro t
  apply bind_congr_right; rintro ⟨gamma,t1⟩
  apply bind_congr_right; intro a1
  apply bind_congr_right; rintro ⟨kappa,t2⟩
  apply bind_congr_right; rintro ⟨alpha0,t3⟩
  apply bind_congr_right; rintro ⟨alpha1,t4⟩
  apply bind_congr_right; intro i
  split <;> (
    simp only [preparedSampleEnd,bind_tc_eq,Aeneas.Std.bind_assoc,uncurry]
    apply bind_congr_right
    rintro ⟨r,t5⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok queries =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok,uncurry]
      apply bind_congr_right
      rintro ⟨rho,t6⟩
      simp only [bind_ok,preparedFinish,bind_tc_eq,Aeneas.Std.bind_assoc,uncurry]
      apply bind_congr_right
      intro g
      apply bind_congr_right
      intro r
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])

/-- Arithmetic continuation after actual sampler values. Every sampler premise is
canonicality only. No field of a structure carries a requested refinement fact. -/
theorem prepared_finish_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (hsem : CanonSem sem) (v : verifier.View)
    (ys : Fin 29 → WideExact) (hlen : 928 ≤ v.y1.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hinactive : CanonE v.inactive) (s : PreparedSamples)
    (SamplerFact_gamma : CanonE s.gamma) (SamplerFact_kappa : CanonE s.kappa)
    (SamplerFact_alpha0 : CanonE s.alpha0) (SamplerFact_alpha1 : CanonE s.alpha1)
    (SamplerFact_rho : CanonQM31 s.rho) :
    ∃ p g, preparedFinish D sem v s = .ok (.Ok p,g) ∧
      CanonE p.gamma ∧ CanonE p.kappa ∧ CanonQM31 p.rho ∧
      p.gamma = s.gamma ∧ p.kappa = s.kappa ∧ p.rho = s.rho ∧
      Array.index_usize p.alpha 0#usize = .ok s.alpha0 ∧
      Array.index_usize p.alpha 1#usize = .ok s.alpha1 ∧
      CanonE s.alpha0 ∧ CanonE s.alpha1 ∧ CanonE p.claim ∧
      absE p.claim = AspisR1.JointFunctionalBinding.claimedValue
        (fun j l => claimY sem ys (Usize.ofNat j.val (by scalar_tac)) l)
        (absE v.inactive) (absE s.gamma) (absE s.kappa) ∧
      (∀ l, CanonE (arrayAt g l) ∧ absE (arrayAt g l) = absE s.gamma ^ l.val) := by
  obtain ⟨g,hg,eg⟩ := powers_refines 29#usize (by scalar_tac) s.gamma SamplerFact_gamma
  obtain ⟨claim,hclaim,cclaim,eclaim⟩ := prepared_claim_refines D sem hsem v.y1 ys hlen hbytes
    v.inactive s.kappa hinactive SamplerFact_kappa g (fun l => (eg l).1)
    (absE s.gamma) (fun l => (eg l).2)
  let p : verifier.Prepared := {
    variant := v.variant
    roots := sem.roots
    gamma := s.gamma
    kappa := s.kappa
    alpha := Array.make 2#usize [s.alpha0,s.alpha1]
    rho := s.rho
    queries := s.queries
    semantic_alpha := sem.alpha
    z := sem.z
    claim := claim
    state := s.state }
  refine ⟨p,g,?_,
    SamplerFact_gamma,SamplerFact_kappa,SamplerFact_rho,rfl,rfl,rfl,?_,?_,
    SamplerFact_alpha0,SamplerFact_alpha1,cclaim,eclaim,eg⟩
  · simp [preparedFinish,hg,hclaim,p]
  · simp [p,Array.index_usize]
  · simp [p,Array.index_usize]


/-- Result has only return, abort, and divergence; aborted computations do not
run either continuation. -/
theorem bind_on_ok {α β : Type} (p : Result α) (f g : α → Result β)
    (h : ∀ a, p = .ok a → f a = g a) : Aeneas.Std.bind p f = Aeneas.Std.bind p g := by
  cases p using Result.cases with
  | ret a => simpa only [bind_ok] using h a rfl
  | vis e k =>
    simp only [bind_vis]
    congr 1
    funext x
    cases e
    cases x
  | div => simp

abbrev PreparedModelValue := WideExact × WideExact × WideExact × WideExact ×
  AspisV8R15.ExactTowerBase.QM31Exact × WideExact

def preparedObserve (result : core.result.Result verifier.Prepared verifier.Error ×
    Array aspis_core.field.wide_exact.WideExact 29#usize) :
    Result (core.result.Result PreparedModelValue verifier.Error) :=
  match result.1 with
  | .Err e => .ok (.Err e)
  | .Ok p => do
    let alpha0 ← Array.index_usize p.alpha 0#usize
    let alpha1 ← Array.index_usize p.alpha 1#usize
    .ok (.Ok (absE p.gamma,absE p.kappa,absE alpha0,absE alpha1,absQM31 p.rho,absE p.claim))

def preparedModelValue {H : Type} (sem : r1_semantic.Verified H)
    (v : verifier.View) (ys : Fin 29 → WideExact) (s : PreparedSamples) : PreparedModelValue :=
  (absE s.gamma,absE s.kappa,absE s.alpha0,absE s.alpha1,absQM31 s.rho,
    AspisR1.JointFunctionalBinding.claimedValue
      (fun j l => claimY sem ys (Usize.ofNat j.val (by scalar_tac)) l)
      (absE v.inactive) (absE s.gamma) (absE s.kappa))

/-- Pointwise value equality under dig H, for every oracle H. SamplerFact_* state
only canonicality of the five sampled values; no sampler distribution or trace
adequacy is claimed. All arithmetic and accumulator obligations are discharged. -/
theorem prepared_new_refines (H : Oracle) (sem : r1_semantic.Verified Unit)
    (hsem : CanonSem sem) (v : verifier.View) (ys : Fin 29 → WideExact)
    (hlen : 928 ≤ v.y1.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hinactive : CanonE v.inactive)
    (SamplerFact_gamma : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonE s.gamma)
    (SamplerFact_kappa : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonE s.kappa)
    (SamplerFact_alpha0 : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonE s.alpha0)
    (SamplerFact_alpha1 : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonE s.alpha1)
    (SamplerFact_rho : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonQM31 s.rho)
    (scratch : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    (do let r ← verifier.Prepared.new (dig H) sem v () scratch; preparedObserve r) =
      (do let r ← preparedSamples (dig H) sem v ()
          .ok (match r with | .Err e => .Err e | .Ok s => .Ok (preparedModelValue sem v ys s))) := by
  rw [prepared_new_split]
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc]
  apply bind_on_ok
  intro r hr
  cases r with
  | Err e => simp [preparedObserve]
  | Ok s =>
    obtain ⟨p,g,hp,cg,ck,cr,eg,ek,er,ea0,ea1,ca0,ca1,cc,ec,gg⟩ :=
      prepared_finish_refines (dig H) sem hsem v ys hlen hbytes hinactive s
        (SamplerFact_gamma s hr) (SamplerFact_kappa s hr) (SamplerFact_alpha0 s hr)
        (SamplerFact_alpha1 s hr) (SamplerFact_rho s hr)
    simp [hp,preparedObserve,ea0,ea1,eg,ek,er,ec,preparedModelValue]

#print axioms bind_congr_right
#print axioms prepared_new_split
#print axioms prepared_finish_refines
#print axioms bind_on_ok
#print axioms prepared_new_refines
end
end AspisRefine.Relation
