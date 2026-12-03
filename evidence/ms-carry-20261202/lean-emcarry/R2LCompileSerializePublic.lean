import R2LCompileSerializeSuffix

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Change, optional amount and common suffix, with the actual presence byte. -/
theorem public_tail_success (p : SemanticPublic) (canonical : PublicCanonical p)
    (out : alloc.vec.Vec U8) (size : out.val.length + 1700 ≤ Usize.max) :
    ∃ result, (passPublic (fieldsRun p.change.val out) fun out1 =>
      optionalWord p.withdrawal_amount out1 (publicSuffix p)) = ok (.Ok result) := by
  have hchange : p.change.val.length = 8 := p.change.property
  obtain ⟨o1,h1,l1⟩ := fields_run_success _ canonical.change out (by rw [hchange]; omega)
  rw [hchange] at l1
  obtain ⟨o2,h2,l2⟩ := push_byte_success o1
    (core.convert.num.FromU8Bool.from (core.option.Option.is_some p.withdrawal_amount)) (by omega)
  cases hw : p.withdrawal_amount with
  | none =>
    simp only [hw] at h2
    obtain ⟨result,hr⟩ := public_suffix_success p canonical o2 (by omega)
    refine ⟨result, ?_⟩
    simp only [passPublic,h1,optionalWord,h2,hw,Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair,hr]
  | some v =>
    simp only [hw] at h2
    have hc : ∀ x ∈ [v], x < aspis_core.field.P := by
      intro x hx
      have he := List.mem_singleton.mp hx
      subst x
      exact canonical.amount v hw
    obtain ⟨o3,h3,l3⟩ := fields_run_success [v] hc o2 (by simp only [List.length_singleton]; omega)
    simp only [List.length_singleton] at l3
    obtain ⟨result,hr⟩ := public_suffix_success p canonical o3 (by omega)
    refine ⟨result, ?_⟩
    simp only [passPublic,h1,optionalWord,h2,hw,h3,Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair,hr]

/-- All canonical semantic records serialize in the selected library model.
The byte budget is independent of all field contents and option choices. -/
theorem public_run_success (p : SemanticPublic) (canonical : PublicCanonical p)
    (size : 1900 ≤ Usize.max) : ∃ result, publicRun p = ok (.Ok result) := by
  let tag : U8 := match p.variant with | .PrivateTransfer => 0#u8 | .Withdrawal => 1#u8
  have hnew : (alloc.vec.Vec.new U8).val.length = 0 := rfl
  obtain ⟨o0,h0,l0⟩ := push_byte_success (alloc.vec.Vec.new U8) tag (by rw [hnew]; omega)
  rw [hnew] at l0
  dsimp only [tag] at h0
  have ha : p.anchor.val.length = 8 := p.anchor.property
  have hn : p.nullifier.val.length = 8 := p.nullifier.property
  obtain ⟨o1,h1,l1⟩ := fields_run_success _ canonical.anchor o0 (by rw [ha]; omega)
  rw [ha] at l1
  obtain ⟨o2,h2,l2⟩ := fields_run_success _ canonical.nullifier o1 (by rw [hn]; omega)
  rw [hn] at l2
  have hc : ∀ x ∈ [p.asset_id], x < aspis_core.field.P := by
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact canonical.asset
  obtain ⟨o3,h3,l3⟩ := fields_run_success [p.asset_id] hc o2
    (by simp only [List.length_singleton]; omega)
  simp only [List.length_singleton] at l3
  obtain ⟨o4,h4,l4⟩ := push_byte_success o3
    (core.convert.num.FromU8Bool.from (core.option.Option.is_some p.recipient)) (by omega)
  cases hd : p.recipient with
  | none =>
    simp only [hd] at h4
    obtain ⟨result,hr⟩ := public_tail_success p canonical o4 (by omega)
    refine ⟨result, ?_⟩
    unfold publicRun
    rw [canonical.feeValid]
    simp only [Aeneas.Std.bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch]
    cases hv : p.variant <;>
      simp only [hv] at h0 ⊢ <;>
      rw [h0] <;>
      simpa only [passPublic,h1,h2,h3,optionalDigest,h4,hd,
      Aeneas.Std.bind_ok,Aeneas.Std.uncurry_apply_pair] using hr
  | some d =>
    simp only [hd] at h4
    have hdlen : d.val.length = 8 := d.property
    obtain ⟨o5,h5,l5⟩ := fields_run_success d.val (canonical.recipient d hd) o4
      (by rw [hdlen]; omega)
    rw [hdlen] at l5
    obtain ⟨result,hr⟩ := public_tail_success p canonical o5 (by omega)
    refine ⟨result, ?_⟩
    unfold publicRun
    rw [canonical.feeValid]
    simp only [Aeneas.Std.bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch]
    cases hv : p.variant <;>
      simp only [hv] at h0 ⊢ <;>
      rw [h0] <;>
      simpa only [passPublic,h1,h2,h3,optionalDigest,h4,hd,h5,
      Aeneas.Std.bind_ok,Aeneas.Std.uncurry_apply_pair] using hr

/-- A source-byte returningness theorem with explicit, word-level residuals.
The compiler-to-PublicCanonical supplier remains a separate obligation. -/
theorem public_bytes_success (platform : I1.PlatformWord64) (pub : r0.Public)
    (canonical : PublicCanonical (semanticView pub)) :
    ∃ result, r0.Public.public_bytes pub = ok (.Ok result) := by
  rw [public_bytes_spec]
  apply public_run_success _ canonical
  have hmax : Usize.max = 18446744073709551615 := by
    simp [Usize.max,Usize.numBits,platform,I1.PlatformWord64]
  rw [hmax]
  omega

#print axioms public_tail_success
#print axioms public_run_success
#print axioms public_bytes_success
end PTOP.R2L.Compile
