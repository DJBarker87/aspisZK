import AspisSemanticPublicProjection
import AspisSemanticFinishArithmeticSource
import AspisSemanticVerifiedBegin
import AspisSemanticTerminalCall
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisRefine.Semantic AspisRefine.SemanticTranscript
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The actual semantic terminal rejects a present zero withdrawal amount.
Only the first rejecting branch is reduced. -/
theorem terminal_present_amount_ne_zero
    (pub : Semantic.EmittedPublic)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges) (out : aspis_core.field.QM31)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub=.ok sp)
    (h : r0.Public.terminal_qm31 pub claims point c=.ok (.Ok out)) :
    sp.withdrawal_amount ≠ some 0#u32 := by
  obtain ⟨selected,sp',a,m,g,_,hp,ht⟩ := terminal_qm31_source pub claims point c out h
  have e : sp'=sp := Result.ok_injective (hp.symm.trans hsp)
  subst sp'
  intro hz
  simp only [terminal_parts,composition_parts,invalid_withdrawal_amount,hz,ite_true,
    bind_tc_eq,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at ht
  have he := Result.ok_injective ht
  cases he

/-- Successful serialization plus the actual semantic verification derives a
public model parse. No allocation or public-parser success premise is used. -/
theorem source_public_parsed (H : Oracle) (pub : Semantic.EmittedPublic)
    (mpub : Semantic.ModelPublic) (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub=.ok (some mpub))
    (hverify : r1_semantic.verify_unobserved (dig H) pub bytes ()=.ok (.Ok sem)) :
    ∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes=some decoded := by
  obtain ⟨out,hout,hbytes,_⟩ := abstract_public_bytes pub mpub hpub
  have hbytes' : mpub.pubBytes=out.val.map byteAbs := by
    rw [hbytes]
    simp only [codecModelBytes,alloc.vec.Vec.deref,Slice.from_val,byteOf]
    apply List.map_congr_left
    intro b hb
    apply Fin.ext
    rfl
  cases pub with
  | Transfer p t =>
    obtain ⟨hc,ht⟩ := public_transfer_canonical_from_success p t out hout
    obtain ⟨hlt,hfee⟩ := public_transfer_fee_from_success p t out hout
    obtain ⟨out',ho,hb⟩ := BindPublicEmission.public_transfer_model_bytes p t hc ht hfee hlt
    have eo : out=out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans ho))
    rw [hbytes',eo,hb]
    exact ⟨_,SemanticPublicWireRoundTrip.parsePublic_encode _ (BindPublicEmission.transfer_canonical p t hlt hfee)⟩
  | Withdrawal p t =>
    obtain ⟨hc,ht⟩ := public_withdrawal_canonical_from_success p t out hout
    obtain ⟨hlt,hfee⟩ := public_withdrawal_fee_from_success p t out hout
    obtain ⟨wirePrefix,initial,tr,c,_,_,_,hf⟩ := verified_begin_source H (.Withdrawal p t) bytes sem hverify
    obtain ⟨running,alpha,tr1,claims,terminal,a,m,row0,g,mask,vr,extra,etaT,sum,eg,masked,
      _,_,hterm,_⟩ := verify_finish_arithmetic_source H (.Withdrawal p t) wirePrefix tr c sem hf
    have hn := terminal_present_amount_ne_zero (.Withdrawal p t) claims alpha c terminal
      _ (by rfl) hterm
    have pn : p.amount ≠ 0#u32 := by
      intro hz
      apply hn
      change (some p.amount : Option U32)=some 0#u32
      rw [hz]
    have ca : CanonM31 p.amount := by
      apply hc p.amount
      simp only [List.mem_append,List.mem_cons,List.mem_singleton]
      aesop
    have an : absM31 p.amount ≠ 0 := by
      intro hz
      apply pn
      apply UScalar.eq_of_val_eq
      have hv := congrArg ZMod.val hz
      simpa [absM31, ZMod.val_natCast, Nat.mod_eq_of_lt ca] using hv
    obtain ⟨out',ho,hb⟩ := BindPublicEmission.public_withdrawal_model_bytes p t hc ht hfee hlt
    have eo : out=out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans ho))
    rw [hbytes',eo,hb]
    exact ⟨_,SemanticPublicWireRoundTrip.parsePublic_encode _ (BindPublicEmission.withdrawal_canonical p t an hlt hfee)⟩

#print axioms terminal_present_amount_ne_zero
#print axioms source_public_parsed
end AspisRefine.Messages
end
