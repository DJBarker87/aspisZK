import AspisSemanticPublicTransport
import AspisSemanticPublicDomains
import AspisDigPublicState
import R1SemanticPublicWireRoundTrip
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisR1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- (PASS5) The v2 parser first checks the byte length (1596/1600) and then decodes;
a successful parse is `toPublic` of the decoded wire.  Stated for abstract bytes, so no
concrete encoding is reduced. -/
theorem parsePublic_some_decode (bytes : List AspisR1.SemanticPublicWire.Byte)
    (d : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (h : SemanticPublicWire.parsePublic bytes=some d) :
    ∃ w, SemanticPublicWire.decode bytes=some w ∧ SemanticPublicWire.toPublic w=d := by
  unfold SemanticPublicWire.parsePublic at h
  split at h
  · cases h
  · cases hdw : SemanticPublicWire.decode bytes with
    | none => simp [hdw] at h
    | some w =>
      refine ⟨w,rfl,?_⟩
      by_cases hc : PublicOptionShape.check (SemanticPublicWire.toPublic w) = true
      · simpa [hdw,hc] using h
      · simp [hdw,hc] at h

/-- The accepted public serializer identifies the model public, and derives
all base-field domains consumed by the semantic arithmetic. -/
theorem public_semantic_projection
    (pub : EmittedPublic) (mpub : ModelPublic) (sp : SemanticPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (hpub : absPublic pub=.ok (some mpub))
    (hsp : r0.Public.semantic pub=.ok sp)
    (hd : SemanticPublicWire.parsePublic mpub.pubBytes=some decoded) :
    CanonM31 sp.asset_id ∧
    CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) ∧
    SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=
      SpendDataMap.mapPublic ExactBaseProjection.embed decoded := by
  obtain ⟨out,hout,hbytes,_⟩ := SemanticTranscript.abstract_public_bytes pub mpub hpub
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
    obtain ⟨out',hout',hv⟩ := BindPublicEmission.public_transfer_model_bytes p t hc ht hfee hlt
    have eo : out=out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans hout'))
    rw [eo,hv] at hbytes'
    rw [hbytes'] at hd
    obtain ⟨w,hw,ed⟩ := parsePublic_some_decode _ _ hd
    rw [SemanticPublicWireRoundTrip.decode_encode] at hw
    cases Option.some.inj hw
    rw [← ed]
    have projection := semantic_transfer_public_wide p t sp hsp
    have hp := hsp
    simp only [r0.Public.semantic,private_public] at hp
    cases Result.ok_injective hp
    refine ⟨?_,?_,projection⟩
    · apply hc p.asset_id
      simp
    · change CanonM31 0#u32
      change (0 : Nat)<2147483647
      decide
  | Withdrawal p t =>
    obtain ⟨hc,ht⟩ := public_withdrawal_canonical_from_success p t out hout
    obtain ⟨hlt,hfee⟩ := public_withdrawal_fee_from_success p t out hout
    obtain ⟨out',hout',hv⟩ := BindPublicEmission.public_withdrawal_model_bytes p t hc ht hfee hlt
    have eo : out=out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans hout'))
    rw [eo,hv] at hbytes'
    rw [hbytes'] at hd
    obtain ⟨w,hw,ed⟩ := parsePublic_some_decode _ _ hd
    rw [SemanticPublicWireRoundTrip.decode_encode] at hw
    cases Option.some.inj hw
    rw [← ed]
    have projection := semantic_withdrawal_public_wide p t sp hsp
    have hp := hsp
    simp only [r0.Public.semantic,withdrawal_public] at hp
    cases Result.ok_injective hp
    refine ⟨?_,?_,projection⟩
    · apply hc p.asset_id
      simp
    · apply hc p.amount
      simp

#print axioms public_semantic_projection
end AspisRefine.Semantic
