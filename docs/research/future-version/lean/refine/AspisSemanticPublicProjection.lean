import AspisSemanticPublicTransport
import AspisSemanticPublicDomains
import AspisDigPublicState
import R1SemanticPublicWireRoundTrip
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisR1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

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
    obtain ⟨out',hout',hv⟩ := BindPublicEmission.public_transfer_model_bytes p t hc ht
    have eo : out=out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans hout'))
    rw [eo,hv] at hbytes'
    rw [hbytes'] at hd
    simp only [SemanticPublicWire.parsePublic, SemanticPublicWireRoundTrip.decode_encode,
      Option.bind_some] at hd
    change (if PublicOptionShape.check (SemanticPublicWire.toPublic (BindPublicEmission.transferWire p t)) then some (SemanticPublicWire.toPublic (BindPublicEmission.transferWire p t)) else none)=some decoded at hd
    split at hd
    · have ed := Option.some.inj hd
      rw [← ed]
      have projection := semantic_transfer_public_wide p t sp hsp
      have hp := hsp
      simp only [r0.Public.semantic,private_public] at hp
      cases Result.ok_injective hp
      refine ⟨?_,?_,projection⟩
      · apply hc p.asset_id
        simp only [List.mem_append,List.mem_singleton]
        aesop
      · change CanonM31 0#u32
        change (0 : Nat)<2147483647
        decide
    · cases hd
  | Withdrawal p t =>
    obtain ⟨hc,ht⟩ := public_withdrawal_canonical_from_success p t out hout
    obtain ⟨out',hout',hv⟩ := BindPublicEmission.public_withdrawal_model_bytes p t hc ht
    have eo : out=out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans hout'))
    rw [eo,hv] at hbytes'
    rw [hbytes'] at hd
    simp only [SemanticPublicWire.parsePublic, SemanticPublicWireRoundTrip.decode_encode,
      Option.bind_some] at hd
    change (if PublicOptionShape.check (SemanticPublicWire.toPublic (BindPublicEmission.withdrawalWire p t)) then some (SemanticPublicWire.toPublic (BindPublicEmission.withdrawalWire p t)) else none)=some decoded at hd
    split at hd
    · have ed := Option.some.inj hd
      rw [← ed]
      have projection := semantic_withdrawal_public_wide p t sp hsp
      have hp := hsp
      simp only [r0.Public.semantic,withdrawal_public] at hp
      cases Result.ok_injective hp
      refine ⟨?_,?_,projection⟩
      · apply hc p.asset_id
        simp only [List.mem_append,List.mem_singleton]
        aesop
      · apply hc p.amount
        simp only [List.mem_append,List.mem_singleton]
        aesop
    · cases hd

#print axioms public_semantic_projection
end AspisRefine.Semantic
