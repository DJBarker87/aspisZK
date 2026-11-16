import AspisParserPrefixResult
import AspisParserModelSlice
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

/-- Expansion followed by the actual emitted 27-record parser. Every returned
record abstracts to precisely the model record, with no acceptance premise. -/
theorem expand_prefix_semanticRows (encoded out : Slice U8)
    (he : encoded.val.length=7015) (ho : out.val.length=13831) :
    ∃ v, compact.expand_semantic encoded out=.ok (.Ok (),v) ∧
      v.val.length=13831 ∧
      (modelBytes v).take 32=(modelBytes encoded).take 32 ∧
      ∀ rows, (∃ parsed, r1_wire.Prefix.parse v=.ok (.Ok parsed) ∧
        parsed.records.val.map modelBytes=rows) ↔
        semanticRows 27 0 ((modelBytes encoded).drop 32)=some rows := by
  obtain ⟨v,hv,hl,hroot,hframes⟩ := expand_semantic_frames encoded out he ho
  obtain ⟨hchecks,hvalues⟩ := wire_compact_collection encoded v 27 0#u8 he (by decide) hframes
  refine ⟨v,hv,hl,hroot,?_⟩
  intro rows
  have hm := semanticRows_at_result encoded 27 0 rows he (by decide)
  change semanticRows 27 0 ((modelBytes encoded).drop 32)=some rows ↔ _ at hm
  rw [hm]
  constructor
  · rintro ⟨parsed,hp,hrows⟩
    obtain ⟨_,hrs,hc⟩ := (prefix_parse_result v parsed hl).mp hp
    exact ⟨by rw [hrs,hvalues] at hrows; exact hrows.symm,hchecks.mp hc⟩
  · rintro ⟨rfl,hc⟩
    obtain ⟨parsed,hp⟩ := (prefix_parse_exists v hl).mpr (hchecks.mpr hc)
    have hrs := ((prefix_parse_result v parsed hl).mp hp).2.1
    exact ⟨parsed,hp,by rw [hrs,hvalues]; rfl⟩

/-- Exact packed interval specialization; the root remains separately copied. -/
theorem packed_expand_prefix_semanticRows (proof out : Slice U8)
    (hp : 7031≤proof.val.length) (ho : out.val.length=13831) :
    ∃ v, compact.expand_semantic (byteSlice proof 16 7015) out=.ok (.Ok (),v) ∧
      v.val.length=13831 ∧
      (modelBytes v).take 32=slice (modelBytes proof) 16 32 ∧
      ∀ rows, (∃ parsed, r1_wire.Prefix.parse v=.ok (.Ok parsed) ∧
        parsed.records.val.map modelBytes=rows) ↔
        semanticRows 27 0 (slice (modelBytes proof) 48 6983)=some rows := by
  obtain ⟨v,hv,hl,hr,hrows⟩ := expand_prefix_semanticRows (byteSlice proof 16 7015) out
    (byteSlice_length _ _ _ (by omega)) ho
  refine ⟨v,hv,hl,?_,?_⟩
  · simpa [modelBytes_byteSlice,slice,List.take_take] using hr
  · intro rows
    simpa [modelBytes_byteSlice,slice,List.drop_take,List.drop_drop] using hrows rows

#print axioms expand_prefix_semanticRows
#print axioms packed_expand_prefix_semanticRows
end
end AspisRefine.Parser
