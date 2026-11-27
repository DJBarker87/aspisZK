import AspisDigReaderGuard

/-! Existing input constructor on the actual typed rows. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
attribute [local instance] Classical.propDecidable

theorem typedRows_take33 (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) :
    typedRows parsed q (AspisOneTx.take33 tr) = (typedRows parsed q tr).take 33 := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 33 <;>
    simp [typedRows,AspisOneTx.take33,List.getElem?_mapIdx,List.getElem?_take,hi]

theorem actual_input_exists (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hp : AspisOneTx.parseSummed b = some parsed)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded)
    (qs : List Nat) (hq : (queryTail H pub b parsed).1 = .ok qs)
    (q : Fin 22 → Fin 262144) (hd : LiteralQueryRead.decode qs = some q) :
    ∃ i,
      OraclePortSelectedDraft.queries (AspisOneTx.take33 (transcript D E pub b parsed H 40)) = some q ∧
      input parsed q (AspisOneTx.take33 (transcript D E pub b parsed H 40)) = some i ∧
      LiteralMatchingData.read (readRows D E pub b parsed H q) = some i.data ∧
      LiteralQueryRead.decode i.queryBytes = some q ∧
      i.rho = (rhoTail H pub b parsed).1 := by
  let tr := AspisOneTx.take33 (transcript D E pub b parsed H 40)
  have hf : ∃ i, D0InstanceAdmission.Fields tr i :=
    transcript_fields D E pub b parsed H hp decoded hpub qs hq
  obtain ⟨data,hdata⟩ := strict_matching_read D E pub b parsed H q hp
  have hrows : typedRows parsed q tr = readRows D E pub b parsed H q := typedRows_take33 _ _ _
  have hex : ∃ i, input parsed q tr = some i := by
    unfold input
    rw [dif_pos hf,hrows,hdata]
    exact ⟨_,rfl⟩
  obtain ⟨i,hi⟩ := hex
  have fields := (input_fields parsed q tr i hi).1
  have hread := (input_fields parsed q tr i hi).2
  rw [hrows] at hread
  have he31 := query_entry D E pub b parsed H (parsed_row_bounds b parsed hp) 33 (by omega)
  have he32 := rho_entry D E pub b parsed H (parsed_row_bounds b parsed hp) 33 (by omega)
  have fi31 := fields.2.1
  have fi32 := fields.2.2.1
  change (AspisOneTx.take33 (transcript D E pub b parsed H 40)).rounds[31]? = _ at fi31
  change (AspisOneTx.take33 (transcript D E pub b parsed H 40)).rounds[32]? = _ at fi32
  rw [take33_transcript40,he31,hq] at fi31
  rw [take33_transcript40,he32] at fi32
  have eq31 := (Prod.mk.inj (Option.some.inj fi31)).2
  have eq32 := (Prod.mk.inj (Option.some.inj fi32)).2
  have hbs : qs = i.queryBytes := by
    exact Except.ok.inj (TranscriptView.Value.queries.inj (Prod.mk.inj eq31).1)
  have hrho : i.rho = (rhoTail H pub b parsed).1 :=
    (TranscriptView.Value.ordinary.inj (Prod.mk.inj eq32).1).symm
  refine ⟨i,?_,hi,hread,?_,hrho⟩
  · change OraclePortSelectedDraft.queries (AspisOneTx.take33 (transcript D E pub b parsed H 40)) = _
    rw [take33_transcript40]
    simp only [OraclePortSelectedDraft.queries,he31,hq]
    exact hd
  · rw [← hbs]
    exact hd

#print axioms typedRows_take33
#print axioms actual_input_exists
end AspisRefine.Messages
end
