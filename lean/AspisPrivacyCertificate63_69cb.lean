import AspisPrivacyCertificate63_69ca

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeObligations26P
open PTOP.ComposeArithmetic23P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The pure publication assembler preserves four-byte payload alignment.
All ADDED facts are displayed component payload conditions; no probability,
stability or output-comparison premise is introduced. -/
theorem assembled_payload_aligned69 (o : Result6) (op : OpeningResult6) (qs : List Nat) (payload : Bytes)
    (prefix_added : o.priorResult.priorCall.privateRun.events.filterMap row14Event26 = [⟨14,payload⟩])
    (payload_added : payload.length % 4 = 0)
    (rows_added : ∀ z ∈ o.priorResult.rows, z.payload.length % 4 = 0)
    (first_added : ∀ z ∈ op.first, z.payload.length % 4 = 0)
    (second_added : ∀ z ∈ op.second.toList, z.payload.length % 4 = 0)
    (query_added : ∀ z ∈ op.queries.toList, z.payload.length % 4 = 0) :
    ∀ r ∈ (assemble8 o op qs).records, r.payload.length % 4 = 0 := by
  have records_added : (assemble8 o op qs).records = [⟨14,payload⟩] ++
      o.priorResult.rows.map (fun z => PublishedRecord8.mk z.row z.payload) ++
      op.first.map (fun z => PublishedRecord8.mk z.row z.payload) ++
      op.second.toList.map (fun z => PublishedRecord8.mk z.row z.payload) ++
      op.queries.toList.map (fun z => PublishedRecord8.mk 31 z.payload) := by
    simp only [assemble8,List.append_assoc]
    exact congrArg₂ List.append prefix_added rfl
  intro r member_added
  rw [records_added] at member_added
  simp only [List.mem_append,List.mem_singleton,List.mem_map] at member_added
  rcases member_added with (((rfl | ⟨z,member_added,rfl⟩) | ⟨z,member_added,rfl⟩) | ⟨z,member_added,rfl⟩) | ⟨z,member_added,rfl⟩
  · exact payload_added
  · exact rows_added z member_added
  · exact first_added z member_added
  · exact second_added z member_added
  · exact query_added z member_added

/-- Lookup of an aligned publication record stays aligned, including absent
rows. The ADDED premise is literal record membership alignment. -/
theorem lookup_payload_aligned69 (g : GamePublication)
    (records_added : ∀ r ∈ g.pub.records, r.payload.length % 4 = 0) (row : Nat) :
    (g.payload10 row).length % 4 = 0 := by
  unfold GamePublication.payload10
  cases found_added : g.pub.records.find? (fun p => p.row = row) with
  | none => simp
  | some r =>
    simp only [Option.map_some,Option.getD_some]
    exact records_added r (List.mem_of_find?_eq_some found_added)

#print axioms assembled_payload_aligned69
#print axioms lookup_payload_aligned69
end PTOP.AspisPrivacyCertificate62
