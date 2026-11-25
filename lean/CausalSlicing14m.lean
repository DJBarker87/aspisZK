import CausalOneTxEncoderFacts12c

/-! Slicing arithmetic only. Canonical scan and compact/expand semantic
reconstruction are residual obligations, not premises of a claimed round trip. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
open AspisR1.OraclePortCompactDraft (slice)

/-- Normalized stored fields, including header, in wire order. -/
def encodedFields14m (p : Publication) (cert : Certificate13p) (slots : MergedSlots13p) :
    List Bytes :=
  [[65,83,80,73,83,0,0,2,2,0,0,0,0,0,0,0],bytes p.roots.1,
   field12c 6983 (semanticBytes12c p),
   field12c 464 (compactWide12c (payload13p p 27)),
   field12c 32 (payload13p p 28),field12c 224 (payload13p p 29),
   field12c 256 (payload13p p 30),field12c 2048 (payload13p p 31),
   field12c (22*832) (p.openings.flatMap openingBytes12c),
   slotBytes12c slots 0 296,slotBytes12c slots 1 296,slotBytes12c slots 2 254,
   certificateBytes12c cert]

def fieldWidths14m : List Nat :=
  [16,32,6983,464,32,224,256,2048,18304,9472,9472,8128,384]

theorem encoded_fields14m (x : Public) (p : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p) :
    encodeSummed12c x p (.packed13p cert slots) = (encodedFields14m p cert slots).flatten := by
  simp only [encodeSummed12c,encodedFields14m,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.append_assoc]

theorem encoded_widths14m (p : Publication) (cert : Certificate13p) (slots : MergedSlots13p) :
    (encodedFields14m p cert slots).map List.length = fieldWidths14m := by
  have hb : (bytes p.roots.1).length = 32 := by simp [bytes]
  simp only [encodedFields14m,List.map_cons,List.map_nil,field_length12c,
    slotBytes12c,certificateBytes12c,hb,List.length_cons,List.length_nil,fieldWidths14m]

/-- Generic field-slicing arithmetic, by induction on the small field list.
No proof normalizes any concrete byte payload or recurrence. -/
theorem slice_fields14m (fs : List Bytes) (i : Nat) :
    slice fs.flatten ((fs.take i).flatten.length) (fs[i]?.getD []).length =
      fs[i]?.getD [] := by
  induction fs generalizing i with
  | nil => simp [slice]
  | cons f fs ih =>
    cases i with
    | zero => simp [slice,List.take_append]
    | succ i =>
      simp only [List.take_succ_cons,List.flatten_cons,List.length_append,
        List.getElem?_cons_succ]
      simpa only [slice,List.drop_append,List.length_append,
        Nat.add_sub_cancel_left,List.drop_eq_nil_of_le (Nat.le_add_right _ _),
        List.nil_append] using ih i

/-- Concrete byte offsets of all thirteen fields; independent of shape or
canonicality. These locate normalized fields, not their unnormalized inputs. -/
theorem encoded_offsets14m (p : Publication) (cert : Certificate13p) (slots : MergedSlots13p) :
    (List.range 13).map (fun i => ((encodedFields14m p cert slots).take i).flatten.length) =
      [0,16,48,7031,7495,7527,7751,8007,10055,28359,37831,47303,55431] := by
  simp [encodedFields14m,slotBytes12c,certificateBytes12c,bytes,List.range_succ]

theorem encode_slices14m (x : Public) (p : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p) (i : Nat) :
    slice (encodeSummed12c x p (.packed13p cert slots))
      (((encodedFields14m p cert slots).take i).flatten.length)
      (((encodedFields14m p cert slots)[i]?.getD []).length) =
        (encodedFields14m p cert slots)[i]?.getD [] := by
  rw [encoded_fields14m]
  exact slice_fields14m _ i

/-- STATED: the original exact round trip with the same well-formedness,
slotFits and successful-pack hypotheses. No theorem asserts this proposition. -/
def RoundTrip14m : Prop := RoundTrip12c

/-- Residual family 1: scan each fixed region and all 22 opening payloads.
This is precisely the parser's scan, including limb canonicality. -/
def ScanGoal14m (x : Public) (p : Publication) (r : PackResult13p) : Prop :=
  AspisR1.OraclePortCompactDraft.scan (encodeSummed12c x p r)

/-- Residual family 2: 27 logical framed records, including compact/expand
inversion, tags, logical widths and canonicality checks. -/
def SemanticRowsGoal14m (x : Public) (p : Publication) (r : PackResult13p) : Prop :=
  AspisR1.OraclePortCompactDraft.semanticRows 27 0
    (slice (encodeSummed12c x p r) 48 6983) = some (parsedFields12c x p r).semantic

/-- Residual family 3: identity of the encoder's payload normalization.
Node-slot zero padding is intentional and is excluded from this identity. -/
def FieldNormalizationGoal14m (p : Publication) : Prop :=
  field12c 6983 (semanticBytes12c p) = semanticBytes12c p ∧
  field12c 464 (compactWide12c (payload13p p 27)) = compactWide12c (payload13p p 27) ∧
  field12c 32 (payload13p p 28) = payload13p p 28 ∧
  field12c 224 (payload13p p 29) = payload13p p 29 ∧
  field12c 256 (payload13p p 30) = payload13p p 30 ∧
  field12c 2048 (payload13p p 31) = payload13p p 31 ∧
  field12c (22*832) (p.openings.flatMap openingBytes12c) = p.openings.flatMap openingBytes12c ∧
  ∀ q ∈ p.openings,
    field12c 480 q.c1.leaf.payload = q.c1.leaf.payload ∧
    field12c 128 q.c2.leaf.payload = q.c2.leaf.payload ∧
    field12c 128 q.folded.leaf.payload = q.folded.leaf.payload

/- Residual family 3 after encode_slices14m: use shape13p to show normalization
is identity for each original field; for wide fields also prove compact/expand
inversion. The slicing of NORMALIZED stored fields is established above.
No scan, semanticRows, canonicality or field-identity hypothesis is silently
added to RoundTrip14m; it retains exactly RoundTrip12c's hypotheses. -/
#print axioms encoded_fields14m
#print axioms encoded_widths14m
#print axioms slice_fields14m
#print axioms encoded_offsets14m
#print axioms encode_slices14m
end PVSim.Causal
end
