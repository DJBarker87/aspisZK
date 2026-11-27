import AspisFirstBatchModel
import AspisFirstByteCells
import AspisFirstQueryDomain
import AspisFirstBaseQueryView
import AspisSecondContextCells

set_option autoImplicit false
noncomputable section
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft

/-- Canonical limb bounds restrict to any aligned, in-bounds interval. -/
theorem first_canonical_slice (b : Bytes) (hc : canonical b) (a n : Nat)
    (hn : 4*a+4*n ≤ b.length) : canonical (slice b (4*a) (4*n)) := by
  apply (Parser.canonical_slice_iff b (4*a) n hn).mpr
  intro j hj
  have h := hc.2 (a+j) (by simp only [List.mem_range]; omega)
  simpa only [Nat.mul_add] using h

/-- Native opening prefixes, as model bytes, are exactly their parsed occurrence. -/
theorem Join.first_context_record_bytes
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : aspis_r1_cost_probe.verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry) (openings : Slice U8)
    (fc : Join.FoldContext proof p geometry openings) (j : Fin 22) :
    codecModelBytes (Parser.byteSlice openings (j.val*832) 832) = opening parsed j.val := by
  have hw := (AspisOneTx.parseSummed_header _ _ ctx.2.1).2
  rw [FinalRows.fold_context_openings proof p geometry openings fc]
  simp only [codecModelBytes,Parser.byteSlice,Slice.from_val,List.slice,
    List.map_take,List.map_drop,Nat.add_sub_cancel_left]
  change slice (slice (codecModelBytes proof) 10055 (22*832)) (j.val*832) 832 = _
  rw [← hw,Parser.slice_slice _ _ _ _ _ (by have := j.isLt; omega)]
  rfl

/-- Prefix views share the exact bytes of their native record. -/
theorem first_prefix480_bytes (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) :
    codecModelBytes (Array.to_slice (firstQuery480 openings j
      (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j))) =
      (codecModelBytes (Parser.byteSlice openings (j.val*832) 832)).take 480 := by
  simp only [firstQuery480,Array.from_val,Array.to_slice,Slice.from_val,codecModelBytes,
    Parser.byteSlice,List.slice,List.map_take,List.map_drop,Nat.add_sub_cancel_left,
    List.take_take,Nat.min_eq_left (by decide : 480 ≤ 832)]

theorem first_prefix608_bytes (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) :
    codecModelBytes (Array.to_slice (firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j))) =
      (codecModelBytes (Parser.byteSlice openings (j.val*832) 832)).take 608 := by
  simp only [firstQuery608,Array.from_val,Array.to_slice,Slice.from_val,codecModelBytes,
    Parser.byteSlice,List.slice,List.map_take,List.map_drop,Nat.add_sub_cancel_left,
    List.take_take,Nat.min_eq_left (by decide : 608 ≤ 832)]

#print axioms first_canonical_slice
#print axioms Join.first_context_record_bytes
#print axioms first_prefix480_bytes
#print axioms first_prefix608_bytes
end AspisRefine
end
