import AspisFirstOpeningCells

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft

/-- Canonicality of the whole 608-byte initial region is supplied by the
unchanged summed parser. -/
theorem first_context_prefix_canonical
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : FoldContext proof p geometry openings) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) :
    canonical (codecModelBytes (Array.to_slice (firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)))) := by
  rw [first_prefix608_bytes openings hlen j,first_context_record_bytes D X pub proof H mpub parsed p g q i ctx geometry openings fc]
  have hs := (Parser.parseSummed_some_iff _ _).mp ctx.2.1
  have h := (hs.2.1.2.2.2 j.val (List.mem_range.mpr j.isLt)).1
  simpa only [opening,hs.2.2.2,slice,List.drop_zero] using h

/-- Restrict a canonical native byte interval at an aligned address. -/
theorem first_native_cell_canonical (b : Slice U8) (hc : canonical (codecModelBytes b))
    (a count : Nat) (h : a+4*count ≤ b.val.length) (aligned : a%4=0) :
    canonical (codecModelBytes (Parser.byteSlice b a (4*count))) := by
  have ea : 4*(a/4) = a := by omega
  have hh := first_canonical_slice (codecModelBytes b) hc (a/4) count
    (by simp only [codecModelBytes,List.length_map]; omega)
  rw [ea] at hh
  simpa only [codecModelBytes,Parser.byteSlice,Slice.from_val,slice,List.map_take,List.map_drop] using hh

/-- All native initial scans and strict model cells, at the physical addresses.
This is an input representation result; it asserts no fold equation. -/
theorem first_native_initial_cells (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22)
    (hc : canonical (codecModelBytes (Array.to_slice (firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j))))) :
    let base := firstQuery480 openings j (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)
    let ext := firstQuery608 openings j (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)
    FirstBaseScan base ∧ (∀ w : Fin 3, FirstExtensionScan ext w.val) ∧
    (∀ a : Fin 26, ∀ s : Fin 4, ExactLeafFieldCodec.decodeM31
      (codecModelBytes (Array.to_slice (firstBaseBytes4 base (120*s.val+4*a.val)))) =
        some ((firstBaseLaneWord base a s).val : AspisV8R15.ExactTowerBase.M31Exact)) ∧
    (∀ w : Fin 3, ∀ s : Fin 4, ExactLeafFieldCodec.decodeQM31
      (codecModelBytes (firstRawBytes ext (firstExtensionOffset w.val s.val))) =
        some (absQM31 (firstExtensionK ext w.val s))) := by
  dsimp only
  let base := firstQuery480 openings j (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)
  let ext := firstQuery608 openings j (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)
  have hbase : canonical (codecModelBytes (Array.to_slice base)) := by
    have hh := first_native_cell_canonical (Array.to_slice ext) hc 0 120 (by simp [ext]) (by decide)
    simpa only [base,ext,firstQuery480,firstQuery608,Array.to_slice,Array.from_val,
      Parser.byteSlice,Slice.from_val,List.drop_zero,List.take_take,Nat.reduceMul,
      Nat.min_eq_left (by decide : 480 ≤ 608)] using hh
  have cb (a : Fin 26) (s : Fin 4) :
      canonical (codecModelBytes (Array.to_slice (firstBaseBytes4 base (120*s.val+4*a.val)))) := by
    rw [first_base_bytes_slice _ _ (by have := a.isLt;have := s.isLt;omega)]
    exact first_native_cell_canonical (Array.to_slice base) hbase _ 1
      (by have := a.isLt;have := s.isLt;simp;omega) (by omega)
  have ce (w : Fin 3) (s : Fin 4) :
      canonical (codecModelBytes (firstRawBytes ext (firstExtensionOffset w.val s.val))) := by
    have bound : firstExtensionOffset w.val s.val+16 ≤ 608 := by
      unfold firstExtensionOffset
      split <;> have := w.isLt <;> have := s.isLt <;> omega
    have aligned : firstExtensionOffset w.val s.val%4=0 := by
      unfold firstExtensionOffset
      split <;> omega
    rw [first_raw_bytes_slice _ _ bound]
    exact first_native_cell_canonical (Array.to_slice ext) hc _ 4 (by simpa using bound) aligned
  exact ⟨fun a s => (first_base_cell_model base _ (cb a s)).1,
    fun w s => (first_extension_cell_model ext _ (ce w s)).1,
    fun a s => (first_base_cell_model base _ (cb a s)).2,
    fun w s => (first_extension_cell_model ext _ (ce w s)).2⟩

#print axioms first_context_prefix_canonical
#print axioms first_native_cell_canonical
#print axioms first_native_initial_cells
end AspisRefine.Join
end
