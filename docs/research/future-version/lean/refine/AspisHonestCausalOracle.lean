import AspisHonestCausalTranscript

/-! Actual ordinary squeeze addresses in the chronological run, and shared
oracle consistency for the entire Program trace (including repeated queries).
Address separation is proved, never assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCausalOracle
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open FS FS2 FS2.Duplex AspisR1
open HonestCausalSchedule HonestCausalTranscript HonestOracle HonestOracleRows
attribute [local instance] Classical.propDecidable

/-- Every answer in a deterministic oracle execution is the answer of that
one oracle, independently of possible address repetitions. -/
theorem answers {I A O : Type} (oracle : I → A) (program : Program I A O) :
    ∀ q ∈ (eval oracle program).1, q.2 = oracle q.1 := by
  induction program with
  | done o => simp [eval]
  | ask i k ih =>
    intro q hq
    simp only [eval, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · exact ih (oracle i) q hq

def address (i : Nat) : Bytes :=
  squeeze (bytes (absorbed (SelectedTranscriptParams.label i)))

theorem ordinary_trace (i : Nat) (hi : i < 40) (h0 : i ≠ 0)
    (h26 : i ≠ 26) (h31 : i ≠ 31) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (payload : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload payload) :
    (eval H (LiteralByteSampler.samp i P m).toProgram).1 =
      [((UnifiedSampler.absorb SelectedTranscriptParams.params i (LiteralTranscript.erasePrefix P) payload).toBytes,
         absorbed (SelectedTranscriptParams.label i)),
       (address i,0),
       (advance (bytes (absorbed (SelectedTranscriptParams.label i))),0)] := by
  rw [LiteralByteSampler.eval_eq]
  change (mapView Addr.toBytes (eval (bounded HonestQueryWords.block)
    (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m)).toProgram)).1 = _
  rw [hm,UnifiedSampler.row_ordinary _ _ i h0 h26 h31,DuplexSamplers.plain_eval]
  have ha : bounded HonestQueryWords.block (UnifiedSampler.absorb SelectedTranscriptParams.params
      i (LiteralTranscript.erasePrefix P) payload) = absorbed (SelectedTranscriptParams.label i) := by
    simp only [bounded, UnifiedSampler.absorb, absorbA, Addr.toBytes_ofBytes]
    exact absorb_answer _ _ _ _ (by
      intro h; have hv := congrArg Fin.val h
      change (SelectedTranscriptParams.label i).val = 255 at hv
      rw [label_value i hi] at hv
      norm_num at hv
      omega)
  rw [ha]
  have hs : bounded HonestQueryWords.block (squeezeA SelectedTranscriptParams.params
      (absorbed (SelectedTranscriptParams.label i))) = 0 := by
    rw [ordinary_absorbed i hi h31]
    simp only [bounded, squeezeA, Addr.toBytes_ofBytes]
    exact ordinary_pair _ _ (by rw [label_value i hi]; omega) 1
  have hx : bounded HonestQueryWords.block (advanceA SelectedTranscriptParams.params
      (absorbed (SelectedTranscriptParams.label i))) = 0 := by
    rw [ordinary_absorbed i hi h31]
    simp only [bounded, advanceA, Addr.toBytes_ofBytes]
    exact ordinary_pair _ _ (by rw [label_value i hi]; omega) 2
  simp only [squeezeA] at hs
  simp only [advanceA] at hx
  simp only [mapView,List.map_cons,List.map_nil,hs,hx,squeezeA,advanceA,
    Addr.toBytes_ofBytes,address]

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message)

/-- The actual second oracle read in a reached ordinary row is its labelled
squeeze address and chosen zero raw block. This includes chi and eta. -/
theorem reached_address (i : Nat) (hi : i < 40) (h0 : i ≠ 0)
    (h26 : i ≠ 26) (h31 : i ≠ 31) :
    (eval H (LiteralByteSampler.samp i (transcript D E stored pub p root c1 c2 v tail i)
      (message D E stored pub p root c1 c2 v tail i)).toProgram).1[1]? = some (address i,0) := by
  obtain ⟨m,hm⟩ : ∃ m, LiteralTranscript.erase
      (message D E stored pub p root c1 c2 v tail i) = .payload m := by
    by_cases h33 : i = 33
    · subst i
      rw [message,AspisR33.message_33]
      obtain ⟨m,hm⟩ := derived_payload stored (transcript D E stored pub p root c1 c2 v tail 33)
      exact ⟨m,congrArg LiteralTranscript.erase hm⟩
    · rw [message,AspisR33.message_off33 D E stored _ i _ h33]
      exact proof_payload p root c1 c2 v tail i h0
  rw [ordinary_trace i hi h0 h26 h31 _ _ m hm]
  rfl

/-- Distinct row indices ordered in time have distinct actual squeeze sites.
The row Program in `chronology` binds the earlier row before the later one. -/
theorem later_address (i j : Nat) (hi : i < 40) (hj : j < 40)
    (iq : i ≠ 31) (jq : j ≠ 31) (hij : i < j) : address i ≠ address j :=
  ordinary_squeeze_distinct i j hi hj iq jq (by omega)

theorem chronology :
    (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
      (proof p root c1 c2 v tail) 40 0 ⟨pub,[]⟩)).1 =
      ((List.range 40).map fun i =>
        (eval H (LiteralByteSampler.samp i (transcript D E stored pub p root c1 c2 v tail i)
          (message D E stored pub p root c1 c2 v tail i)).toProgram).1).flatten := by
  have h := congrArg Prod.fst (AspisR33.rows_eval (AspisR33.protocolR33 D E) stored H pub
      (proof p root c1 c2 v tail) 40 0)
  simp only [Nat.zero_add, ← List.range_eq_range'] at h
  exact h

theorem consistent :
    ∀ q ∈ (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
      (proof p root c1 c2 v tail) 40 0 ⟨pub,[]⟩)).1, q.2 = H q.1 := by
  exact answers H _

#print axioms answers
#print axioms ordinary_trace
#print axioms reached_address
#print axioms later_address
#print axioms chronology
#print axioms consistent
end AspisRefine.HonestCausalOracle
