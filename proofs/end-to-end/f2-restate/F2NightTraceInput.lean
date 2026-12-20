import F2NightCompilerNullifier
import CpTraceAuxPath

/-! Read the compiler input key and salt from the private semantic C1 trace. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.TraceLink
open AspisE2E.WitnessHardnessN1 (Key)

/-- The first eight columns of a private semantic trace row. -/
private def inputTraceRow (c : I1.Compilation) (row : Nat) : Key :=
  fun j => absM31PA ((c.semantic_c1.c1.val[j.val]!).val[row]!)

/-- The first nullifier block absorbs the input key. -/
def traceInputKey (c : I1.Compilation) : Key := inputTraceRow c 412

/-- The second nullifier block absorbs the input salt. -/
def traceInputSalt (c : I1.Compilation) : Key := inputTraceRow c 428

private theorem writerAbsorbRate (w : RW) (p : RP) (block : Usize)
    (node : isNodeBlock block.val = false) (zero : isZeroBlock p.transfer block.val = false)
    (chunk : Array U32 8#usize) (hchunk : schunk w p block = ok chunk)
    (hlen : sclen block = ok 8#usize)
    (b : Array U32 256#usize) (h : rust_writer_chain w p block = ok b)
    (j : Fin 8) : b.val[192 + j.val]! = chunk[j.val]! := by
  unfold rust_writer_chain at h
  rw [node_kind_spec, node] at h
  simp only [bind_ok, Bool.false_eq_true, ite_false] at h
  rw [zero_kind_spec, zero] at h
  simp only [bind_ok, Bool.false_eq_true, ite_false] at h
  obtain ⟨pre, _, h⟩ := I1.bind_returns _ _ _ h
  rw [hchunk] at h
  simp only [bind_ok] at h
  rw [hlen] at h
  simp only [bind_ok] at h
  obtain ⟨ab, hab, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨rounds, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b', hb', hcells⟩ := block_spec pre ab rounds
  have hb : b' = b := Result.ok_injective (hb'.symm.trans h)
  subst b'
  rw [hcells, BlockVal, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 192 + j.val - 192 = j.val by omega, ← Array.getElem!_Nat_eq]
  exact ((sponge_absorb_val chunk 8#usize ab hab).1 j.val j.isLt).trans
    (ite_eq_left (show j.val < (8#usize : Usize).val from j.isLt))

private theorem copyCompiler_inputTrace
    (input : PoolV1PairForestInputNoteWitnessV1) (out : U32)
    (rec : Option PoolV1OutputNoteWitnessV1) (chg : PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (anchor : Array U32 8#usize) (snapshot : PoolV1PairLiveSnapshotV1)
    (c : I1.Compilation)
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    traceInputKey c = absDigestPA input.pair.nullifier_key ∧
      traceInputSalt c = absDigestPA input.pair.salt := by
  obtain ⟨cr, pt, hnew, hparts, _, hcells⟩ :=
    CpTrace.compile_forest_extract input out rec chg pub anchor snapshot c h
  have hblocks := (I2.parts_read platformWord_holds cr.w cr.p pt hparts).2.1
  unfold CopyRecords.new at hnew
  obtain ⟨⟨w, p⟩, hrecords, he⟩ := I1.bind_returns _ _ _ hnew
  cases Result.ok_injective he
  obtain ⟨_, _, _, hk, hs, _⟩ := records_facts input out rec chg snapshot pub.asset w p hrecords
  constructor
  · funext j
    have hw := writerAbsorbRate w p 25#usize (by decide)
      (by cases p.transfer <;> decide) w.sk (by unfold schunk; rfl)
      (by unfold sclen; rfl) _ (hblocks 25#usize (by decide)) j
    have hc := (hcells j.val (by omega)).2 412 (by decide)
    simp only [compiledCellVal, show feeBitOf 1008 412 j.val = none by rfl,
      copyCellSpec, ite_eq_left (show j.val < 16 by omega)] at hc
    change _ = (pt.blocks.val[25]!).val[192 + j.val]!.val at hc
    change (pt.blocks.val[25]!).val[192 + j.val]! = w.sk[j.val]! at hw
    simp only [traceInputKey, inputTraceRow, absDigestPA, absM31PA, hc, hw, hk]
  · funext j
    have hw := writerAbsorbRate w p 26#usize (by decide)
      (by cases p.transfer <;> decide) w.salt (by unfold schunk; rfl)
      (by unfold sclen; rfl) _ (hblocks 26#usize (by decide)) j
    have hc := (hcells j.val (by omega)).2 428 (by decide)
    simp only [compiledCellVal, show feeBitOf 1008 428 j.val = none by rfl,
      copyCellSpec, ite_eq_left (show j.val < 16 by omega)] at hc
    change _ = (pt.blocks.val[26]!).val[192 + j.val]!.val at hc
    change (pt.blocks.val[26]!).val[192 + j.val]! = w.salt[j.val]! at hw
    simp only [traceInputSalt, inputTraceRow, absDigestPA, absM31PA, hc, hw, hs]

/-- Any successful invocation producing this compilation agrees on its input
key and salt after M31 abstraction. -/
theorem compiledInput_trace (payment : I3.Payment32) (c : I1.Compilation)
    (input : PoolV1PairForestInputNoteWitnessV1) (h : CompiledFromInput payment c input) :
    traceInputKey c = absDigestPA input.pair.nullifier_key ∧
      traceInputSalt c = absDigestPA input.pair.salt := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, rfl, hc⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lane, hcopy⟩ :=
      compile_transfer_checks p w ctx s c hc
    exact copyCompiler_inputTrace _ _ _ _ _ lane _ _ hcopy
  | Withdrawal p =>
    obtain ⟨w, ctx, s, rfl, hc⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lane, hcopy⟩ :=
      compile_withdrawal_checks p w ctx s c hc
    exact copyCompiler_inputTrace _ _ _ _ _ lane _ _ hcopy

/-- The compiler return alone supplies the matching trace-based nullifier. -/
theorem compileReturn32_trace_nullifier (payment : I3.Payment32) (c : I1.Compilation)
    (h : I3.CompileReturn32 payment c) :
    (Compile.semanticView (I3.publicOf32 payment c)).nullifier =
      AspisE2E.F2Fac.wordsOf (R0P.nullifierHash (traceInputKey c) (traceInputSalt c)) := by
  obtain ⟨input, hi⟩ := (compileReturn32_input payment c).mp h
  rw [(compiledInput_trace payment c input hi).1, (compiledInput_trace payment c input hi).2]
  exact compiler_nullifier_words payment c input hi

#print axioms compiledInput_trace
#print axioms compileReturn32_trace_nullifier

end AspisE2E.F2Night
