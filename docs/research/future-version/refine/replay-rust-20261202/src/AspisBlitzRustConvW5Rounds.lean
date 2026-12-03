import AspisBlitzRustConvW2Semantic
import AspisBlitzRustConvW4Begin

/-! Rows 15 to 24 of the semantic transcript: native success of the ten
unrolled `semantic_rounds` calls from the per-round converse.  The record
readers and the model boundary equations are explicit hypotheses (they are
what model acceptance must supply); nothing about a native result is
assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW5
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisRefine
open AspisRefine.Semantic AspisRefine.SemanticTranscript
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- Reader data for one semantic round record (readers only; no round result). -/
structure RoundIn (p : r1_wire.Prefix) (row : U8) where
  vr : r1_wire.ValidatedRecord
  a : Array aspis_core.field.QM31 28#usize
  hvr : r1_wire.Prefix.validated_record p row = .ok (.Ok vr)
  ha : r1_wire.ValidatedRecord.decode_k 28#usize vr 0#usize = .ok (.Ok a)
  ca : ∀ j, CanonQM31 (arrayAt a j)

def RoundIn.bnd {p : r1_wire.Prefix} {row : U8} (R : RoundIn p row) :=
  (semanticPolynomial R.a).eval 0 + (semanticPolynomial R.a).eval 1

def RoundIn.val {p : r1_wire.Prefix} {row : U8} (H : Oracle) (t : T) (R : RoundIn p row) :=
  (semanticPolynomial R.a).eval (R0P.SemSource.qm31Sample
    (step H (H (AspisR1.RawTranscriptFrameBytes.absorb
      (FinalRows.stateOfBytes t.state) R.vr.row.val (codecModelBytes R.vr.framed)))).1)

def RoundIn.nxt {p : r1_wire.Prefix} {row : U8} (H : Oracle) (t : T) (R : RoundIn p row) : T :=
  next H t R.vr.row R.vr.framed

theorem round_step (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (alpha : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31)
    (cr : CanonQM31 running) (i : Usize) (hi : i.val < 10) (row : U8)
    (hrow : 15 + i.val = row.val) (R : RoundIn p row)
    (valid : row.val < 25) (ordered : t.next_row = row) (boundary : R.bnd = absQM31 running) :
    ∃ running' alpha',
      r1_semantic.semantic_round (dig H) p t alpha running i =
        .ok (.Ok (running',alpha',R.nxt H t)) ∧
      CanonQM31 running' ∧ absQM31 running' = R.val H t := by
  have hrow0 : U8.wrapping_add 15#u8 (UScalar.cast .U8 i) = row := by
    apply UScalar.val_eq_imp
    simp only [U8.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.size_def,
      UScalarTy.U8_numBits_eq,show (15#u8).val = 15 from rfl]
    omega
  have hrow' : R.vr.row = row := congrArg r1_wire.ValidatedRecord.row
    (validated_record_success p row R.vr R.hvr)
  obtain ⟨running',alpha',q,hs,cr',_,_,_,ev,eq⟩ := AspisBlitzRustConvW2.semantic_round_converse H p t alpha running cr i hi
    R.vr R.a (by rw [hrow0]; exact R.hvr) R.ha R.ca (by rw [hrow']; exact valid)
    (hrow'.trans ordered.symm) boundary
  refine ⟨running',alpha',hs,cr',?_⟩
  rw [ev,eq]
  rfl

theorem nxt_order {p : r1_wire.Prefix} {row : U8} (H : Oracle) (t : T) (R : RoundIn p row)
    (ordered : t.next_row = row) (row' : U8) (h : U8.wrapping_add row 1#u8 = row') :
    (R.nxt H t).next_row = row' := by
  change U8.wrapping_add t.next_row 1#u8 = row'
  rw [ordered]
  exact h

theorem semantic_rounds_converse (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (start : t.next_row = 15#u8)
    (vr14 : r1_wire.ValidatedRecord)
    (hvr14 : r1_wire.Prefix.validated_record p 14#u8 = .ok (.Ok vr14))
    (r0 : Array aspis_core.field.QM31 1#usize)
    (hr0 : r1_wire.ValidatedRecord.decode_k 1#usize vr14 0#usize = .ok (.Ok r0))
    (running0 : aspis_core.field.QM31)
    (hrun0 : Array.index_usize r0 0#usize = .ok running0) (crun : CanonQM31 running0)
    (R0 : RoundIn p 15#u8)
    (R1 : RoundIn p 16#u8)
    (R2 : RoundIn p 17#u8)
    (R3 : RoundIn p 18#u8)
    (R4 : RoundIn p 19#u8)
    (R5 : RoundIn p 20#u8)
    (R6 : RoundIn p 21#u8)
    (R7 : RoundIn p 22#u8)
    (R8 : RoundIn p 23#u8)
    (R9 : RoundIn p 24#u8)
    (t1 : T) (ht1 : t1 = R0.nxt H t)
    (t2 : T) (ht2 : t2 = R1.nxt H t1)
    (t3 : T) (ht3 : t3 = R2.nxt H t2)
    (t4 : T) (ht4 : t4 = R3.nxt H t3)
    (t5 : T) (ht5 : t5 = R4.nxt H t4)
    (t6 : T) (ht6 : t6 = R5.nxt H t5)
    (t7 : T) (ht7 : t7 = R6.nxt H t6)
    (t8 : T) (ht8 : t8 = R7.nxt H t7)
    (t9 : T) (ht9 : t9 = R8.nxt H t8)
    (t10 : T) (ht10 : t10 = R9.nxt H t9)
    (b0 : R0.bnd = absQM31 running0)
    (b1 : R1.bnd = R0.val H t)
    (b2 : R2.bnd = R1.val H t1)
    (b3 : R3.bnd = R2.val H t2)
    (b4 : R4.bnd = R3.val H t3)
    (b5 : R5.bnd = R4.val H t4)
    (b6 : R6.bnd = R5.val H t5)
    (b7 : R7.bnd = R6.val H t6)
    (b8 : R8.bnd = R7.val H t7)
    (b9 : R9.bnd = R8.val H t8)
    : ∃ running10 alpha10,
      r1_semantic.semantic_rounds (dig H) p t = .ok (.Ok (running10,alpha10,t10)) ∧
      CanonQM31 running10 := by
  have o0 : t.next_row = 15#u8 := start
  have o1 : t1.next_row = 16#u8 := by rw [ht1]; exact nxt_order H t R0 o0 16#u8 (by decide)
  have o2 : t2.next_row = 17#u8 := by rw [ht2]; exact nxt_order H t1 R1 o1 17#u8 (by decide)
  have o3 : t3.next_row = 18#u8 := by rw [ht3]; exact nxt_order H t2 R2 o2 18#u8 (by decide)
  have o4 : t4.next_row = 19#u8 := by rw [ht4]; exact nxt_order H t3 R3 o3 19#u8 (by decide)
  have o5 : t5.next_row = 20#u8 := by rw [ht5]; exact nxt_order H t4 R4 o4 20#u8 (by decide)
  have o6 : t6.next_row = 21#u8 := by rw [ht6]; exact nxt_order H t5 R5 o5 21#u8 (by decide)
  have o7 : t7.next_row = 22#u8 := by rw [ht7]; exact nxt_order H t6 R6 o6 22#u8 (by decide)
  have o8 : t8.next_row = 23#u8 := by rw [ht8]; exact nxt_order H t7 R7 o7 23#u8 (by decide)
  have o9 : t9.next_row = 24#u8 := by rw [ht9]; exact nxt_order H t8 R8 o8 24#u8 (by decide)
  obtain ⟨run1,al1,hs0,c1,v1⟩ := round_step H p t (Array.repeat 10#usize aspis_core.field.QM31.ZERO) running0 crun 0#usize (by scalar_tac) 15#u8 (by scalar_tac) R0 (by decide) o0 b0
  obtain ⟨run2,al2,hs1,c2,v2⟩ := round_step H p t1 al1 run1 c1 1#usize (by scalar_tac) 16#u8 (by scalar_tac) R1 (by decide) o1 (b1.trans v1.symm)
  obtain ⟨run3,al3,hs2,c3,v3⟩ := round_step H p t2 al2 run2 c2 2#usize (by scalar_tac) 17#u8 (by scalar_tac) R2 (by decide) o2 (b2.trans v2.symm)
  obtain ⟨run4,al4,hs3,c4,v4⟩ := round_step H p t3 al3 run3 c3 3#usize (by scalar_tac) 18#u8 (by scalar_tac) R3 (by decide) o3 (b3.trans v3.symm)
  obtain ⟨run5,al5,hs4,c5,v5⟩ := round_step H p t4 al4 run4 c4 4#usize (by scalar_tac) 19#u8 (by scalar_tac) R4 (by decide) o4 (b4.trans v4.symm)
  obtain ⟨run6,al6,hs5,c6,v6⟩ := round_step H p t5 al5 run5 c5 5#usize (by scalar_tac) 20#u8 (by scalar_tac) R5 (by decide) o5 (b5.trans v5.symm)
  obtain ⟨run7,al7,hs6,c7,v7⟩ := round_step H p t6 al6 run6 c6 6#usize (by scalar_tac) 21#u8 (by scalar_tac) R6 (by decide) o6 (b6.trans v6.symm)
  obtain ⟨run8,al8,hs7,c8,v8⟩ := round_step H p t7 al7 run7 c7 7#usize (by scalar_tac) 22#u8 (by scalar_tac) R7 (by decide) o7 (b7.trans v7.symm)
  obtain ⟨run9,al9,hs8,c9,v9⟩ := round_step H p t8 al8 run8 c8 8#usize (by scalar_tac) 23#u8 (by scalar_tac) R8 (by decide) o8 (b8.trans v8.symm)
  obtain ⟨run10,al10,hs9,c10,v10⟩ := round_step H p t9 al9 run9 c9 9#usize (by scalar_tac) 24#u8 (by scalar_tac) R9 (by decide) o9 (b9.trans v9.symm)
  refine ⟨run10,al10,?_,c10⟩
  rw [← ht1] at hs0
  rw [← ht2] at hs1
  rw [← ht3] at hs2
  rw [← ht4] at hs3
  rw [← ht5] at hs4
  rw [← ht6] at hs5
  rw [← ht7] at hs6
  rw [← ht8] at hs7
  rw [← ht9] at hs8
  rw [← ht10] at hs9
  unfold r1_semantic.semantic_rounds
  simp! only [hvr14,hr0,hrun0,hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7,hs8,hs9,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,uncurry]

#check semantic_rounds_converse
#print axioms semantic_rounds_converse
end AspisBlitzRustConvW5
end
