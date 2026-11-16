import AspisGeometryNoWrap
import AspisCodecQM31

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

def firstRawWord (q : Array U8 608#usize) (n : Nat) : U32 :=
  core.num.U32.from_le_bytes (Array.make 4#usize
    [q.val.getD n 0#u8,q.val.getD (n+1) 0#u8,
     q.val.getD (n+2) 0#u8,q.val.getD (n+3) 0#u8])

def firstRawK (q : Array U8 608#usize) (n : Nat) : aspis_core.field.QM31 :=
  ⟨⟨firstRawWord q n,firstRawWord q (n+4)⟩,
   ⟨firstRawWord q (n+8),firstRawWord q (n+12)⟩⟩

def firstRawBytes (q : Array U8 608#usize) (n : Nat) : Slice U8 :=
  Slice.from [q.val.getD (n+0) 0#u8,q.val.getD (n+1) 0#u8,q.val.getD (n+2) 0#u8,q.val.getD (n+3) 0#u8,q.val.getD (n+4) 0#u8,q.val.getD (n+5) 0#u8,q.val.getD (n+6) 0#u8,q.val.getD (n+7) 0#u8,q.val.getD (n+8) 0#u8,q.val.getD (n+9) 0#u8,q.val.getD (n+10) 0#u8,q.val.getD (n+11) 0#u8,q.val.getD (n+12) 0#u8,q.val.getD (n+13) 0#u8,q.val.getD (n+14) 0#u8,q.val.getD (n+15) 0#u8] (by scalar_tac)

/-- Exact raw word read on every in-bounds address, without a canonicality
hypothesis. The three wrapping additions are proved not to wrap. -/
theorem first_scanned_word (q : Array U8 608#usize) (n : Usize)
    (hn : n.val+3 < 608) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call
      q n = Result.ok (firstRawWord q n.val) := by
  have ha (k : Usize) (hk : k.val ≤ 3) :
      (Usize.wrapping_add n k).val = n.val+k.val := by
    apply geometry_small_add
    omega
  have lr : q.val.length = 608 := by simp
  simp (disch := omega) [Aeneas.Std.lift,bind_lift,bind_ok,List.getElem?_eq_getElem,aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call,
    Array.index_usize,ha 1#usize (by decide),ha 2#usize (by decide),ha 3#usize (by decide),
    hn,show n.val < q.val.length by omega,show n.val+1 < q.val.length by omega,
    show n.val+2 < q.val.length by omega,show n.val+3 < q.val.length by omega,
    firstRawWord,List.getD]

/-- Exact raw four-limb reader. Caller address bound is the array domain;
no scan or canonicality fact is assumed for this representation theorem. -/
theorem first_scanned_k (q : Array U8 608#usize) (n : Usize)
    (hn : n.val+15 < 608) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q n =
      Result.ok (firstRawK q n.val) := by
  have ha (k : Usize) (hk : k.val ≤ 12) :
      (Usize.wrapping_add n k).val = n.val+k.val := by
    apply geometry_small_add
    omega
  have h4 := ha 4#usize (by decide)
  have h8 := ha 8#usize (by decide)
  have h12 := ha 12#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at h4 h8 h12
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k
  simp only [bind_lift,first_scanned_word q n (by omega),bind_ok,
    first_scanned_word q (Usize.wrapping_add n 4#usize) (by rw [h4]; omega),
    first_scanned_word q (Usize.wrapping_add n 8#usize) (by rw [h8]; omega),
    first_scanned_word q (Usize.wrapping_add n 12#usize) (by rw [h12]; omega),h4,h8,h12]
  rfl

noncomputable def firstCheckedK (x : aspis_core.field.QM31) : Option aspis_core.field.QM31 := by
  classical
  exact if CanonQM31 x then some x else none

/-- Checked sixteen-byte decoder with symbolic word values kept opaque. -/
theorem first_decoder_sixteen (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : U8) :
    aspis_core.field.QM31.from_le_bytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      Result.ok (firstCheckedK ⟨⟨(core.num.U32.from_le_bytes (codecArray4 b0 b1 b2 b3)),(core.num.U32.from_le_bytes (codecArray4 b4 b5 b6 b7))⟩,⟨(core.num.U32.from_le_bytes (codecArray4 b8 b9 b10 b11)),(core.num.U32.from_le_bytes (codecArray4 b12 b13 b14 b15))⟩⟩) := by
  classical
  rw [qm31_from_le_bytes_halves,cm31_from_le_bytes_words,cm31_from_le_bytes_words]
  simp only [aspis_core.field.M31.from_le_bytes,bind_lift]
  generalize (core.num.U32.from_le_bytes (codecArray4 b0 b1 b2 b3)) = a
  generalize (core.num.U32.from_le_bytes (codecArray4 b4 b5 b6 b7)) = b
  generalize (core.num.U32.from_le_bytes (codecArray4 b8 b9 b10 b11)) = c
  generalize (core.num.U32.from_le_bytes (codecArray4 b12 b13 b14 b15)) = d
  by_cases ha : a ≥ aspis_core.field.P <;>
    by_cases hb : b ≥ aspis_core.field.P <;>
    by_cases hc : c ≥ aspis_core.field.P <;>
    by_cases hd : d ≥ aspis_core.field.P <;>
    (simp only [ge_iff_le,UScalar.le_equiv,aspis_core.field.P,UScalar.ofNatCore_val_eq] at ha hb hc hd
     simp (disch := omega) [firstCheckedK,CanonQM31,CanonCM31,CanonM31,
       ha,hb,hc,hd,UScalar.le_equiv,aspis_core.field.P,AspisV8R15.ExactTowerBase.P])

/-- Same bytes, checked decoder: canonical raw limbs are exactly its success
condition. No in-bounds hypothesis is needed for this byte-list identity. -/
theorem first_scanned_decoder (q : Array U8 608#usize) (n : Nat) :
    aspis_core.field.QM31.from_le_bytes (firstRawBytes q n) =
      Result.ok (firstCheckedK (firstRawK q n)) := by
  simpa only [firstRawBytes,firstRawK,firstRawWord,codecSlice16,codecArray4,
    Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,Array.make] using first_decoder_sixteen
    (q.val.getD (n+0) 0#u8) (q.val.getD (n+1) 0#u8) (q.val.getD (n+2) 0#u8) (q.val.getD (n+3) 0#u8) (q.val.getD (n+4) 0#u8) (q.val.getD (n+5) 0#u8) (q.val.getD (n+6) 0#u8) (q.val.getD (n+7) 0#u8) (q.val.getD (n+8) 0#u8) (q.val.getD (n+9) 0#u8) (q.val.getD (n+10) 0#u8) (q.val.getD (n+11) 0#u8) (q.val.getD (n+12) 0#u8) (q.val.getD (n+13) 0#u8) (q.val.getD (n+14) 0#u8) (q.val.getD (n+15) 0#u8)

#print axioms first_scanned_word
#print axioms first_scanned_k
#print axioms first_decoder_sixteen
#print axioms first_scanned_decoder
end AspisRefine
