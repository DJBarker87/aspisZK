import Basis
import Multiply

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

open scoped Classical

def atByte (b : Slice U8) (i : ℕ) := b.val[i]?.getD (0#u8)
def chunk (b : Slice U8) (i : ℕ) :=
  core.num.U32.from_le_bytes (Array.make 4#usize
    [atByte b i, atByte b (i+1), atByte b (i+2), atByte b (i+3)])

theorem chunk_val (b : Slice U8) (i : ℕ) :
    (chunk b i).val = Payload.word (bytes b.val) i := by
  have hv (j : ℕ) : (atByte b j).val = ((bytes b.val)[j]?.getD 0).toNat := by
    simp only [atByte,bytes,List.getElem?_map]
    cases b.val[j]? with
    | some x => exact (byte_val x).symm
    | none => rfl
  rw [chunk,codec_u32_from_le_bytes]
  simp [Payload.word,bytes,byte_val,hv]

theorem slice_at (b : Slice U8) (i : Usize) (hi : i.val < b.val.length) :
    Slice.index_usize b i = Result.ok (atByte b i.val) := by
  simp [Slice.index_usize,atByte,List.getElem?_eq_getElem hi]

theorem limbs_check (x : Quintic) :
    Quintic.from_limbs x = Result.ok (if CanonF x then some x else none) := by
  have ep : P_U32.val = p := by rw [P_U32]; rfl
  by_cases h : CanonF x <;> simp only [h,↓reduceIte] <;>
    simp only [Quintic.from_limbs,idx0,idx1,idx2,idx3,idx4,bind_ok,UScalar.lt_equiv,
      ep,CanonF,CanonM31] at * <;> split_ifs <;> tauto

def unpack (b : Slice U8) : Quintic :=
  five (chunk b 0) (chunk b 4) (chunk b 8) (chunk b 12) (chunk b 16)

theorem f_parse (b : Slice U8) (h : b.val.length = 20) :
    Quintic.from_le_bytes b = Result.ok (if CanonF (unpack b) then some (unpack b) else none) := by
  have len : Slice.len b = 20#usize := by apply UScalar.val_eq_imp; exact h
  rw [← limbs_check]
  simp only [Quintic.from_le_bytes,len,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    slice_at b 0#usize (by rw [h]; simp),
    slice_at b 1#usize (by rw [h]; simp),
    slice_at b 2#usize (by rw [h]; simp),
    slice_at b 3#usize (by rw [h]; simp),
    slice_at b 4#usize (by rw [h]; simp),
    slice_at b 5#usize (by rw [h]; simp),
    slice_at b 6#usize (by rw [h]; simp),
    slice_at b 7#usize (by rw [h]; simp),
    slice_at b 8#usize (by rw [h]; simp),
    slice_at b 9#usize (by rw [h]; simp),
    slice_at b 10#usize (by rw [h]; simp),
    slice_at b 11#usize (by rw [h]; simp),
    slice_at b 12#usize (by rw [h]; simp),
    slice_at b 13#usize (by rw [h]; simp),
    slice_at b 14#usize (by rw [h]; simp),
    slice_at b 15#usize (by rw [h]; simp),
    slice_at b 16#usize (by rw [h]; simp),
    slice_at b 17#usize (by rw [h]; simp),
    slice_at b 18#usize (by rw [h]; simp),
    slice_at b 19#usize (by rw [h]; simp),
    bind_ok,bind_lift,UScalar.ofNatCore_val_eq]
  rfl

theorem unpack_value (b : Slice U8) :
    absF (unpack b) = readF (bytes b.val) 0 := by
  rw [read_five,unpack,abs_five]
  simp only [absM31,chunk_val]

theorem unpack_ok (b : Slice U8) :
    CanonF (unpack b) ↔ ∀ i < 5, Payload.word (bytes b.val) (4*i) < p := by
  change ((chunk b 0).val < p ∧ (chunk b 4).val < p ∧ (chunk b 8).val < p ∧ (chunk b 12).val < p ∧ (chunk b 16).val < p) ↔ _
  simp only [chunk_val]
  constructor
  · rintro ⟨a,c,d,e,f⟩ i hi
    interval_cases i <;> assumption
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

theorem f_decode (b : Slice U8) :
    ∃ r, Quintic.from_le_bytes b = Result.ok r ∧
      r.map absF = (if wordsOK (bytes b.val) 20 then some (readF (bytes b.val) 0) else none) ∧
      ∀ x, r = some x → CanonF x := by
  by_cases h : b.val.length = 20
  · have hw : wordsOK (bytes b.val) 20 ↔ CanonF (unpack b) :=
      ⟨fun a => (unpack_ok b).mpr a.2, fun a => ⟨by simp [bytes,h],(unpack_ok b).mp a⟩⟩
    refine ⟨_,f_parse b h,?_,?_⟩
    · simp only [hw]
      split <;> simp only [Option.map_some,Option.map_none,unpack_value]
    · split <;> simp_all
  · have hw : ¬ wordsOK (bytes b.val) 20 := fun w => h (by simpa [bytes] using w.1)
    have hn : Slice.len b ≠ 20#usize := fun eq => h (congrArg UScalar.val eq)
    exact ⟨none,by simp [Quintic.from_le_bytes,hn],by simp [hw],by simp⟩

#print axioms chunk_val
#print axioms slice_at
#print axioms limbs_check
#print axioms f_parse
#print axioms unpack_value
#print axioms unpack_ok
#print axioms f_decode
end
end V2.Refine
