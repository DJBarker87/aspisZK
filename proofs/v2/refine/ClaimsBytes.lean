import ClaimsWords
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict

theorem claims_encoding (x y : Decic) :
    ∃ data, claims_bytes_g x y = Result.ok data ∧ bytes data.val = encPair x ++ encPair y := by
  obtain ⟨l,el,hl⟩ := g_encode x
  obtain ⟨r,er,hr⟩ := g_encode y
  simp [claims_bytes_g,el,er,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,core.slice.Slice.copy_from_slice,
    Aeneas.Std.lift,Slice.len,Slice.length,List.slice]
  have first := put_next [] l.val 0 40 40 rfl (by simp)
  simp only [List.nil_append,Nat.reduceAdd] at first
  change bytes (List.setSlice! (List.setSlice! (List.replicate 80 0#u8) 0 l.val) 40 r.val) = _
  rw [first,put_tail l.val r.val 40 40 (by simp) (by simp),encPair,encPair,← hl,← hr]
  exact List.map_append

theorem claims_read (x y : Decic) (hx : CanonG x) (hy : CanonG y)
    (data : Array U8 80#usize) (e : claims_bytes_g x y = Result.ok data) :
    wordsOK (bytes data.val) 80 ∧ readG (bytes data.val) 0 = absG x ∧
      readG (bytes data.val) 1 = absG y := by
  obtain ⟨d,ed,vd⟩ := claims_encoding x y
  rw [e,Result.ok.injEq] at ed
  subst d
  rw [vd]
  exact claim_words _ _ hx hy

#print axioms claims_encoding
#print axioms claims_read
end
end V2.Refine
