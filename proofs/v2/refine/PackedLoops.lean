import PackedRead
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem bytes_length (l : List U8) : (bytes l).length = l.length := List.length_map byte

theorem group_pairs (a w : U64) :
    clean (a ||| w ||| plusPair w) ↔ clean a ∧ (clean w ∧ clean (plusPair w)) := by
  simp only [clean_or,and_assoc]

def mark8 (b : Slice U8) := packedAt b 0 ||| plusPair (packedAt b 0)

theorem mark8_ok (b : Slice U8) (h : b.val.length = 8) :
    clean (mark8 b) ↔ wordsOK (bytes b.val) 8 := by
  simp only [mark8,clean_or (packedAt b 0) (plusPair (packedAt b 0)),checked_pair,wordsOK,bytes_length,h,true_and]
  constructor
  · intro ok i hi
    change i < 2 at hi
    rcases ok with ⟨a,c⟩
    interval_cases i <;> assumption
  · intro all
    exact ⟨all 0 (by decide),all 1 (by decide)⟩

theorem scan8_body (b : Slice U8) (xs : List (Slice U8)) (rem : Slice U8) (bad : U64)
    (h : b.val.length = 8) :
    scan_words_canonical_loop1.body ⟨b::xs,rem⟩ bad =
      Result.ok (ControlFlow.cont (⟨xs,rem⟩,bad ||| mark8 b)) := by
  simp only [scan_words_canonical_loop1.body,core.slice.iter.IteratorChunksExact.next,
    bind_ok,Aeneas.Std.uncurry,bind_lift,
    slice_at b 0#usize (by rw [h]; simp),
    slice_at b 1#usize (by rw [h]; simp),
    slice_at b 2#usize (by rw [h]; simp),
    slice_at b 3#usize (by rw [h]; simp),
    slice_at b 4#usize (by rw [h]; simp),
    slice_at b 5#usize (by rw [h]; simp),
    slice_at b 6#usize (by rw [h]; simp),
    slice_at b 7#usize (by rw [h]; simp),
    UScalar.ofNatCore_val_eq]
  rfl

theorem scan8_loop (xs : List (Slice U8)) (rem : Slice U8) (bad : U64)
    (size : ∀ b ∈ xs, b.val.length = 8) :
    ∃ m, scan_words_canonical_loop1 ⟨xs,rem⟩ bad = Result.ok m ∧
      (clean m ↔ clean bad ∧ ∀ b ∈ xs, wordsOK (bytes b.val) 8) := by
  induction xs generalizing bad with
  | nil =>
    refine ⟨bad,?_,by simp⟩
    unfold scan_words_canonical_loop1
    rw [loop]
    simp only [scan_words_canonical_loop1.body,core.slice.iter.IteratorChunksExact.next,
      bind_ok,Aeneas.Std.uncurry]
  | cons b xs ih =>
    have h := size b (by simp)
    obtain ⟨m,tail,ok⟩ := ih (bad ||| mark8 b) (fun c e => size c (by simp [e]))
    refine ⟨m,?_,by simp [ok,clean_or,mark8_ok b h,and_assoc]⟩
    unfold scan_words_canonical_loop1 at tail ⊢
    rw [loop]
    simp only [scan8_body _ _ _ _ h,bind_ok]
    exact tail

def mark32 (b : Slice U8) := packedAt b 0 ||| plusPair (packedAt b 0) |||
    packedAt b 8 ||| plusPair (packedAt b 8) |||
    packedAt b 16 ||| plusPair (packedAt b 16) |||
    packedAt b 24 ||| plusPair (packedAt b 24)

theorem mark32_ok (b : Slice U8) (h : b.val.length = 32) :
    clean (mark32 b) ↔ wordsOK (bytes b.val) 32 := by
  simp only [mark32,group_pairs,clean_or (packedAt b 0) (plusPair (packedAt b 0)),checked_pair,wordsOK,bytes_length,h,true_and]
  constructor
  · intro ok i hi
    change i < 8 at hi
    rcases ok with ⟨⟨⟨⟨a,c⟩,d,e⟩,f,g⟩,j,k⟩
    interval_cases i <;> assumption
  · intro all
    exact ⟨⟨⟨⟨all 0 (by decide),all 1 (by decide)⟩,all 2 (by decide),all 3 (by decide)⟩,
      all 4 (by decide),all 5 (by decide)⟩,all 6 (by decide),all 7 (by decide)⟩

theorem scan32_body (b : Slice U8) (xs : List (Slice U8)) (rem : Slice U8) (bad : U64)
    (h : b.val.length = 32) :
    scan_words_canonical_loop0.body ⟨b::xs,rem⟩ bad =
      Result.ok (ControlFlow.cont (⟨xs,rem⟩,bad ||| mark32 b)) := by
  simp only [scan_words_canonical_loop0.body,core.slice.iter.IteratorChunksExact.next,
    bind_ok,Aeneas.Std.uncurry,bind_lift,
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
    slice_at b 20#usize (by rw [h]; simp),
    slice_at b 21#usize (by rw [h]; simp),
    slice_at b 22#usize (by rw [h]; simp),
    slice_at b 23#usize (by rw [h]; simp),
    slice_at b 24#usize (by rw [h]; simp),
    slice_at b 25#usize (by rw [h]; simp),
    slice_at b 26#usize (by rw [h]; simp),
    slice_at b 27#usize (by rw [h]; simp),
    slice_at b 28#usize (by rw [h]; simp),
    slice_at b 29#usize (by rw [h]; simp),
    slice_at b 30#usize (by rw [h]; simp),
    slice_at b 31#usize (by rw [h]; simp),
    UScalar.ofNatCore_val_eq]
  rfl

theorem scan32_loop (xs : List (Slice U8)) (rem : Slice U8) (bad : U64)
    (size : ∀ b ∈ xs, b.val.length = 32) :
    ∃ m, scan_words_canonical_loop0 ⟨xs,rem⟩ bad = Result.ok m ∧
      (clean m ↔ clean bad ∧ ∀ b ∈ xs, wordsOK (bytes b.val) 32) := by
  induction xs generalizing bad with
  | nil =>
    refine ⟨bad,?_,by simp⟩
    unfold scan_words_canonical_loop0
    rw [loop]
    simp only [scan_words_canonical_loop0.body,core.slice.iter.IteratorChunksExact.next,
      bind_ok,Aeneas.Std.uncurry]
  | cons b xs ih =>
    have h := size b (by simp)
    obtain ⟨m,tail,ok⟩ := ih (bad ||| mark32 b) (fun c e => size c (by simp [e]))
    refine ⟨m,?_,by simp [ok,clean_or,mark32_ok b h,and_assoc]⟩
    unfold scan_words_canonical_loop0 at tail ⊢
    rw [loop]
    simp only [scan32_body _ _ _ _ h,bind_ok]
    exact tail

#print axioms bytes_length
#print axioms group_pairs
#print axioms mark8_ok
#print axioms scan8_body
#print axioms scan8_loop
#print axioms mark32_ok
#print axioms scan32_body
#print axioms scan32_loop
end
end V2.Refine
