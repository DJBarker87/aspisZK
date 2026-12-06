import OraclePortCompactDraft

/-! Symbolic byte-range facts for the pinned parser's scan.
These are model lemmas, not a refinement of an emitted loop or decoder. -/
namespace AspisRefine.Parser
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortCompactDraft

/-- A contiguous range of little-endian M31 limbs in the existing byte model. -/
def limbRange (b : Bytes) (offset count : Nat) : Prop :=
  ∀ j < count, little (slice b (offset + 4*j) 4) < 2147483647

/-- Restrict a slice symbolically; the source bytes are never evaluated. -/
theorem slice_slice (b : Bytes) (offset size start count : Nat)
    (h : start + count ≤ size) :
    slice (slice b offset size) start count = slice b (offset + start) count := by
  unfold slice
  rw [List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega : count ≤ size - start)]

/-- Convert the model's canonicality test to a bounded limb invariant. -/
theorem canonical_slice_iff (b : Bytes) (offset count : Nat)
    (bound : offset + 4*count ≤ b.length) :
    canonical (slice b offset (4*count)) ↔ limbRange b offset count := by
  have len : (slice b offset (4*count)).length = 4*count := by
    simp only [slice, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  simp only [canonical, len, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega : 0 < 4),
    true_and, List.mem_range, limbRange]
  constructor <;> intro h j hj
  · have hh := h j hj
    rwa [slice_slice b offset (4*count) (4*j) 4 (by omega)] at hh
  · rw [slice_slice b offset (4*count) (4*j) 4 (by omega)]
    exact h j hj

/-- Split a limb invariant at any symbolic limb boundary. -/
theorem limbRange_split (b : Bytes) (offset n m : Nat) :
    limbRange b offset (n+m) ↔
      limbRange b offset n ∧ limbRange b (offset+4*n) m := by
  constructor
  · intro h
    constructor
    · intro j hj
      exact h j (by omega)
    · intro j hj
      have hh := h (n+j) (by omega)
      convert hh using 1; congr 2; omega
  · rintro ⟨hl,hr⟩ j hj
    by_cases hn : j < n
    · exact hl j hn
    · have hh := hr (j-n) (by omega)
      convert hh using 1; congr 2; omega

/-- A symbolic block invariant: no unrolling of the number of blocks. -/
theorem limbRange_blocks (b : Bytes) (offset width blocks : Nat) :
    limbRange b offset (width*blocks) ↔
      ∀ s < blocks, limbRange b (offset+4*(width*s)) width := by
  induction blocks with
  | zero => simp [limbRange]
  | succ blocks ih =>
    rw [Nat.mul_succ, limbRange_split, ih]
    constructor
    · rintro ⟨h,last⟩ s hs
      by_cases lt : s < blocks
      · exact h s lt
      · have : s = blocks := by omega
        simpa only [this] using last
    · intro h
      exact ⟨fun s hs => h s (by omega), h blocks (by omega)⟩

/-- Exactly the limb regions visited by pinned `candidate.scan_slot`.
The first region corresponds to its 26-iteration base-limb loop. -/
def slotCanonical (q : Bytes) (s : Nat) : Prop :=
  limbRange q (s*120) 26 ∧ limbRange q (s*120+104) 4 ∧
  limbRange q (480+s*32) 4 ∧ limbRange q (480+s*32+16) 4

/-- The slot grouping checks every limb in the first 608 bytes, once by region.
This proves coverage, not that the emitted loops implement these predicates. -/
theorem slots_cover (q : Bytes) :
    limbRange q 0 152 ↔ ∀ s < 4, slotCanonical q s := by
  have hsplit := limbRange_split q 0 120 32
  have hbase := limbRange_blocks q 0 30 4
  have htail := limbRange_blocks q 480 8 4
  change limbRange q 0 (120+32) ↔ _
  rw [hsplit]
  simp only [Nat.zero_add] at hbase ⊢
  change (limbRange q 0 (30*4) ∧ limbRange q 480 (8*4)) ↔ _
  rw [hbase, htail]
  constructor
  · rintro ⟨hb,ht⟩ s hs
    have hb' := (limbRange_split q (s*120) 26 4).mp (by
      simpa only [show 4*(30*s) = s*120 by omega] using hb s hs)
    have ht' := (limbRange_split q (480+s*32) 4 4).mp (by
      simpa only [show 4*(8*s) = s*32 by omega] using ht s hs)
    exact ⟨hb'.1, hb'.2, ht'.1, ht'.2⟩
  · intro h
    constructor
    · intro s hs
      have hh := (limbRange_split q (s*120) 26 4).mpr ⟨(h s hs).1,(h s hs).2.1⟩
      simpa only [show 4*(30*s) = s*120 by omega] using hh
    · intro s hs
      have hh := (limbRange_split q (480+s*32) 4 4).mpr
        ⟨(h s hs).2.2.1,(h s hs).2.2.2⟩
      simpa only [show 4*(8*s) = s*32 by omega] using hh

/-- Model opening canonicality in the exact slot order of the pinned body. -/
theorem openingCanonical_slots (q : Bytes) (bound : 800 ≤ q.length) :
    openingCanonical q ↔
      (∀ s < 4, slotCanonical q s) ∧ limbRange q 672 32 := by
  have hb := canonical_slice_iff q 0 152 (by omega)
  have ht := canonical_slice_iff q 672 32 (by omega)
  simp only [slice, List.drop_zero] at hb
  rw [openingCanonical, hb, ht, slots_cover]

/-- The existing model scan at the summed length, with all field regions
expressed as symbolic limb invariants. No header condition is needed. -/
theorem scan_ranges (b : Bytes) (length : b.length = 55815) :
    scan b ↔
      limbRange b 7031 116 ∧ limbRange b 7495 64 ∧ limbRange b 7783 568 ∧
      ∀ j < 22, let q := slice b (10055+j*832) 832
        (∀ s < 4, slotCanonical q s) ∧ limbRange q 672 32 := by
  unfold scan
  rw [canonical_slice_iff b 7031 116 (by omega),
      canonical_slice_iff b 7495 64 (by omega),
      canonical_slice_iff b 7783 568 (by omega)]
  simp only [List.mem_range]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  apply openingCanonical_slots
  have len : (slice b (10055+j*832) 832).length = 832 := by
    simp only [slice, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  omega

#print axioms slice_slice
#print axioms canonical_slice_iff
#print axioms limbRange_split
#print axioms limbRange_blocks
#print axioms slots_cover
#print axioms openingCanonical_slots
#print axioms scan_ranges
end AspisRefine.Parser
