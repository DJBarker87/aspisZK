import AspisPinnedPairs33
import AspisPinnedProgramAgreement
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def recordedPairs : List (Bytes × State) := pairs00 ++ pairs01 ++ pairs02 ++ pairs03 ++ pairs04 ++ pairs05 ++ pairs06 ++ pairs07 ++ pairs08 ++ pairs09 ++ pairs10 ++ pairs11 ++ pairs12 ++ pairs13 ++ pairs14 ++ pairs15 ++ pairs16 ++ pairs17 ++ pairs18 ++ pairs19 ++ pairs20 ++ pairs21 ++ pairs22 ++ pairs23 ++ pairs24 ++ pairs25 ++ pairs26 ++ pairs27 ++ pairs28 ++ pairs29 ++ pairs30 ++ pairs31 ++ pairs32 ++ pairs33 ++ []
def RecordedAgreement (H : Bytes → State) : Prop := PinnedProgramAgreement.Agrees recordedPairs H
theorem pairs00_subset {p : Bytes × State} (h : p ∈ pairs00) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))))
theorem pairs01_subset {p : Bytes × State} (h : p ∈ pairs01) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))))))
theorem pairs02_subset {p : Bytes × State} (h : p ∈ pairs02) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))))))
theorem pairs03_subset {p : Bytes × State} (h : p ∈ pairs03) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))))
theorem pairs04_subset {p : Bytes × State} (h : p ∈ pairs04) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))))
theorem pairs05_subset {p : Bytes × State} (h : p ∈ pairs05) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))
theorem pairs06_subset {p : Bytes × State} (h : p ∈ pairs06) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))
theorem pairs07_subset {p : Bytes × State} (h : p ∈ pairs07) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))
theorem pairs08_subset {p : Bytes × State} (h : p ∈ pairs08) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))
theorem pairs09_subset {p : Bytes × State} (h : p ∈ pairs09) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))
theorem pairs10_subset {p : Bytes × State} (h : p ∈ pairs10) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))
theorem pairs11_subset {p : Bytes × State} (h : p ∈ pairs11) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))
theorem pairs12_subset {p : Bytes × State} (h : p ∈ pairs12) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))
theorem pairs13_subset {p : Bytes × State} (h : p ∈ pairs13) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))
theorem pairs14_subset {p : Bytes × State} (h : p ∈ pairs14) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))
theorem pairs15_subset {p : Bytes × State} (h : p ∈ pairs15) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))
theorem pairs16_subset {p : Bytes × State} (h : p ∈ pairs16) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))
theorem pairs17_subset {p : Bytes × State} (h : p ∈ pairs17) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))
theorem pairs18_subset {p : Bytes × State} (h : p ∈ pairs18) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))
theorem pairs19_subset {p : Bytes × State} (h : p ∈ pairs19) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))
theorem pairs20_subset {p : Bytes × State} (h : p ∈ pairs20) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))
theorem pairs21_subset {p : Bytes × State} (h : p ∈ pairs21) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))
theorem pairs22_subset {p : Bytes × State} (h : p ∈ pairs22) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))
theorem pairs23_subset {p : Bytes × State} (h : p ∈ pairs23) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
theorem pairs24_subset {p : Bytes × State} (h : p ∈ pairs24) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
theorem pairs25_subset {p : Bytes × State} (h : p ∈ pairs25) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
theorem pairs26_subset {p : Bytes × State} (h : p ∈ pairs26) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
theorem pairs27_subset {p : Bytes × State} (h : p ∈ pairs27) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
theorem pairs28_subset {p : Bytes × State} (h : p ∈ pairs28) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
theorem pairs29_subset {p : Bytes × State} (h : p ∈ pairs29) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
theorem pairs30_subset {p : Bytes × State} (h : p ∈ pairs30) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))
theorem pairs31_subset {p : Bytes × State} (h : p ∈ pairs31) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inr h))
theorem pairs32_subset {p : Bytes × State} (h : p ∈ pairs32) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inl (Or.inr h)
theorem pairs33_subset {p : Bytes × State} (h : p ∈ pairs33) : p ∈ recordedPairs := by
  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]
  exact Or.inr h
theorem answer0000 (H : Bytes → State) (h : RecordedAgreement H) : H request0000 = reply0000 := h _ (pairs00_subset pair0000_mem)
theorem answer0001 (H : Bytes → State) (h : RecordedAgreement H) : H request0001 = reply0001 := h _ (pairs00_subset pair0001_mem)
theorem answer0002 (H : Bytes → State) (h : RecordedAgreement H) : H request0002 = reply0002 := h _ (pairs00_subset pair0002_mem)
theorem answer0003 (H : Bytes → State) (h : RecordedAgreement H) : H request0003 = reply0003 := h _ (pairs00_subset pair0003_mem)
theorem answer0136 (H : Bytes → State) (h : RecordedAgreement H) : H request0136 = reply0136 := h _ (pairs04_subset pair0136_mem)
theorem answer0158 (H : Bytes → State) (h : RecordedAgreement H) : H request0158 = reply0158 := h _ (pairs04_subset pair0158_mem)
theorem answer0180 (H : Bytes → State) (h : RecordedAgreement H) : H request0180 = reply0180 := h _ (pairs05_subset pair0180_mem)
theorem answer0202 (H : Bytes → State) (h : RecordedAgreement H) : H request0202 = reply0202 := h _ (pairs06_subset pair0202_mem)
theorem answer0224 (H : Bytes → State) (h : RecordedAgreement H) : H request0224 = reply0224 := h _ (pairs07_subset pair0224_mem)
theorem answer0246 (H : Bytes → State) (h : RecordedAgreement H) : H request0246 = reply0246 := h _ (pairs07_subset pair0246_mem)
theorem answer0268 (H : Bytes → State) (h : RecordedAgreement H) : H request0268 = reply0268 := h _ (pairs08_subset pair0268_mem)
theorem answer0290 (H : Bytes → State) (h : RecordedAgreement H) : H request0290 = reply0290 := h _ (pairs09_subset pair0290_mem)
theorem answer0312 (H : Bytes → State) (h : RecordedAgreement H) : H request0312 = reply0312 := h _ (pairs09_subset pair0312_mem)
theorem answer0334 (H : Bytes → State) (h : RecordedAgreement H) : H request0334 = reply0334 := h _ (pairs10_subset pair0334_mem)
theorem answer0356 (H : Bytes → State) (h : RecordedAgreement H) : H request0356 = reply0356 := h _ (pairs11_subset pair0356_mem)
theorem answer0377 (H : Bytes → State) (h : RecordedAgreement H) : H request0377 = reply0377 := h _ (pairs11_subset pair0377_mem)
theorem answer0398 (H : Bytes → State) (h : RecordedAgreement H) : H request0398 = reply0398 := h _ (pairs12_subset pair0398_mem)
theorem answer0418 (H : Bytes → State) (h : RecordedAgreement H) : H request0418 = reply0418 := h _ (pairs13_subset pair0418_mem)
theorem answer0437 (H : Bytes → State) (h : RecordedAgreement H) : H request0437 = reply0437 := h _ (pairs13_subset pair0437_mem)
theorem recordedPairs_length : recordedPairs.length = 1081 := by
  simp only [recordedPairs, List.length_append, List.length_nil, List.length_cons, pairs00, pairs01, pairs02, pairs03, pairs04, pairs05, pairs06, pairs07, pairs08, pairs09, pairs10, pairs11, pairs12, pairs13, pairs14, pairs15, pairs16, pairs17, pairs18, pairs19, pairs20, pairs21, pairs22, pairs23, pairs24, pairs25, pairs26, pairs27, pairs28, pairs29, pairs30, pairs31, pairs32, pairs33]
#print axioms recordedPairs_length
#print axioms answer0000
#print axioms answer0437
end AspisRefine.Pinned
