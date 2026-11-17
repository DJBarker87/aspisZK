import AspisPinnedScanY1
import AspisPinnedScanInactive
import AspisPinnedScanPolys
import AspisPinnedScanOpen00Base
import AspisPinnedScanOpen00Fold
import AspisPinnedScanOpen01Base
import AspisPinnedScanOpen01Fold
import AspisPinnedScanOpen02Base
import AspisPinnedScanOpen02Fold
import AspisPinnedScanOpen03Base
import AspisPinnedScanOpen03Fold
import AspisPinnedScanOpen04Base
import AspisPinnedScanOpen04Fold
import AspisPinnedScanOpen05Base
import AspisPinnedScanOpen05Fold
import AspisPinnedScanOpen06Base
import AspisPinnedScanOpen06Fold
import AspisPinnedScanOpen07Base
import AspisPinnedScanOpen07Fold
import AspisPinnedScanOpen08Base
import AspisPinnedScanOpen08Fold
import AspisPinnedScanOpen09Base
import AspisPinnedScanOpen09Fold
import AspisPinnedScanOpen10Base
import AspisPinnedScanOpen10Fold
import AspisPinnedScanOpen11Base
import AspisPinnedScanOpen11Fold
import AspisPinnedScanOpen12Base
import AspisPinnedScanOpen12Fold
import AspisPinnedScanOpen13Base
import AspisPinnedScanOpen13Fold
import AspisPinnedScanOpen14Base
import AspisPinnedScanOpen14Fold
import AspisPinnedScanOpen15Base
import AspisPinnedScanOpen15Fold
import AspisPinnedScanOpen16Base
import AspisPinnedScanOpen16Fold
import AspisPinnedScanOpen17Base
import AspisPinnedScanOpen17Fold
import AspisPinnedScanOpen18Base
import AspisPinnedScanOpen18Fold
import AspisPinnedScanOpen19Base
import AspisPinnedScanOpen19Fold
import AspisPinnedScanOpen20Base
import AspisPinnedScanOpen20Fold
import AspisPinnedScanOpen21Base
import AspisPinnedScanOpen21Fold
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] proofBytes
theorem pinned_canonical_scan : scan proofBytes := by
  refine ⟨scanY1_canonical,scanInactive_canonical,scanPolys_canonical,?_⟩
  intro j hj
  have h : j < 22 := List.mem_range.mp hj
  interval_cases j
  · unfold openingCanonical
    rw [show (slice proofBytes 10055 832).take 608 = slice proofBytes 10055 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 10055 832 672 128 (by omega)]
    exact ⟨scanOpen00Base_canonical,scanOpen00Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 10887 832).take 608 = slice proofBytes 10887 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 10887 832 672 128 (by omega)]
    exact ⟨scanOpen01Base_canonical,scanOpen01Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 11719 832).take 608 = slice proofBytes 11719 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 11719 832 672 128 (by omega)]
    exact ⟨scanOpen02Base_canonical,scanOpen02Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 12551 832).take 608 = slice proofBytes 12551 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 12551 832 672 128 (by omega)]
    exact ⟨scanOpen03Base_canonical,scanOpen03Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 13383 832).take 608 = slice proofBytes 13383 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 13383 832 672 128 (by omega)]
    exact ⟨scanOpen04Base_canonical,scanOpen04Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 14215 832).take 608 = slice proofBytes 14215 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 14215 832 672 128 (by omega)]
    exact ⟨scanOpen05Base_canonical,scanOpen05Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 15047 832).take 608 = slice proofBytes 15047 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 15047 832 672 128 (by omega)]
    exact ⟨scanOpen06Base_canonical,scanOpen06Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 15879 832).take 608 = slice proofBytes 15879 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 15879 832 672 128 (by omega)]
    exact ⟨scanOpen07Base_canonical,scanOpen07Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 16711 832).take 608 = slice proofBytes 16711 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 16711 832 672 128 (by omega)]
    exact ⟨scanOpen08Base_canonical,scanOpen08Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 17543 832).take 608 = slice proofBytes 17543 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 17543 832 672 128 (by omega)]
    exact ⟨scanOpen09Base_canonical,scanOpen09Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 18375 832).take 608 = slice proofBytes 18375 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 18375 832 672 128 (by omega)]
    exact ⟨scanOpen10Base_canonical,scanOpen10Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 19207 832).take 608 = slice proofBytes 19207 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 19207 832 672 128 (by omega)]
    exact ⟨scanOpen11Base_canonical,scanOpen11Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 20039 832).take 608 = slice proofBytes 20039 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 20039 832 672 128 (by omega)]
    exact ⟨scanOpen12Base_canonical,scanOpen12Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 20871 832).take 608 = slice proofBytes 20871 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 20871 832 672 128 (by omega)]
    exact ⟨scanOpen13Base_canonical,scanOpen13Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 21703 832).take 608 = slice proofBytes 21703 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 21703 832 672 128 (by omega)]
    exact ⟨scanOpen14Base_canonical,scanOpen14Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 22535 832).take 608 = slice proofBytes 22535 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 22535 832 672 128 (by omega)]
    exact ⟨scanOpen15Base_canonical,scanOpen15Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 23367 832).take 608 = slice proofBytes 23367 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 23367 832 672 128 (by omega)]
    exact ⟨scanOpen16Base_canonical,scanOpen16Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 24199 832).take 608 = slice proofBytes 24199 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 24199 832 672 128 (by omega)]
    exact ⟨scanOpen17Base_canonical,scanOpen17Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 25031 832).take 608 = slice proofBytes 25031 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 25031 832 672 128 (by omega)]
    exact ⟨scanOpen18Base_canonical,scanOpen18Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 25863 832).take 608 = slice proofBytes 25863 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 25863 832 672 128 (by omega)]
    exact ⟨scanOpen19Base_canonical,scanOpen19Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 26695 832).take 608 = slice proofBytes 26695 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 26695 832 672 128 (by omega)]
    exact ⟨scanOpen20Base_canonical,scanOpen20Fold_canonical⟩
  · unfold openingCanonical
    rw [show (slice proofBytes 27527 832).take 608 = slice proofBytes 27527 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes 27527 832 672 128 (by omega)]
    exact ⟨scanOpen21Base_canonical,scanOpen21Fold_canonical⟩
#print axioms pinned_canonical_scan
end AspisRefine.Pinned
