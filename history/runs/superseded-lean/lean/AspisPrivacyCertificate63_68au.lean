import AspisPrivacyCertificate63_68at

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Exact scanner success for the switched tape's late word pattern. The
three slot-value equalities are explicit ADDED local antecedents; attaching
them to the native run is a separate obligation. -/
theorem scanPairs_wide_success68 (n : Nat) (range_added : n+4 < 28427056)
    (p0 p1 p2 : Pair5) (ps : List Pair5) (last : State)
    (first_added : p0.squeezed = wideIndex68 n)
    (second_added : p1.squeezed = wideIndex68 (n+2))
    (third_added : p2.squeezed = wideIndex68 (n+4)) :
    ∃ qs, scanPairs5 (p0::p1::p2::ps) [] last = .accepted qs p2.advanced := by
  refine ⟨_,scanPairs_three_prefix68 (scannerWord68 n) (scannerWord_injective68 n)
    p0 p1 p2 ps last ?_ ?_ ?_⟩
  · rw [first_added,wideIndex_query_words68 n (by omega)]
    norm_num [List.range_succ,scannerWord68]
  · rw [second_added,wideIndex_query_words68 (n+2) (by omega)]
    norm_num [List.range_succ,scannerWord68]
  · rw [third_added,wideIndex_query_words68 (n+4) range_added]
    norm_num [List.range_succ,scannerWord68]

#print axioms scanPairs_wide_success68
end PTOP.AspisPrivacyCertificate62
