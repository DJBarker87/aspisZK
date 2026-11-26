import AspisPrivacyCertificate63_68ar

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem wideIndex_query_words68 (n : Nat) (range_added : n < 28427056) :
    queryWords5 (wideIndex68 n) = (List.range 8).map (fun j => (8*n+j) % 2^18) := by
  apply List.map_congr_left
  intro j member_added
  exact wideIndex_query_word68 n j range_added (List.mem_range.mp member_added)

/-- A list with no repeated words, disjoint from the earlier accumulator,
is appended exactly until the source's 22-position cutoff. -/
theorem scanWords_append68 (ws qs : List Nat) (unique_added : ws.Nodup)
    (disjoint_added : ∀ w ∈ ws, w ∉ qs) (length_added : qs.length+ws.length ≤ 22) :
    scanWords5 ws qs = (qs++ws,false) := by
  induction ws generalizing qs with
  | nil => simp [scanWords5]
  | cons w ws ih =>
    have head_added := disjoint_added w (by simp)
    have tail_added : ∀ v ∈ ws, v ∉ qs++[w] := by
      intro v member_added
      simp only [List.mem_append,List.mem_singleton,not_or]
      exact ⟨disjoint_added v (by simp [member_added]),
        fun equal_added => (List.nodup_cons.mp unique_added).1 (equal_added ▸ member_added)⟩
    have bounded_added : qs.length ≠ 22 := by simp only [List.length_cons] at length_added; omega
    simp only [scanWords5,bounded_added,ite_false,head_added]
    have next_added : (qs++[w]).length+ws.length ≤ 22 := by
      simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at length_added ⊢; omega
    rw [ih (qs++[w]) (List.nodup_cons.mp unique_added).2 tail_added next_added]
    simp only [List.append_assoc,List.singleton_append]

theorem scanWords_stop68 (w : Nat) (ws qs : List Nat) (length_added : qs.length = 22) :
    scanWords5 (w::ws) qs = (qs,true) := by simp [scanWords5,length_added]

#print axioms wideIndex_query_words68
#print axioms scanWords_append68
#print axioms scanWords_stop68
end PTOP.AspisPrivacyCertificate62
