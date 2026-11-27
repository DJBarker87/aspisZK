import AspisPrivacyCertificate63_70ah
import AspisPrivacyCertificate63_70ac

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 guarded33

/-- All eight native decoder squeeze values agree at two actual publishing
stages whose original opening segments start at the same physical offset.
ADDED inputs are stage/segment attachments and equal starting offsets. Query
slot existence, static sites, nonselection, freshness and readback are supplied
internally. There is no scanner-answer or query-position equality premise. -/
theorem native_stage_query_squeezes70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (k l : Nat) (left_target right_target : Store) (p q : Publication)
    (left_stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k left_target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k left_target) p)
    (right_stage_added : Stage27 (nativeHash68 s0 store x v)
      (attemptInput27 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) l right_target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data l right_target) q)
    (left_before left_after right_before right_after : List ((Occurrence33 × Bytes) × State))
    (left_segment_added : nativeHistory68 s0 store x u = left_before ++ markReads36s k .opening 0
      (nativeAfterBlock36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k left_target .opening) ++ left_after)
    (right_segment_added : nativeHistory68 s0 store x v = right_before ++ markReads36s l .opening 0
      (nativeAfterBlock36s (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) l right_target .opening) ++ right_after)
    (offset_added : left_before.length = right_before.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    ∀ j < 8, nativeReader62 (nativeHistory68 s0 store x u) k .opening (B40+13+2*j) =
      nativeReader62 (nativeHistory68 s0 store x v) l .opening (B40+13+2*j) := by
  intro j bound_added
  have variant_added : s0.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
  obtain ⟨a,left_slot_added⟩ := stage_query_squeeze_slots70 _ _ k left_target p left_stage_added variant_added j bound_added
  obtain ⟨b,right_slot_added⟩ := stage_query_squeeze_slots70 _ _ l right_target q right_stage_added variant_added j bound_added
  have left_read_added := marked_read_index70 _ left_before left_after k .opening 0 _
    left_segment_added (B40+13+2*j) a left_slot_added
  have right_read_added := marked_read_index70 _ right_before right_after l .opening 0 _
    right_segment_added (B40+13+2*j) b right_slot_added
  simp only [Nat.zero_add] at left_read_added right_read_added
  rw [← offset_added] at right_read_added
  have range_added : left_before.length+(B40+13+2*j) < 28427056 :=
    lt_of_lt_of_le (List.getElem?_eq_some_iff.mp left_read_added).1 (native_history_length69 s0 store x u)
  have site_added : SqueezeSite70 (site33 .opening (B40+13+2*j)) := by
    rw [show B40+13+2*j = 13+4*2^18+2*j+(if false then 1 else 0) by unfold B40; change _ = 13+4*2^18+2*j+0; omega,
      opening_pair_site36s j bound_added false]
    rfl
  have values_added := native_squeeze_site_overlap70 s0 store publish0 x u v guard_added precheck_added
    c2width_added left_good_added right_good_added ⟨left_before.length+(B40+13+2*j),range_added⟩
    _ _ left_read_added right_read_added site_added site_added overlap_added
  have left_reader_added := native_marked_reader70 s0 store x u left_before left_after k .opening 0 _
    left_segment_added (B40+13+2*j) a left_slot_added
  have right_reader_added := native_marked_reader70 s0 store x v right_before right_after l .opening 0 _
    right_segment_added (B40+13+2*j) b right_slot_added
  simp only [Nat.zero_add] at left_reader_added right_reader_added
  exact left_reader_added.trans (values_added.trans right_reader_added.symm)

#print axioms native_stage_query_squeezes70
end PTOP.AspisPrivacyCertificate62
