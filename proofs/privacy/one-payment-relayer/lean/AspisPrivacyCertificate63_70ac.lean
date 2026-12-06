import AspisPrivacyCertificate63_70ab

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 guarded33

/-- Compare the ORIGINAL native query scanner from common-inventory overlap.
ADDED synchronization facts are literal marked query segments and their equal
starting offsets. Absorb/advance answers, seed, payload and all addresses may
differ. Only query positions and acceptance are concluded, not replay equality. -/
theorem native_query_pair70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (state state' : State) (payload payload' : Bytes)
    (left_before left_after right_before right_after : List ((Occurrence33 × Bytes) × State))
    (left_attempt right_attempt : Nat)
    (left_segment_added : nativeHistory68 s0 store x u = left_before ++
      markReads36s left_attempt .opening (12+4*2^18)
        (eval (nativeHash68 s0 store x u) (queryCode5 state payload)).1 ++ left_after)
    (right_segment_added : nativeHistory68 s0 store x v = right_before ++
      markReads36s right_attempt .opening (12+4*2^18)
        (eval (nativeHash68 s0 store x v) (queryCode5 state' payload')).1 ++ right_after)
    (offset_added : left_before.length = right_before.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    let left := (eval (nativeHash68 s0 store x u) (queryCode5 state payload)).2.outcome
    let right := (eval (nativeHash68 s0 store x v) (queryCode5 state' payload')).2.outcome
    queryPositions70 left = queryPositions70 right ∧ queryAccepted70 left = queryAccepted70 right := by
  apply query_positions_squeezed70
  intro j bound_added
  obtain ⟨a,left_read_added,left_value_added,left_site_added⟩ :=
    marked_query_squeeze70 (nativeHash68 s0 store x u) state payload _ left_before left_after
      left_attempt left_segment_added j bound_added
  obtain ⟨b,right_read_added,right_value_added,right_site_added⟩ :=
    marked_query_squeeze70 (nativeHash68 s0 store x v) state' payload' _ right_before right_after
      right_attempt right_segment_added j bound_added
  rw [← offset_added] at right_read_added
  have range_added : left_before.length+(1+2*j) < 28423216 :=
    lt_of_lt_of_le (List.getElem?_eq_some_iff.mp left_read_added).1
      (native_history_length69 s0 store x u)
  have values_added := native_squeeze_site_overlap70 s0 store publish0 x u v
    guard_added precheck_added c2width_added left_good_added right_good_added
    ⟨left_before.length+(1+2*j),range_added⟩ a b left_read_added right_read_added
    left_site_added right_site_added overlap_added
  exact left_value_added.symm.trans (values_added.trans right_value_added)

#print axioms native_query_pair70
end PTOP.AspisPrivacyCertificate62
