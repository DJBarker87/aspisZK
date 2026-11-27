import AspisPrivacyCertificate63_70ad

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeChallenge40P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The composition decoder's eight squeeze coordinates read the actual
stateful query generator. ADDED facts are its original marked segment and
the index bound. There is no Good, collision, fit or decoded-value premise. -/
theorem native_query_reader_squeeze70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (state : State) (payload : Bytes)
    (before after : List ((Occurrence33 × Bytes) × State)) (attempt : Nat)
    (segment_added : nativeHistory68 s0 store x u = before ++
      markReads36s attempt .opening (12+4*2^18)
        (eval (nativeHash68 s0 store x u) (queryCode5 state payload)).1 ++ after)
    (j : Nat) (bound_added : j < 8) :
    nativeReader62 (nativeHistory68 s0 store x u) attempt .opening (B40+13+2*j) =
      nativeHash68 s0 store x u
        (challengeInput (advanceOrbit35 (nativeHash68 s0 store x u)
          (nativeHash68 s0 store x u (OpeningFrame5.absorb state 31 payload).address) j)) := by
  let H := nativeHash68 s0 store x u
  let address := challengeInput (advanceOrbit35 H (H (OpeningFrame5.absorb state 31 payload).address) j)
  have slot_added : (eval H (queryCode5 state payload)).1[1+2*j]? = some (address,H address) := by
    simpa only [phaseInput35,Bool.false_eq_true,ite_false,Nat.add_zero] using
      query_pair_slot36s H state payload j bound_added false
  have reader_added := native_marked_reader70 s0 store x u before after attempt .opening
    (12+4*2^18) _ segment_added (1+2*j) (address,H address) slot_added
  rw [show 12+4*2^18+(1+2*j) = B40+13+2*j by unfold B40; omega] at reader_added
  exact reader_added

/-- The ACTUAL public decoder's query control factors through the same
native eight squeezes; root/advance reader values remain arbitrary. -/
theorem native_query_decoder70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (state : State) (payload : Bytes)
    (before after : List ((Occurrence33 × Bytes) × State)) (attempt : Nat)
    (segment_added : nativeHistory68 s0 store x u = before ++
      markReads36s attempt .opening (12+4*2^18)
        (eval (nativeHash68 s0 store x u) (queryCode5 state payload)).1 ++ after) :
    let reader := nativeReader62 (nativeHistory68 s0 store x u) attempt
    let query := (eval (nativeHash68 s0 store x u) (queryCode5 state payload)).2.outcome
    positions40 reader = queryPositions70 query ∧ accepted40 reader = queryAccepted70 query := by
  let H := nativeHash68 s0 store x u
  let reader := nativeReader62 (nativeHistory68 s0 store x u) attempt
  have pairs_added : (pairs40 reader).map Pair5.squeezed =
      (pairsAnswers5 H 8 (H (OpeningFrame5.absorb state 31 payload).address)).map Pair5.squeezed := by
    rw [pairs_squeezed_readback70]
    simp only [pairs40,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro j member_added
    exact native_query_reader_squeeze70 s0 store x u state payload before after attempt segment_added
      j (List.mem_range.mp member_added)
  have view_added := scanPairs_squeezed70 _ _ pairs_added []
    (reader .opening (B40+12)) (H (OpeningFrame5.absorb state 31 payload).address)
  change (positions40 reader,accepted40 reader) = _ at view_added
  simpa only [queryCode5_eval,queryAnswers5,QueryReceipt5.outcome,Prod.mk.injEq] using view_added

#print axioms native_query_reader_squeeze70
#print axioms native_query_decoder70
end PTOP.AspisPrivacyCertificate62
