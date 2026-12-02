import AspisPrivacyCertificate63_70bx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- General publication supplies a concrete C1 input for which every
left-child producer on EVERY published query path is unselected. Original
reachability and stage attachments are discharged internally. -/
theorem native_published_c1_left_safe70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub) :
    ∃ d : PModel.Input, pub.roots.1 = PModel.foldRow s0.publicInput (nativeHash68 s0 store x u) d 18 0 ∧
      ∀ q ∈ pub.queries, ∀ r, r < 18 → ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x u)[i.val]? = some a →
        a.1.2 = nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u) d .c1 r (2*((q/2^r)/2)) →
        Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck_added,target,reached_added,⟨stage_added⟩⟩ := native_published_stage63 s store H k.val pub published_added
  let d := input (nonceId (attemptData7 (backbone21 s).data k.val target).coins.1) stage_added.ready
  refine ⟨d,stage_c1_root_value70 H s k.val target pub stage_added,?_⟩
  intro q query_added r level_added i a read_added address_added
  rw [pub_queries47 H s k.val target pub stage_added] at query_added
  exact native_c1_left_path_unselected70 s0 store publish0 x u guard_added c2width_added good_added
    k target precheck_added reached_added pub published_added stage_added q query_added r level_added i a read_added address_added

#print axioms native_published_c1_left_safe70
end PTOP.AspisPrivacyCertificate62
