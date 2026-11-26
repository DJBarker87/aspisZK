import AspisPrivacyCertificate63_70bm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 guarded33

/-- Any slot of an original reached post-prelude block supplies an actual
bounded physical native read and its original reader answer. The segment,
physical bound and readback are discharged internally. -/
theorem native_after_slot70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target)
    (block : Block33) (block_added : block = .prefixTranscript ∨ block = .arithmetic ∨ block = .opening)
    (n : Nat) (e : Bytes × State)
    (slot_added : (nativeAfterBlock36s (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) k target block)[n]? = some e) :
    (∃ i : Fin 28427056, (nativeHistory68 s0 store x u)[i.val]? = some (((k,block,n),e.1),e.2)) ∧
      nativeReader62 (nativeHistory68 s0 store x u) k block n = e.2 := by
  obtain ⟨before,after,segment_added⟩ := native_after_block_segment70 s0 store x u k target
    precheck_added reached_added block block_added
  have indexed_added := marked_read_index70 _ before after k block 0 _ segment_added n e slot_added
  simp only [Nat.zero_add] at indexed_added
  have bound_added := (List.getElem?_eq_some_iff.mp indexed_added).1
  have cap_added := native_history_length69 s0 store x u
  refine ⟨⟨⟨before.length+n,by omega⟩,indexed_added⟩,?_⟩
  exact nativeReader_index70 s0 store x u _ _ indexed_added

#print axioms native_after_slot70
end PTOP.AspisPrivacyCertificate62
