import V1TreeSlotBounds

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeReadback49cP PTOP.ComposeSeparation36sP PTOP.ComposeFactor33P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
attribute [local irreducible] PModel.offset

/-- The exact blocks used by full publication and replay, factored from the
public query list. It can be instantiated with coverage AND partition. -/
structure TRFootprintBlocks (Good : Block33 × Nat → Prop) : Prop where
  c1 : ∀ j, j < PModel.offset 18 19 → Good (.prefixTranscript,j)
  c2 : ∀ j, j < PModel.offset 18 19 → Good (.prefixTranscript,2*2^18+6+j)
  folded : ∀ j, j < PModel.offset 18 19 → Good (.opening,10+2*2^18+j)
  salt1 : ∀ j, j < 2*2^18 → Good (.c1Salts,j)
  salt2 : ∀ j, j < 2*2^18 → Good (.c2Salts,j)
  saltFold : ∀ j, j < 2*2^18 → Good (.opening,10+j)
  precommit : Good (.precommit,0)
  binding : Good (.sourceBinding,1)

theorem path_slots_property (Good : Block33 × Nat → Prop) (b : Block33) (base pos : Nat)
    (tree : ∀ j, j < PModel.offset 18 19 → Good (b,base+j)) (hp : pos < 2^18) :
    ∀ q ∈ pathValueSlots b base pos, Good q := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := path_value_slots_bounded b base pos hp q hq
  exact tree j hj

theorem parent_slots_property (Good : Block33 × Nat → Prop) (b : Block33) (base pos : Nat)
    (tree : ∀ j, j < PModel.offset 18 19 → Good (b,base+j)) (hp : pos < 2^18) :
    ∀ q ∈ parentSlots b base 0 pos 18, Good q := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := parent_slots_bounded b base 0 pos 18 (by omega) hp q hq
  exact tree j hj

theorem query_slots_property (Good : Block33 × Nat → Prop) (blocks : TRFootprintBlocks Good)
    (pos : Nat) (hp : pos < 2^18) : ∀ q ∈ queryValueSlots pos, Good q := by
  intro q hq
  simp only [queryValueSlots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · rcases hq with rfl | rfl | rfl
    · exact blocks.salt1 _ (by omega)
    · exact blocks.salt2 _ (by omega)
    · exact blocks.saltFold _ (by omega)
  · exact path_slots_property Good .prefixTranscript 0 pos (by simpa only [Nat.zero_add] using blocks.c1) hp q hq
  · exact path_slots_property Good .prefixTranscript (2*2^18+6) pos blocks.c2 hp q hq
  · exact path_slots_property Good .opening (10+2*2^18) (pos/4) blocks.folded (by omega) q hq

theorem query_parent_slots_property (Good : Block33 × Nat → Prop) (blocks : TRFootprintBlocks Good)
    (pos : Nat) (hp : pos < 2^18) :
    ∀ q ∈ parentSlots .prefixTranscript 0 0 pos 18 ++
      parentSlots .prefixTranscript (2*2^18+6) 0 pos 18 ++
      parentSlots .opening (10+2*2^18) 0 (pos/4) 18, Good q := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact parent_slots_property Good .prefixTranscript 0 pos (by simpa only [Nat.zero_add] using blocks.c1) hp q hq
    · exact parent_slots_property Good .prefixTranscript (2*2^18+6) pos blocks.c2 hp q hq
  · exact parent_slots_property Good .opening (10+2*2^18) (pos/4) blocks.folded (by omega) q hq

theorem full_publication_slots_property (Good : Block33 × Nat → Prop) (blocks : TRFootprintBlocks Good)
    (qs : List Nat) (bounds : ∀ i : Fin 22, qs.getD i.val 0 < 2^18) :
    ∀ q ∈ fullPublicationSlots qs, Good q := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · have root : PModel.offset 18 18+0 < PModel.offset 18 19 :=
        offset_lt49 18 0 (by omega) (by simp [PModel.width])
      simp only [rootValueSlots,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact blocks.c1 _ root
      · exact blocks.c2 _ root
      · exact blocks.folded _ root
    · obtain ⟨ys,hys,hy⟩ := List.mem_flatten.mp hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hys
      exact query_slots_property Good blocks _ (bounds i) q hy
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨ys,hys,hy⟩ := List.mem_flatten.mp hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hys
      exact query_parent_slots_property Good blocks _ (bounds i) q hy
    · simp only [headSlots,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact blocks.precommit
      · exact blocks.binding

#print axioms path_slots_property
#print axioms parent_slots_property
#print axioms query_slots_property
#print axioms query_parent_slots_property
#print axioms full_publication_slots_property
end V1Close
