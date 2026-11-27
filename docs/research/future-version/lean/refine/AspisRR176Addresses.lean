import AspisRR176TouchKernel

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round176
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue

/-- A leaf touch tests its salt at offset 482; a parent touch tests its
left child at offset 1. Frame lengths select one candidate per query. -/
def touchCandidate (input : Bytes) : Bytes :=
  if input.length = 514 then input.drop 482 else (input.drop 1).take 32

theorem suffix_bytes (value : State) : Round123.seedSuffix (bytes value) = bytes value := by
  simp only [Round123.seedSuffix,bytes_length,Nat.sub_self,List.drop_zero]

theorem leaf_touch_candidate (salt : State) :
    touchCandidate ([16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes salt) =
      bytes salt := by
  have len : ([16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes salt : Bytes).length = 514 := by
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]
  rw [touchCandidate,if_pos len]
  have prelen : ([16,Round84.treeTag .C1] ++ List.replicate 480 0 : Bytes).length = 482 := by
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  rw [← prelen,List.drop_left]

theorem parent_touch_candidate (left right : State) :
    touchCandidate (Fixed.nodeAddress left right) = bytes left := by
  have len : (Fixed.nodeAddress left right).length ≠ 514 := by
    simp only [Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length]
    omega
  rw [touchCandidate,if_neg len]
  change (bytes left ++ bytes right).take 32 = bytes left
  rw [List.take_append,bytes_length,Nat.sub_self,List.take_zero,List.append_nil,
    ← bytes_length left,List.take_length]

theorem indexed_address_frame (σ : Leaf → Nat → State) (b : Leaf) (i : Nat) :
    Round163Core.indexedAddress σ b i =
      [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (σ b i) := by
  unfold Round163Core.indexedAddress
  rw [leaf_exact]
  rfl

attribute [local irreducible] touchCandidate

/-- The finite occurrence inventory is the existing salt/left-child list.
No uniformity of these evaluated values is asserted by this definition. -/
def treeTouch (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) (input : Bytes) : Prop :=
  ∃ value, (value ∈ Round174.saltGuards σ b n i ∨
    value ∈ Round174.childGuards σ b H n i) ∧
    bytes value = Round123.seedSuffix (touchCandidate input)

/-- Exact honest tree addresses satisfy the single-candidate guard.
This is stronger than covering them by an arbitrary-offset label window. -/
theorem tree_touch_shape (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) (entry : Bytes × State)
    (mem : entry ∈ Round163Core.indexedLog σ b H n i) :
    treeTouch σ b H n i entry.1 := by
  induction n generalizing i with
  | zero =>
    cases List.mem_singleton.mp mem
    refine ⟨σ b i,Or.inl List.mem_cons_self,?_⟩
    rw [indexed_address_frame,leaf_touch_candidate,suffix_bytes]
  | succ n ih =>
    rcases List.mem_append.mp mem with children | last
    · rcases List.mem_append.mp children with left | right
      · obtain ⟨value,owned,eq⟩ := ih (2*i) left
        refine ⟨value,?_,eq⟩
        rcases owned with salt | child
        · exact Or.inl (List.mem_append_left _ salt)
        · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ child))
      · obtain ⟨value,owned,eq⟩ := ih (2*i+1) right
        refine ⟨value,?_,eq⟩
        rcases owned with salt | child
        · exact Or.inl (List.mem_append_right _ salt)
        · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ child))
    · cases List.mem_singleton.mp last
      refine ⟨Round163Core.indexedValue σ b H n (2*i),
        Or.inr (List.mem_append_right _ List.mem_cons_self),?_⟩
      rw [parent_touch_candidate,suffix_bytes]

/-- Full-guard coverage with the exact one-candidate address grammar, for
any suffix including its terminal verifier and all cache hits. -/
theorem tree_touch_coverage {O : Type} (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n i : Nat) (base : Table Bytes State)
    (p : Program Bytes State O) :
    Round132.StoppedCoverage (fun a c e => a = c ∧ e = Equiv.refl State)
      (Round167.stopBefore (treeTouch σ b H n i) p)
      (Round167.stopBefore (treeTouch σ b H n i) p)
      (Round167.cacheWrites (Round163Core.indexedLog σ b H n i) base) base :=
  Round175.guarded_cache_coverage _ _ base (tree_touch_shape σ b H n i) p

/-- Salt plus parent-left-child guard occurrences in the two full trees.
This is a census, not yet a probability estimate on the campaign law. -/
abbrev touchCount : Nat := 1048574

theorem campaign_touch_count (σ τ : Leaf → Nat → State) (b c : Leaf) (H : Bytes → State) :
    (Round174.saltGuards σ b 18 0).length +
      (Round174.saltGuards τ c 18 0).length +
      (Round174.childGuards σ b H 18 0).length +
      (Round174.childGuards τ c H 18 0).length = touchCount := by
  have counts := Round174.campaign_guard_census σ τ b c H
  dsimp only [touchCount,Round174.saltGuardCount,Round174.childGuardCount] at *
  omega

#print axioms suffix_bytes
#print axioms leaf_touch_candidate
#print axioms parent_touch_candidate
#print axioms indexed_address_frame
#print axioms tree_touch_shape
#print axioms tree_touch_coverage
#print axioms campaign_touch_count
end AspisRR.Round176
end
