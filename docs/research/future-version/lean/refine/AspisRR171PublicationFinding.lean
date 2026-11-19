import AspisRR170TreeBoundary

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round171
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round168.Fixed.indexedValue
  Round168.Fixed.indexedAddress Round168.Fixed.saltAt Round168.Fixed.campaign Round168.campaign

/-- An actual parent read of the symbolic honest tree, at arbitrary height. -/
theorem indexed_root_issued (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) :
    (Fixed.nodeAddress (Round163Core.indexedValue σ b H n (2*i))
      (Round163Core.indexedValue σ b H n (2*i+1)),
      Round163Core.indexedValue σ b H (n+1) i) ∈
        Round163Core.indexedLog σ b H (n+1) i :=
  List.mem_append_right _ List.mem_cons_self

/-- The first published root is the answer at this actual parent input. -/
def firstRootAddress (t : Nat → State) (H : Bytes → State) : Bytes :=
  Fixed.nodeAddress (Round168.Fixed.indexedValue t (Round156.base 0) H 17 0)
    (Round168.Fixed.indexedValue t (Round156.base 0) H 17 1)

theorem campaign_root_issued (t : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) :
    (firstRootAddress t H,Round168.Fixed.indexedValue t (Round156.base 0) H 18 0) ∈
      (run H (Round168.Fixed.campaign t f D)).1 := by
  rw [(Round168.Fixed.actual t f D H).1]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  rw [(Round168.Fixed.tracked_source t H).1]
  unfold Round168.Fixed.jointLog Round163Core.jointLog
  apply List.mem_append_left
  apply List.mem_append_left
  simpa only [firstRootAddress,Round168.Fixed.indexedValue,Round168.Fixed.base,
    Nat.mul_zero,Nat.zero_add] using
    indexed_root_issued (Round168.Fixed.saltAt t H (Round156.base 0))
      (Round156.base 0) H 17 0

/-- Off the existing Collision event every first-call leaf answer differs
from the published root. This includes every KnownLabel-eligible leaf.
It is an exclusion on the original experiment, not a conditional law. -/
theorem round168_leaf_ne_public_root (t : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (iv : State) (j : Nat) (bound : j < Round168.Fixed.L)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q
      (run H (Round168.Fixed.campaign t f D))) :
    H (Round168.Fixed.indexedAddress t (Round156.base 0) H j) ≠
      Round168.Fixed.indexedValue t (Round156.base 0) H 18 0 := by
  intro same
  let T := Round168.Fixed.campaign t f D
  let a := Round168.Fixed.indexedAddress t (Round156.base 0) H j
  let b := firstRootAddress t H
  have la := Round170.campaign_leaf_issued t f D H j bound
  have rb := campaign_root_issued t f D H
  have consistent : ∀ av ∈ (run H T).1, av.2 = H av.1 := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact FS.eval_consistent H _
  have rootAt : Round168.Fixed.indexedValue t (Round156.base 0) H 18 0 = H b :=
    consistent _ rb
  have different : a ≠ b := by
    intro eq
    have lengths := congrArg List.length eq
    have al := Round168.Fixed.address_length t (Round156.base 0) H j
    have bl : b.length = 65 := by
      simp only [b,firstRootAddress,Fixed.nodeAddress,List.length_append,
        List.length_singleton,bytes_length]
    rw [al,bl] at lengths
    omega
  apply clean
  apply Round170.hashed_input_collision_included T iv Round168.Fixed.Q H
    (Round168.Fixed.budget t f D H)
  exact ⟨a,b,List.mem_map.mpr ⟨_,la,rfl⟩,List.mem_map.mpr ⟨_,rb,rfl⟩,
    different,same.trans rootAt⟩

/-- One genuine salted leaf followed by a genuine parent publication.
No adversary or suffix occurs in this honest code. -/
def oneLeaf (salt : State) : Program Bytes State (State × State) :=
  .ask (Round169.leafOne salt) fun label =>
    .ask (Fixed.nodeAddress label 0) fun root => .done (label,root)

/-- Before excluding collisions the leaf and published root have a product law. -/
theorem oneLeaf_product (salt : State) (score : State × State → ℚ) :
    lazyMean (oneLeaf salt) emptyTable (fun r => score r.2) =
      mean (fun label : State => mean (fun root : State => score (label,root))) := by
  have different (label : State) : Fixed.nodeAddress label 0 ≠ Round169.leafOne salt := by
    intro eq
    have lengths := congrArg List.length eq
    have pl : (Fixed.nodeAddress label 0).length = 65 := by
      simp only [Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length]
    have ll : (Round169.leafOne salt).length = 514 := by
      simp only [Round169.leafOne,List.length_append,List.length_cons,List.length_nil,
        List.length_replicate,bytes_length]
    rw [pl,ll] at lengths
    omega
  simp only [oneLeaf,lazyMean,emptyTable,put,if_neg (different _)]

/-- Exact conditional slice after the root is public and its distinct-input
answer collision with the leaf has been excluded. -/
def rootSlice (root : State) (score : State → ℚ) : ℚ :=
  mean (fun label : State => if label ≠ root then score label else 0) /
    mean (fun label : State => if label ≠ root then (1:ℚ) else 0)

/-- The slice is nonempty. Its probability is 1 - 1/card State. -/
theorem rootSlice_denominator (root : State) :
    mean (fun label : State => if label ≠ root then (1:ℚ) else 0) =
      1 - 1/(Fintype.card State : ℚ) := by
  have eq : (fun label : State => if label ≠ root then (1:ℚ) else 0) =
      (fun label : State => 1 - (if label = root then (1:ℚ) else 0)) := by
    funext label; split_ifs <;> simp_all
  rw [eq]
  simp [mean,Finset.sum_sub_distrib]
  norm_num

/-- Literal normalized uniformity off Collision is false even before a
suffix runs: the public root itself has zero conditional leaf probability. -/
theorem conditional_uniformity_counterexample (root : State) :
    0 < mean (fun label : State => if label ≠ root then (1:ℚ) else 0) ∧
    rootSlice root (fun label => if label = root then (1:ℚ) else 0) = 0 ∧
    mean (fun label : State => if label = root then (1:ℚ) else 0) =
      1/(2:ℚ)^256 ∧
    rootSlice root (fun label => if label = root then (1:ℚ) else 0) ≠
      mean (fun label : State => if label = root then (1:ℚ) else 0) := by
  have den := rootSlice_denominator root
  rw [Round168.seed_card,Nat.cast_pow,Nat.cast_ofNat] at den
  have diagonal : mean (fun label : State => if label = root then (1:ℚ) else 0) =
      1/(2:ℚ)^256 := by
    simp [mean]
    norm_num
  have zero : rootSlice root (fun label => if label = root then (1:ℚ) else 0) = 0 := by
    unfold rootSlice
    have numerator : (fun label : State =>
        if label ≠ root then (if label = root then (1:ℚ) else 0) else 0) = fun _ => 0 := by
      funext label; split_ifs <;> simp_all
    rw [numerator,mean_const,zero_div]
  refine ⟨by rw [den]; norm_num,zero,diagonal,?_⟩
  rw [zero,diagonal]
  norm_num

#print axioms indexed_root_issued
#print axioms campaign_root_issued
#print axioms round168_leaf_ne_public_root
#print axioms oneLeaf_product
#print axioms rootSlice_denominator
#print axioms conditional_uniformity_counterexample
end AspisRR.Round171
end
