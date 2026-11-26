import AspisRR320Honest
import AspisRR319Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundKSC3 AspisRR.RoundKSW4 AspisRR.Round318
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts AspisCharge40
open AspisV8R19.AdaptiveFirstReadLaw DecodedFirstReadUnionBound
attribute [local instance] Classical.propDecidable

/-- One chain envelope per honest call. -/
def honestCallCharge : ℚ := (16365/100000:ℚ)/(2:ℚ)^100

theorem honestCallCharge_nonneg : 0 ≤ honestCallCharge := by
  unfold honestCallCharge
  positivity

theorem item29_NodeDec_none (l r : State) (T : Table Bytes State) :
    NodeDec (item29Node l r) T = none := by
  change NodeDecOf RoundKS23.node (item29Node l r) T = none
  rw [NodeDecOf_eq]
  exact (decoder_domain _ _ _).mpr (item29_node_separated l r T)

/-- Leaves remain salted-leaf inputs; every internal node uses the parameter. -/
theorem indexedLog_class (node : NodeAddress) (σ : Leaf → Nat → State) (b : Leaf)
    (K : Bytes → State) (n i : Nat) (q : Bytes × State)
    (hq : q ∈ indexedLog node σ b K n i) :
    (∃ j, q.1 = indexedAddress σ b j) ∨ ∃ l r, q.1 = node l r := by
  induction n generalizing i with
  | zero =>
    simp only [indexedLog, List.mem_singleton] at hq
    exact Or.inl ⟨i, congrArg Prod.fst hq⟩
  | succ n ih =>
    simp only [indexedLog, List.mem_append, List.mem_singleton] at hq
    rcases hq with (hl | hr) | hn
    · exact ih _ hl
    · exact ih _ hr
    · exact Or.inr ⟨_, _, congrArg Prod.fst hn⟩

/-- Literal all-node wording excludes the tree's leaf reads. -/
theorem leaf_not_item29Node (σ : Leaf → Nat → State) (b : Leaf) (i : Nat) (l r : State) :
    indexedAddress σ b i ≠ item29Node l r := by
  intro h
  have hl := congrArg List.length h
  have hw := item29_node_length l r
  have hleaf := Round196.leaf_width_N σ b i
  have impossible : (514:Nat) = 66 := hleaf.symm.trans (hl.trans hw)
  norm_num at impossible

theorem not_all_tree_reads_nodeC (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (i : Nat) : ¬ ∀ q ∈ indexedLog item29Node σ b K 0 i,
      ∃ l r, q.1 = item29Node l r := by
  intro hall
  obtain ⟨l, r, h⟩ := hall (indexedAddress σ b i, K (indexedAddress σ b i)) List.mem_cons_self
  exact leaf_not_item29Node σ b i l r h

/-- Tree reads are unconditionally decoder-dead, at every table. -/
theorem indexedLog_dead (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (n i : Nat) (q : Bytes × State) (hq : q ∈ indexedLog item29Node σ b K n i)
    (T : Table Bytes State) : NodeDec q.1 T = none := by
  rcases indexedLog_class item29Node σ b K n i q hq with ⟨j, hj⟩ | ⟨l, r, hn⟩
  · rw [hj]
    change NodeDecOf RoundKS23.node _ T = none
    rw [NodeDecOf_eq]
    exact (decoder_domain _ _ _).mpr
      (Round215.decFinal_none_leaf _ (Round215.indexedAddress_leafShape σ b j) T)
  · rw [hn]
    exact item29_NodeDec_none l r T

theorem indexed_route_zero (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (n i : Nat) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((indexedLog item29Node σ b K n i).map (fun q => (false,q))) = 0 := by
  rw [honest_route_eq_old]
  apply RoundKS5.weight_zero_of_none
  intro q hq T
  rcases indexedLog_class item29Node σ b K n i q hq with ⟨j, hj⟩ | ⟨l, r, hn⟩
  · rw [hj]
    exact Round215.decFinal_none_leaf _ (Round215.indexedAddress_leafShape σ b j) T
  · rw [hn]
    exact item29_node_separated l r T

theorem joint_route_sharp (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (x : Public) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((jointLog item29Node σ b 18 K x).map (fun q => (false,q))) ≤ honestCallCharge := by
  unfold jointLog
  rw [List.map_append, List.map_append, Round319.route_append, Round319.route_append,
    indexed_route_zero, zero_add]
  have htail : ∀ T' : Table Bytes State,
      routeWeightDec NodeDec T'
        ([(Fixed.challengeInput (Round77.buildState K x
            (indexedValue item29Node σ b K 18 0) Round87.payload 71),
           K (Fixed.challengeInput (Round77.buildState K x
            (indexedValue item29Node σ b K 18 0) Round87.payload 71))),
          (indexedAddress σ b 0,K (indexedAddress σ b 0)),
          (indexedAddress σ b 1,K (indexedAddress σ b 1))].map (fun q => (false,q))) = 0 := by
    intro T'
    rw [honest_route_eq_old]
    apply RoundKS5.weight_zero_of_none
    intro q hq T''
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Round216.challenge_dead _ T''
    · exact Round215.decFinal_none_leaf _ (Round215.indexedAddress_leafShape σ b 0) T''
    · exact Round215.decFinal_none_leaf _ (Round215.indexedAddress_leafShape σ b 1) T''
  rw [htail, add_zero]
  exact chain_route_units K x _ _

theorem call_route_sharp (tape : Nat → State) (seed : Fin 1) (x : Public)
    (h : History) (H : Bytes → State) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((eval H (callCodeN item29Node tape seed x h)).1.map (fun q => (false,q))) ≤
        honestCallCharge := by
  simp only [callCodeN, publishedCode, published_eval, codeAt, jointCode]
  split_ifs with hx
  · rw [joint_eval]
    exact joint_route_sharp _ _ _ _ _
  · simpa only [eval, List.map_nil, routeWeightDec] using honestCallCharge_nonneg

#print axioms honestCallCharge_nonneg
#print axioms item29_NodeDec_none
#print axioms indexedLog_class
#print axioms leaf_not_item29Node
#print axioms not_all_tree_reads_nodeC
#print axioms indexedLog_dead
#print axioms indexed_route_zero
#print axioms joint_route_sharp
#print axioms call_route_sharp
end AspisRR.Round320
end
