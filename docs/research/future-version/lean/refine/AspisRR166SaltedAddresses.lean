import AspisRR166AdaptiveLaw
import AspisRR163Satisfier

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round166
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round102.install Round163.T Round163.campaign
  Round104.materialize Round154.mass

/-- The exact salted leaf frame of the round163 campaign. -/
def leafAddress (salt : Fin Round163.N → State) (i : Fin Round163.N) : Bytes :=
  [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (salt i)

theorem leafAddress_length (salt : Fin Round163.N → State) (i : Fin Round163.N) :
    (leafAddress salt i).length = 514 := by
  simp only [leafAddress,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,bytes_length]

theorem derivation_length (i : Fin Round163.N) : (Round163.address i).length = 138 := by
  norm_num [Round163.address,Round163.derive,Round84.privateTag,bytes_length]

theorem derivation_leaf_separate (salt : Fin Round163.N → State)
    (i j : Fin Round163.N) : Round163.address i ≠ leafAddress salt j := by
  intro eq
  have lengths := congrArg List.length eq
  rw [derivation_length,leafAddress_length] at lengths
  omega

theorem leafAddress_injective (salt : Fin Round163.N → State)
    (distinct : Function.Injective salt) : Function.Injective (leafAddress salt) := by
  intro i j eq
  apply distinct
  apply ReadScope.bytes_injective
  let l := Round163Core.indexedLeaf (fun _ _ => salt i) (Round156.base 0) 0 0 0
  let m := Round163Core.indexedLeaf (fun _ _ => salt j) (Round156.base 0) 0 0 0
  exact congrArg bytes (Round124.address_salt l m eq)

/-- This is the original END experiment, including its terminal verifier.
The entire observation event is preserved, not just the leaf marginals. -/
theorem satisfier_adaptive_law (D : LiteralByteProtocol.Decoder)
    (E : Round56.Observation → Prop) :
    Round154.mass (Round163.T D) E = mean (fun salt : Fin Round163.N → State =>
      if Function.Injective salt then mean (fun labels : Fin Round163.N → State =>
        lazyMean (Round104.materialize (Round163.T D))
          (Round102.install (leafAddress salt) labels
            (Round102.install Round163.address salt emptyTable))
          (fun r => if E r.2 then (1:ℚ) else 0))
      else lazyMean (Round104.materialize (Round163.T D))
        (Round102.install Round163.address salt emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0)) := by
  have law := adaptive_event_log_law (Round163.T D) Round163.N Round163.N
    Round163.address leafAddress (fun s => Function.Injective s) Round163.address_injective
    leafAddress_injective (fun s _ => derivation_leaf_separate s) E
  convert law using 1
  apply mean_congr
  intro salt
  by_cases hs : Function.Injective salt
  · simp only [if_pos hs]
    apply mean_congr
    intro labels
    apply lazyMean_congr
    intro r
    by_cases he : E r.2 <;> simp only [if_pos he,if_neg he]
  · simp only [if_neg hs]
    apply lazyMean_congr
    intro r
    by_cases he : E r.2 <;> simp only [if_pos he,if_neg he]

/-- The salt-vector exceptional branch has its derived birthday estimate.
It is retained as a branch in the equality above, with no conditioning. -/
theorem noninjective_salt_bound (N : Nat) :
    mean (fun salt : Fin N → State =>
      if ¬ Function.Injective salt then (1:ℚ) else 0) ≤ Round160.duplicateEps N := by
  have equivalent (salt : Fin N → State) :
      (¬ Function.Injective salt) ↔ ∃ i j, i < j ∧ salt i = salt j := by
    constructor
    · intro h
      have witnesses : ∃ i j, salt i = salt j ∧ i ≠ j := by
        by_contra hn
        apply h
        intro i j eq
        by_contra ne
        exact hn ⟨i,j,eq,ne⟩
      obtain ⟨i,j,eq,ne⟩ := witnesses
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨i,j,lt,eq⟩
      · exact ⟨j,i,gt,eq.symm⟩
    · rintro ⟨i,j,lt,eq⟩ injective
      exact (ne_of_lt lt) (injective eq)
  simp_rw [equivalent]
  unfold Round160.duplicateEps
  convert Round124.birthday_generic (A := State) N using 1
  apply mean_congr
  intro salt
  by_cases h : ∃ i j, i < j ∧ salt i = salt j <;> simp only [if_pos h,if_neg h]

/-- Under the staged complete oracle, each actual round163 leaf address
is the fixed second-stage address selected by its already installed salt. -/
theorem actual_leaf_address (salt labels : Fin Round163.N → State)
    (distinct : Function.Injective salt) (H : Bytes → State)
    (i : Fin Round163.N) :
    let K := complete (Round102.install (leafAddress salt) labels
      (Round102.install Round163.address salt emptyTable)) H
    Round163.indexedAddress (Round156.base (i.val / Round163.L)) K
      (i.val % Round163.L) = leafAddress salt i := by
  intro K
  have atSalt := (staged_answers Round163.N Round163.N Round163.address
    (leafAddress salt) Round163.address_injective (leafAddress_injective salt distinct)
    (derivation_leaf_separate salt) salt labels emptyTable H).1 i
  have ha : i.val / Round163.L = 0 ∨ i.val / Round163.L = 1 := by
    have := i.isLt
    dsimp [Round163.L,Round163.N] at *
    omega
  have hp : i.val % Round163.L < Round163.L := Nat.mod_lt _ (by decide)
  have hs : Round163.saltAt K (Round156.base (i.val / Round163.L))
      (Round156.base (i.val / Round163.L)) (i.val % Round163.L) =
      K (Round163.address i) := by
    rcases ha with ha | ha
    · simpa only [ha,Round163.saltAt,Round163.historyFor,Round156.base,ite_true,
        Round163.firstHistory,Round163.address] using
        Round163.sampled_salt K 0 (i.val % Round163.L) Round163.initial hp
    · simpa only [ha,Round163.saltAt,Round163.historyFor,Round156.base,
        show (1:Nat) ≠ 0 from by omega,ite_false,Round163.nextHistory,Round163.address] using
        Round163.sampled_salt K 1 (i.val % Round163.L) (Round163.afterFirst K) hp
  change [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes
    (Round163.saltAt K (Round156.base (i.val / Round163.L))
      (Round156.base (i.val / Round163.L)) (i.val % Round163.L)) = _
  change K (Round163.address i) = salt i at atSalt
  rw [hs,atSalt]
  rfl

#print axioms leafAddress_length
#print axioms derivation_length
#print axioms derivation_leaf_separate
#print axioms leafAddress_injective
#print axioms satisfier_adaptive_law
#print axioms noninjective_salt_bound
#print axioms actual_leaf_address
end AspisRR.Round166
end
