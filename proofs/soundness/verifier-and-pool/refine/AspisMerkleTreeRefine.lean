import AspisMerkleTreeDomain
import AspisMerkleLeafFinishRefine

/-! Value refinement of the emitted sorted-key/tree call on every proof slice. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

theorem verifyMerged_short_slot (H : Oracle) (proof : Slice U8) (p : Parsed)
    (q : Fin 22 → Fin 262144) (wire : p.wire = proof.val.map byteOf)
    (tree : Usize) (kindBound : tree.val ≤ 2)
    (short : ¬ (layoutStop tree).val ≤ proof.val.length) :
    (eval H (AspisOneTx.verifyMerged p q tree.val)).2 = false := by
  unfold AspisOneTx.verifyMerged AspisOneTx.slotB
  simp only [AspisV8R19.OracleProgramOps.eval_bind]
  cases outcome : (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
  | none => simp [outcome,eval]
  | some live =>
    simp only [outcome]
    exact tailB_short_slot H proof p wire tree live kindBound short

theorem keyTreeCall_missing_slot (H : Oracle) (proof : Slice U8) (p : Parsed)
    (q : Fin 22 → Fin 262144) (wire : p.wire = proof.val.map byteOf)
    (root : DigestBytes) (tree : Usize) (kindBound : tree.val ≤ 2)
    (readable : 28359 ≤ proof.val.length)
    (short : ¬ (layoutStop tree).val ≤ proof.val.length) :
    keyTreeCall H proof q root tree =
      match (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
      | none => .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
      | some _ => .fail .panic := by
  have scan := keyTreeCall_hashLeaves H proof p q wire root tree readable
  cases leaves : (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
  | none => simpa only [leaves] using scan
  | some live =>
    rw [leaves] at scan
    obtain ⟨idx,val,n,width,bound,represented,source⟩ := scan
    rw [source,leafFinish_slot H proof root tree idx val n kindBound,if_neg short]

theorem keyTreeCall_verifyMerged
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (proof : Slice U8) (p : Parsed) (q : Fin 22 → Fin 262144)
    (wire : p.wire = proof.val.map byteOf) (tree : Usize) (kindBound : tree.val ≤ 2) :
    (keyTreeCall H proof q (bytesOf (committedRoot p tree.val)) tree = .ok (.Ok ())) ↔
      (eval H (AspisOneTx.verifyMerged p q tree.val)).2 = true := by
  by_cases available : (layoutStop tree).val ≤ proof.val.length
  · have readable : 28359 ≤ proof.val.length := by
      have stopBound : 28359 ≤ (layoutStop tree).val := by
        rcases tree_cases tree kindBound with rfl | rfl | rfl <;> decide
      omega
    have scan := keyTreeCall_hashLeaves H proof p q wire (bytesOf (committedRoot p tree.val)) tree readable
    unfold AspisOneTx.verifyMerged AspisOneTx.slotB
    simp only [AspisV8R19.OracleProgramOps.eval_bind]
    cases leaves : (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
    | none =>
      rw [leaves] at scan
      simp [scan,leaves,eval]
    | some live =>
      rw [leaves] at scan
      simp only [leaves]
      obtain ⟨idx,val,n,width,bound,represented,source⟩ := scan
      rw [source]
      have finish := leafFinish_domain ContractAny H proof p wire tree idx val n kindBound bound
      simp only [if_pos available] at finish
      simpa only [represented] using finish
  · have rejected := verifyMerged_short_slot H proof p q wire tree kindBound available
    rw [rejected]
    simp only [Bool.false_eq_true,iff_false]
    by_cases readable : 28359 ≤ proof.val.length
    · have scan := keyTreeCall_hashLeaves H proof p q wire (bytesOf (committedRoot p tree.val)) tree readable
      cases leaves : (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
      | none => rw [leaves] at scan; simp [scan]
      | some live =>
        rw [leaves] at scan
        obtain ⟨idx,val,n,width,bound,represented,source⟩ := scan
        rw [source,leafFinish_slot H proof _ tree idx val n kindBound,if_neg available]
        simp
    · have splitDomain := keyTreeCall_domain H proof p q wire (bytesOf (committedRoot p tree.val)) tree
      simp only [if_neg readable] at splitDomain
      obtain ⟨before,bad,tail,equal,all,short,source⟩ := splitDomain
      rw [source]
      cases prefixResult : (eval H (hashLeavesForward p q tree.val before [])).2 <;> simp

theorem keyTreeCall_whole_domain
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (proof : Slice U8) (p : Parsed) (q : Fin 22 → Fin 262144)
    (wire : p.wire = proof.val.map byteOf) (tree : Usize) (kindBound : tree.val ≤ 2) :
    if 28359 ≤ proof.val.length then
      if (layoutStop tree).val ≤ proof.val.length then
        (keyTreeCall H proof q (bytesOf (committedRoot p tree.val)) tree = .ok (.Ok ())) ↔
          (eval H (AspisOneTx.verifyMerged p q tree.val)).2 = true
      else keyTreeCall H proof q (bytesOf (committedRoot p tree.val)) tree =
        match (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
        | none => .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
        | some _ => .fail .panic
    else ∃ before bad tail, AspisOneTx.sortedAll q tree.val = before ++ bad :: tail ∧
      (∀ pos ∈ before, 10055 + pos*832 + 832 ≤ proof.val.length) ∧
      (¬ 10055 + bad*832 + 832 ≤ proof.val.length) ∧
      keyTreeCall H proof q (bytesOf (committedRoot p tree.val)) tree =
        match (eval H (hashLeavesForward p q tree.val before [])).2 with
        | none => .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
        | some _ => .fail .panic := by
  by_cases readable : 28359 ≤ proof.val.length
  · simp only [if_pos readable]
    by_cases available : (layoutStop tree).val ≤ proof.val.length
    · simp only [if_pos available]
      exact keyTreeCall_verifyMerged ContractAny H proof p q wire tree kindBound
    · simp only [if_neg available]
      exact keyTreeCall_missing_slot H proof p q wire _ tree kindBound readable available
  · have domain := keyTreeCall_domain H proof p q wire (bytesOf (committedRoot p tree.val)) tree
    simp only [if_neg readable] at domain ⊢
    obtain ⟨before,bad,tail,equal,all,short,source⟩ := domain
    refine ⟨before,bad,tail,equal,all,short,?_⟩
    cases prefixResult : (eval H (hashLeavesForward p q tree.val before [])).2 <;>
      simpa only [prefixResult] using source

#print axioms verifyMerged_short_slot
#print axioms keyTreeCall_missing_slot
#print axioms keyTreeCall_verifyMerged
#print axioms keyTreeCall_whole_domain
end AspisRefine.Merkle
end
