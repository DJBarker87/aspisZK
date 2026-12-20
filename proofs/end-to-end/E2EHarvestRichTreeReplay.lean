import E2EHarvestRichCountedRejection
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

def readsAgree {A : Type} (H K : Oracle) (prog : Program Bytes State A) : Prop :=
  ∀ a ∈ (eval H prog).1.map Prod.fst, K a = H a

theorem reads_first {A B : Type} {H K : Oracle} (prog : Program Bytes State A)
    (f : A → Program Bytes State B) (h : readsAgree H K (AspisV8R19.OracleProgramOps.bind prog f)) :
    readsAgree H K prog := by
  intro a ha
  apply h
  rw [eval_bind,List.map_append]
  exact List.mem_append_left _ ha

theorem tree_rejection (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (proof : Slice U8) (p : Parsed) (q : Fin 22 → Fin 262144)
    (wire : p.wire = proof.val.map byteOf) (root : DigestBytes)
    (tree : Usize) (kind : tree.val ≤ 2) (read : 28359 ≤ proof.val.length)
    (bad : keyTreeCall H proof q root tree ≠ .ok (.Ok ())) :
    keyTreeCall H proof q root tree =
      match (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
      | none => .ok (.Err verifier.Error.Merkle)
      | some live => if (layoutStop tree).val ≤ proof.val.length then
          rejectedTree live (rangeSlice proof (layoutStart tree).val (layoutStop tree).val)
        else .fail .panic := by
  have scan := keyTreeCall_hashLeaves H proof p q wire root tree read
  cases leaves : (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
  | none => rw [leaves] at scan; exact scan
  | some live =>
    rw [leaves] at scan
    obtain ⟨idx,val,n,_,bound,rep,src⟩ := scan
    rw [src,leafFinish_slot H proof root tree idx val n kind] at bad ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at bad
      rw [← rep]
      exact counted_rejection contract H root idx val n _ bound bad
    · rfl

theorem tree_replay (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H K : Oracle) (proof : Slice U8) (p : Parsed) (q : Fin 22 → Fin 262144)
    (wire : p.wire = proof.val.map byteOf)
    (tree : Usize) (kind : tree.val ≤ 2) (read : 28359 ≤ proof.val.length)
    (agree : readsAgree H K (AspisOneTx.verifyMerged p q tree.val)) :
    keyTreeCall H proof q (bytesOf (committedRoot p tree.val)) tree =
    keyTreeCall K proof q (bytesOf (committedRoot p tree.val)) tree := by
  have verdict := OracleProgramReplay.eval_eq_of_agrees H K _ agree
  have pass := keyTreeCall_verifyMerged contract H proof p q wire tree kind
  have pass' := keyTreeCall_verifyMerged contract K proof p q wire tree kind
  rw [verdict] at pass'
  by_cases ok : (eval H (AspisOneTx.verifyMerged p q tree.val)).2 = true
  · exact (pass.mpr ok).trans (pass'.mpr ok).symm
  unfold AspisOneTx.verifyMerged AspisOneTx.slotB at agree
  have leaves := OracleProgramReplay.eval_eq_of_agrees H K _ (reads_first _ _ agree)
  rw [tree_rejection contract H proof p q wire _ tree kind read (mt pass.mp ok),
      tree_rejection contract K proof p q wire _ tree kind read (mt pass'.mp ok),leaves]

#print axioms tree_replay

end AspisE2E.PortH.G1.Labelled
