import AspisRR323Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round323
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321 AspisRR.Round322
attribute [local instance] Classical.propDecidable

/-- The selected verifier contributes its actual reads to the full interleaved log. -/
theorem genNK_verifier_reads (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (i : Nat) (inp : Input)
    (selected : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp) :
    ∀ entry ∈ (eval H (HitMass.verifier D d inp)).1,
      entry ∈ (eval H (erase (genNK node tape C D d))).1 := by
  obtain ⟨tail,split⟩ := countedSegmentAt_verifier_prefix (Round196.sampleN tape)
    (callCodeN node tape) Round155.tape Round155.tape D d C 0 [] [] 0
    Round168.Fixed.initial [] i H inp selected
  intro entry member
  rw [← congrArg Prod.fst (run_projection H (genNK node tape C D d))]
  change entry ∈ (run H (genNK node tape C D d)).1
  change (run H (genNK node tape C D d)).1 = _ at split
  rw [split]
  exact List.mem_append_left _ (List.mem_append_right _ member)

/-- Accepted paths are constructed from the selected submission, with their reads in genNK. -/
theorem genNK_accepted_paths (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (i : Nat) (inp : Input)
    (selected : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D (RoundKS14.decision (childrenNode node))
      C 0 Round168.Fixed.initial i)).2 = some inp)
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true) :
    ∃ p q, parseReachedS inp.stored (reached40 D (.done inp) H) = some p ∧
      queries (take33 (reached40 D (.done inp) H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          RoundKS28.fold (childrenNode node) path (H (leaf p kind pos)) H = committedRoot p kind ∧
          Round50.RecordedInputs H
            (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1
            (fullTrace node H path (leaf p kind pos)) := by
  have original : eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) (.done inp)) =
      ( (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).1,
        (inp, (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2)) := by
    simp only [HitMass.original_eval,eval,List.nil_append]
  obtain ⟨p,q,parsed,queried,paths⟩ := accepted_paths node D (.done inp) H (by rw [original]; exact accepted)
  refine ⟨p,q,parsed,queried,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,recorded⟩ := paths kind hk pos hpos
  refine ⟨path,root,?_⟩
  intro a mem
  have member := recorded a mem
  rw [original] at member
  exact genNK_verifier_reads node tape C D (RoundKS14.decision (childrenNode node)) H i inp
    selected (a,H a) member

/-- No comparison path is supplied: acceptance constructs it and its log membership. -/
theorem genNK_accepted_saved_authentication (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (i : Nat) (inp : Input)
    (selected : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D (RoundKS14.decision (childrenNode node))
      C 0 Round168.Fixed.initial i)).2 = some inp)
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true) :
    ∃ p q, parseReachedS inp.stored (reached40 D (.done inp) H) = some p ∧
      queries (take33 (reached40 D (.done inp) H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
      ∀ v ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2,
      ∀ t l, Round49.Saved v.call.privateRun t l →
        l.position = index q kind pos → l.root = committedRoot p kind →
        l.address = leaf p kind pos ∨ BinCombinedMerkleCollision.Coll iv Q
          (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) := by
  obtain ⟨p,q,parsed,queried,paths⟩ := genNK_accepted_paths node tape C D H i inp selected accepted
  refine ⟨p,q,parsed,queried,?_⟩
  intro kind hk pos hpos v member t l saved position root
  have comparison := paths kind hk pos hpos
  rw [← position] at comparison
  obtain ⟨path,fold,recorded⟩ := comparison
  exact genNK_saved_authentication node width head injective tape C D
    (RoundKS14.decision (childrenNode node)) H iv Q budget v member t l saved path
    (leaf p kind pos) recorded (fold.trans root.symm)

/-- Item 29 discharges the node shape and injectivity conditions. -/
theorem item29_decision : RoundKS14.decision (childrenNode item29Node) =
    RoundKS14.decision RoundKS14.separatedNode := rfl

#print axioms genNK_verifier_reads
#print axioms genNK_accepted_paths
#print axioms genNK_accepted_saved_authentication
#print axioms item29_decision
end AspisRR.Round323
end
