import AspisRRBlitzB2cW3Provider
import AspisRRBlitzB2cW3Reads
import AspisRRBlitzB2cW3Depth
import AspisRRBlitzB2cW3Prefix

/-! Local root-hit corollary and concrete-submission source adapter. This is
not a global hRt theorem: canonical-prefix ownership remains uninstantiated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW3
open HonestCall HonestCall.Rev2
open FS AspisV8PairedCommitment AspisR1 AspisRR.BlitzB2cW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.RealReuseKS AspisRR.RealKSBridge AspisRR.RealCoupling
open OraclePortStoredExperimentC4

theorem submission_source_reads (D : Decoder) (i : Input) (K : Bytes → State) :
    (eval K (AspisR33.HitMass.original D dsep (.done i))).1 =
      (progRun K (verifyI D i)).2 := by
  rw [verifyI_reads, AspisR33.HitMass.original_eval]
  rfl

theorem submission_source_verdict (D : Decoder) (i : Input) (K : Bytes → State) :
    (eval K (AspisR33.HitMass.original D dsep (.done i))).2.2 =
      (progRun K (verifyI D i)).1 := by
  rw [AspisR33.HitMass.original_eval]
  change (eval K (AspisR33.HitMass.verifier D dsep i)).2 = _
  exact (congrArg Prod.fst (progRun_toHC K (AspisR33.HitMass.verifier D dsep i))).symm

private theorem leaf_recorded_mono {A D : Type} {n : Nat}
    (leaf : A → Prop) (tree : BlitzB2cW2.PartialTree D n) (src dst : List (A × D))
    (sub : ∀ av ∈ src, av ∈ dst) (h : PartialTree.LeafRecorded leaf src tree) :
    PartialTree.LeafRecorded leaf dst tree := by
  induction tree with
  | sealed _ => trivial
  | leaf _ => obtain ⟨a, ha, read⟩ := h; exact ⟨a, ha, sub _ read⟩
  | branch _ l r il ir => exact ⟨il h.1, ir h.2⟩

/-- Exact provider-only mathematical corollary for ONE actual root-hit path
segment with plain below-hit reads. It proves depth and provider-position
ownership together; no verifier conclusion is a provider hypothesis. -/
theorem local_provider_root_containment {O : Type} {m : Nat}
    (iv : State) (Q : Nat) (H : Bytes → State) (lane : View Bytes State O)
    (targets : List State) (root : State) (l r : BlitzB2cW2.PartialTree State 17)
    (patch : Bytes × State) (own : List (BlitzB2cW2.Opening Bytes State 18))
    (opened : Finset Nat) (aux : List (Bytes × State))
    (p : BlitzB2cW2.Opening Bytes State (m+1))
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (budget : firstReads emptyTable lane.1 ≤ Q)
    (onlyOwn : ProviderBelowReads H own aux)
    (positions : ProviderPositions root l r own opened)
    (construction : ProviderConstruction l r aux)
    (frontier : ProviderFrontier l r targets)
    (closing : ProviderClosingPoint H patch root l r own)
    (auxConsistent : ∀ av ∈ aux, av.2 = H av.1)
    (ownLogged : ∀ op ∈ own, ∀ a ∈ (op.reads node H).tail, (a,H a) ∈ lane.1)
    (typed : Opening.LeafTyped SaltedLeaf p)
    (logged : ∀ a ∈ (p.reads node H).tail, (a,H a) ∈ lane.1)
    (hitAddress : p.address node H = patch.1) :
    (m = 17 ∧ p.position ∈ opened) ∨
      BinCombinedMerkleCollision.Coll iv Q lane ∨ TargetHit targets lane := by
  have auxSub : ∀ av ∈ aux, av ∈ lane.1 := by
    intro av hav
    obtain ⟨op, hop, ha⟩ := onlyOwn av hav
    have read := ownLogged op hop av.1 ha
    simpa only [← auxConsistent av hav, Prod.mk.eta] using read
  have builtL := recorded_mono l aux lane.1 auxSub construction.1
  have builtR := recorded_mono r aux lane.1 auxSub construction.2.1
  have leavesL := leaf_recorded_mono SaltedLeaf l aux lane.1 auxSub construction.2.2.1
  have leavesR := leaf_recorded_mono SaltedLeaf r aux lane.1 auxSub construction.2.2.2
  have top : p.address node H = node l.root r.root := hitAddress.trans (congrArg Prod.fst closing.1)
  rcases closing_depth_or_bad iv Q H lane targets l r p consistent budget
    ⟨builtL,builtR⟩ ⟨leavesL,leavesR⟩ typed logged frontier top with depth | bad
  · subst m
    rcases below_programmed_top iv Q H lane targets root l r p consistent budget
      builtL builtR logged frontier top with inside | bad
    · exact Or.inl ⟨rfl, positions.2.1 _ inside⟩
    · exact Or.inr bad
  · exact Or.inr bad

#check @submission_source_reads
#print axioms submission_source_reads
#check @submission_source_verdict
#print axioms submission_source_verdict
#check @local_provider_root_containment
#print axioms local_provider_root_containment
end AspisRR.BlitzB2cW3
end
