import AspisRRBlitzB2cW4Transport
import AspisRRBlitzB2cW3Local

/-! Repaired local consumers: E is effective for the provider call, K for the
verifier submission, and H for the raw lane. Receipt survival is explicit. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW4
open FS AspisR1 AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.RealReuseKS AspisRR.Round116.CachedScanner
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14

/-- Effective provider grammar, then raw receipt transport, then the unchanged
partial-tree/scanner argument. Query and path transport remain separate. -/
theorem local_top_node_only {O : Type}
    (D : LiteralByteProtocol.Decoder) (P : Prover) (K E H : Bytes → State)
    (lane : View Bytes State O) (iv : State) (Q : Nat) (targets : List State)
    (kind : Nat) (root : State) (l r : PartialTree State 17)
    (auxLog : List (Bytes × State)) (own : List (Opening Bytes State 17))
    (accepted : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true)
    (queryReads : VerifierQueryReadResidual
      (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).1 lane.1)
    (pathCheck : VerifierRootCheckResidual D P K lane.1 kind (node l.root r.root))
    (onlyOwn : Opening.ProviderReadsOwnPaths node E own (auxLog.map Prod.fst))
    (auxConsistent : ∀ av ∈ auxLog, av.2 = E av.1)
    (ownLogged : ∀ p ∈ own, ∀ a ∈ p.reads node E, (a, E a) ∈ lane.1)
    (provider : ProviderFrontierResidual l r auxLog targets)
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (budget : firstReads emptyTable lane.1 ≤ Q) :
    (∃ (x : AspisRR.Public) (a : Bytes) (ss bs : Fin 8 → State),
      AspisRR.Round84.Frame x .opening a ∧ ChainReceipt a ss bs lane ∧
      AspisRR.Round102.RawScannerInside
        (AspisRR.Round70.pullback kind (Opening.positions (.branch root l r)).toFinset) bs) ∨
      BinCombinedMerkleCollision.Coll iv Q lane ∨ TargetHit targets lane := by
  obtain ⟨rawReads, rawAux, rawOwn⟩ := own_paths_raw_transfer E H own auxLog lane.1
    onlyOwn auxConsistent ownLogged consistent
  exact BlitzB2cW2.local_top_node_only D P K H lane iv Q targets kind root l r auxLog own
    accepted queryReads pathCheck rawReads rawAux rawOwn provider consistent budget

/-- A verifier segment runs under K, not under either raw H or the earlier
provider E. Only its below-hit receipts are transported; the top is excluded. -/
theorem local_provider_root_containment {O : Type} {m : Nat}
    (iv : State) (Q : Nat) (K E H : Bytes → State) (lane : View Bytes State O)
    (targets : List State) (root : State) (l r : BlitzB2cW2.PartialTree State 17)
    (patch : Bytes × State) (own : List (BlitzB2cW2.Opening Bytes State 18))
    (opened : Finset Nat) (aux : List (Bytes × State))
    (p : BlitzB2cW2.Opening Bytes State (m+1))
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (budget : firstReads emptyTable lane.1 ≤ Q)
    (onlyOwn : ProviderBelowReads E own aux)
    (positions : ProviderPositions root l r own opened)
    (construction : ProviderConstruction l r aux)
    (frontier : ProviderFrontier l r targets)
    (closing : ProviderClosingPoint E patch root l r own)
    (auxConsistent : ∀ av ∈ aux, av.2 = E av.1)
    (ownLogged : ∀ op ∈ own, ∀ a ∈ (op.reads node E).tail, (a,E a) ∈ lane.1)
    (typed : Opening.LeafTyped SaltedLeaf p)
    (logged : ∀ a ∈ (p.reads node K).tail, (a,K a) ∈ lane.1)
    (hitAddress : p.address node K = patch.1) :
    (m = 17 ∧ p.position ∈ opened) ∨
      BinCombinedMerkleCollision.Coll iv Q lane ∨ TargetHit targets lane := by
  obtain ⟨rawReads, rawClosing, rawAux, rawOwn⟩ := provider_raw_transfer E H own aux lane.1
    patch root l r onlyOwn closing auxConsistent ownLogged consistent
  have agree := below_agreement K H lane.1 p consistent logged
  obtain ⟨addressEq, readsEq⟩ := Opening.top_address_congr node K H p agree
  have rawLogged : ∀ a ∈ (p.reads node H).tail, (a,H a) ∈ lane.1 := by
    intro a ha
    rw [readsEq] at ha
    rw [agree a ha]
    exact logged a ha
  exact BlitzB2cW3.local_provider_root_containment iv Q H lane targets root l r patch own
    opened aux p consistent budget rawReads positions construction frontier rawClosing
    rawAux rawOwn typed rawLogged (addressEq.trans hitAddress)

#check @local_top_node_only
#print axioms local_top_node_only
#check @local_provider_root_containment
#print axioms local_provider_root_containment
end AspisRR.BlitzB2cW4
end
