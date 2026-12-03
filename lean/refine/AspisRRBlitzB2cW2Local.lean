import AspisRRBlitzB2cW2Scanner
import AspisRRBlitzB2cW2Descent
import AspisRRBlitzB2cW2Transfer

/-! Final execution-local reduction. Remaining obligations mention a verifier
path check or provider read set, not the desired Case-R event or inventory
containment. No concrete provider is claimed to satisfy these obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW2
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.BlitzB2c AspisRR.RealCaseR AspisRR.Round116.CachedScanner
open AspisRR.RealReuseKS
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

/-- ONE verifier's path check at a specified patched root address. This is the
remaining top-depth/path-extraction obligation, not a coverage assumption. -/
def VerifierRootCheckResidual (D : LiteralByteProtocol.Decoder) (P : Prover)
    (K : Bytes → State) (laneLog : List (Bytes × State)) (kind : Nat) (top : Bytes) : Prop :=
  ∀ q, queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P K)) = some q →
    ∀ pos : Fin 22, ∃ path : Opening Bytes State 18,
      path.position = index q kind pos.val ∧ path.address node K = top ∧
      ∀ a ∈ (path.reads node K).tail, (a, K a) ∈ laneLog

/-- Recorded partial trees are monotone in the containing read log. -/
theorem recorded_mono {n : Nat} (tree : PartialTree State n)
    (source target : List (Bytes × State))
    (sub : ∀ av ∈ source, av ∈ target)
    (built : tree.Recorded node source) : tree.Recorded node target := by
  induction tree with
  | sealed _ => trivial
  | leaf _ => trivial
  | branch _ l r il ir => exact ⟨sub _ built.1, il built.2.1, ir built.2.2⟩

/-- The explicit provider premise is USED to transport construction receipts.
It quantifies over its own below-root reads only; no verifier appears in it. -/
theorem provider_recorded_on_lane {n : Nat} (tree : PartialTree State n)
    (H : Bytes → State) (auxLog laneLog : List (Bytes × State))
    (own : List (Opening Bytes State 17))
    (onlyOwn : Opening.ProviderReadsOwnPaths node H own (auxLog.map Prod.fst))
    (auxConsistent : ∀ av ∈ auxLog, av.2 = H av.1)
    (ownLogged : ∀ p ∈ own, ∀ a ∈ p.reads node H, (a, H a) ∈ laneLog)
    (built : tree.Recorded node auxLog) : tree.Recorded node laneLog := by
  apply recorded_mono tree auxLog laneLog _ built
  intro av hav
  obtain ⟨p, hp, ha⟩ := onlyOwn av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩)
  have logged := ownLogged p hp av.1 ha
  simpa only [← auxConsistent av hav, Prod.mk.eta] using logged

/-- Third approach: execution transport, then partial-tree descent, then the
ACTUAL scanner. This is TopNodeOnly's mathematical content for ONE accepted
model verifier and ONE root. The explicit provider read-set premise is used. -/
theorem local_top_node_only {O : Type}
    (D : LiteralByteProtocol.Decoder) (P : Prover) (K H : Bytes → State)
    (lane : View Bytes State O) (iv : State) (Q : Nat) (targets : List State)
    (kind : Nat) (root : State) (l r : PartialTree State 17)
    (auxLog : List (Bytes × State)) (own : List (Opening Bytes State 17))
    (accepted : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true)
    (queryReads : VerifierQueryReadResidual
      (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).1 lane.1)
    (pathCheck : VerifierRootCheckResidual D P K lane.1 kind (node l.root r.root))
    (onlyOwn : Opening.ProviderReadsOwnPaths node H own (auxLog.map Prod.fst))
    (auxConsistent : ∀ av ∈ auxLog, av.2 = H av.1)
    (ownLogged : ∀ p ∈ own, ∀ a ∈ p.reads node H, (a, H a) ∈ lane.1)
    (provider : ProviderFrontierResidual l r auxLog targets)
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (budget : firstReads emptyTable lane.1 ≤ Q) :
    (∃ (x : AspisRR.Public) (a : Bytes) (ss bs : Fin 8 → State),
      AspisRR.Round84.Frame x .opening a ∧ ChainReceipt a ss bs lane ∧
      AspisRR.Round102.RawScannerInside
        (AspisRR.Round70.pullback kind (Opening.positions (.branch root l r)).toFinset) bs) ∨
      BinCombinedMerkleCollision.Coll iv Q lane ∨ TargetHit targets lane := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q lane
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit targets lane
  · exact Or.inr (Or.inr hit)
  left
  apply accepted_chain_scanner D P K lane kind _ accepted queryReads
  intro q hq pos
  obtain ⟨path, position, top, below⟩ := pathCheck q hq pos
  have agree : ∀ a ∈ (path.reads node K).tail, H a = K a :=
    fun a ha => (consistent _ (below a ha)).symm
  obtain ⟨addressEq, readsEq⟩ := Opening.top_address_congr node K H path agree
  have logged : ∀ a ∈ (path.reads node H).tail, (a, H a) ∈ lane.1 := by
    intro a ha
    rw [readsEq] at ha
    rw [agree a ha]
    exact below a ha
  have result := below_programmed_top iv Q H lane targets root l r path consistent budget
    (provider_recorded_on_lane l H auxLog lane.1 own onlyOwn auxConsistent ownLogged provider.1)
    (provider_recorded_on_lane r H auxLog lane.1 own onlyOwn auxConsistent ownLogged provider.2.1)
    logged provider.2.2 (addressEq.trans top)
  rcases result with inside | bad
  · exact List.mem_toFinset.mpr (position ▸ inside)
  · exact (bad.elim coll hit).elim

/-- Local bridge to exactly EventAt: no extra selector-validity premise.
The one-object prefix-decoder equality is the remaining selection condition. -/
theorem local_caseR_event {O : Type}
    (H : Bytes → State) (lane : View Bytes State O) (iv : State) (Q : Nat)
    (x : AspisRR.Public) (w : RootData)
    (frame : AspisRR.Round84.Frame x .opening w.req.absorb)
    (receipt : ChainReceipt w.req.absorb w.states w.blocks lane)
    (inside : AspisRR.Round102.RawScannerInside w.req.inv w.blocks)
    (cap : w.req.inv.card ≤ 264)
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (budget : firstReads emptyTable lane.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q lane)
    (raw : List (Bytes × State) → Bytes → Option Req)
    (decode : PrefixDecodeResidual raw lane w) :
    EventAt (checkedSelector raw) iv Q [] (canonicalCut lane w).cut lane := by
  exact eventAt_of_parts raw iv Q lane (canonicalCut lane w)
    (canonicalCut_trace lane w receipt) (canonicalCut_fresh lane w)
    (canonical_prefix_of_decode raw H iv Q lane w x frame consistent budget clean receipt cap decode)
    inside budget clean

#check @recorded_mono
#print axioms recorded_mono
#check @provider_recorded_on_lane
#print axioms provider_recorded_on_lane
#check @local_top_node_only
#print axioms local_top_node_only
#check @local_caseR_event
#print axioms local_caseR_event
#print VerifierRootCheckResidual
end AspisRR.BlitzB2cW2
end
