import AspisRRBlitzB2cW2Local

/-! A single data witness shared by all three first-wave residuals. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW2
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.BlitzB2c AspisRR.RealCaseR AspisRR.Round116.CachedScanner
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

def modelAbsorb (D : LiteralByteProtocol.Decoder) (P : Prover) (K : Bytes → State) : Bytes :=
  if h : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true then
    Classical.choose (Classical.choose_spec (accepted_query_frame D P K h))
  else []

/-- No proofs are stored; this is a deterministic choice from the model's own
accepted query chain. The canonical cut is applied only afterwards. -/
def modelRootData (D : LiteralByteProtocol.Decoder) (P : Prover) (K : Bytes → State)
    (inv : Finset (Fin (2^18))) : RootData :=
  let a := modelAbsorb D P K
  { cut := 0, read := (a, K a), req := ⟨a, inv⟩,
    states := fun i => AspisRR.Round102.chainState K a i.val,
    blocks := fun i => K (Fixed.challengeInput (AspisRR.Round102.chainState K a i.val)) }

theorem modelAbsorb_spec (D : LiteralByteProtocol.Decoder) (P : Prover) (K : Bytes → State)
    (accepted : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ x : AspisRR.Public, AspisRR.Round84.Frame x .opening (modelAbsorb D P K) ∧
      ChainReceipt (modelAbsorb D P K)
        (fun i => AspisRR.Round102.chainState K (modelAbsorb D P K) i.val)
        (fun i => K (Fixed.challengeInput (AspisRR.Round102.chainState K (modelAbsorb D P K) i.val)))
        ((eval K (AspisR33.HitMass.original D (decision separatedNode) P)).1, ()) ∧
      ∀ i : Fin 8, AspisRR.Round77.actualQueryInput D K (AspisR33.Run.input P K) i.val =
        Fixed.challengeInput (AspisRR.Round102.chainState K (modelAbsorb D P K) i.val) := by
  unfold modelAbsorb
  rw [dif_pos accepted]
  exact ⟨_, Classical.choose_spec (Classical.choose_spec (accepted_query_frame D P K accepted))⟩

theorem model_data_chain {O : Type} (D : LiteralByteProtocol.Decoder) (P : Prover)
    (K : Bytes → State) (lane : View Bytes State O) (inv : Finset (Fin (2^18)))
    (accepted : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true)
    (survives : VerifierQueryReadResidual
      (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).1 lane.1) :
    ∃ x : AspisRR.Public,
      AspisRR.Round84.Frame x .opening (modelRootData D P K inv).req.absorb ∧
      ChainReceipt (modelRootData D P K inv).req.absorb
        (modelRootData D P K inv).states (modelRootData D P K inv).blocks lane := by
  obtain ⟨x, frame, receipt, _⟩ := modelAbsorb_spec D P K accepted
  exact ⟨x, frame, receipt_of_query_reads _ lane _ _ _ x frame receipt survives⟩

/-- Inventory/scanner correspondence for the SAME chosen chain data. -/
theorem model_data_inventory (D : LiteralByteProtocol.Decoder) (P : Prover)
    (K : Bytes → State) (kind : Nat) (opened : Finset Nat)
    (accepted : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true)
    (paths : ∀ q, queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P K)) = some q →
      ∀ pos : Fin 22, index q kind pos.val ∈ opened) :
    AspisRR.Round102.RawScannerInside
      (modelRootData D P K (AspisRR.Round70.pullback kind opened)).req.inv
      (modelRootData D P K (AspisRR.Round70.pullback kind opened)).blocks := by
  obtain ⟨p, q, _, _, parsed, query, _, _⟩ :=
    AspisRR.RoundKS22.accepted_parts separatedNode D P K accepted
  obtain ⟨_, _, b, _, shape, _⟩ :=
    AspisRR.Round327.parsed_prefix D (decision separatedNode) P K p parsed
  obtain ⟨_, _, _, addresses⟩ := modelAbsorb_spec D P K accepted
  apply raw_inside_of_one_tree _ q kind opened _ (paths q query)
  have scan := actual_scanner_output D P K q query (b 31) (shape 31 (by omega) (by omega))
  simpa only [addresses, modelRootData] using scan

/-- Prefix framing and cached membership are now derived for this same witness.
Only the explicit one-decoder equality remains, alongside a provider count. -/
theorem model_data_prefix {O : Type} (D : LiteralByteProtocol.Decoder) (P : Prover)
    (K H : Bytes → State) (lane : View Bytes State O) (iv : State) (Q : Nat)
    (inv : Finset (Fin (2^18))) (raw : List (Bytes × State) → Bytes → Option Req)
    (accepted : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true)
    (survives : VerifierQueryReadResidual
      (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).1 lane.1)
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (budget : firstReads emptyTable lane.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q lane)
    (cap : inv.card ≤ 264)
    (decode : PrefixDecodeResidual raw lane (modelRootData D P K inv)) :
    PrefixProposal raw lane (canonicalCut lane (modelRootData D P K inv)) := by
  obtain ⟨x, frame, receipt⟩ := model_data_chain D P K lane inv accepted survives
  exact canonical_prefix_of_decode raw H iv Q lane _ x frame consistent budget clean receipt cap decode

#check @modelAbsorb_spec
#print axioms modelAbsorb_spec
#check @model_data_chain
#print axioms model_data_chain
#check @model_data_inventory
#print axioms model_data_inventory
#check @model_data_prefix
#print axioms model_data_prefix
end AspisRR.BlitzB2cW2
end
