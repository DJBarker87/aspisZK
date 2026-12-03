import AspisRRBlitzB2cW2Chain

/-! Scanner correspondence for the actual accepted model, without fixture
eligibility and without assuming the scanner containment conclusion. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW2
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.BlitzB2c AspisRR.RealCaseR AspisRR.Round116.CachedScanner
open AspisRR.Round77 AspisRR.Round102 AspisRR.Round111
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

/-- The actual accepted query blocks produce exactly the decoded 22 positions.
The proof reduces eight symbolic blocks, never a concrete large recurrence. -/
theorem actual_scanner_output (D : LiteralByteProtocol.Decoder) (P : Prover)
    (K : Bytes → State) (q : Fin 22 → Fin 262144)
    (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P K)) = some q)
    (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase ((AspisR33.Run.input P K).proof 31) = .payload b) :
    scanOnly 8 R0C.V3.Q22.q0
      (List.ofFn (fun i : Fin 8 => K (actualQueryInput D K (AspisR33.Run.input P K) i.val))) =
        .ok (List.ofFn (fun pos : Fin 22 => (q pos).val)) := by
  have scan := accepted_scanner D P K q query b shape
  unfold scanner QueryFirstRead.result at scan
  rw [scanOut_first] at scan
  · have payload : queryPayload (AspisR33.Run.input P K).proof = b := by
      simp only [queryPayload, shape]
    have blocks : QueryStateList.blocks SelectedTranscriptParams.params (fun a => K a.toBytes)
        (QuerySampler.state SelectedTranscriptParams.params (fun a => K a.toBytes)
          (queryState D K (AspisR33.Run.input P K).statement
            (AspisR33.Run.input P K).proof b 0)) 8 =
        List.ofFn (fun i : Fin 8 => K (actualQueryInput D K (AspisR33.Run.input P K) i.val)) := by
      simp only [QueryStateList.blocks, List.ofFn_eq_map, actualQueryInput, payload,
        queryState, QuerySampler.state, squeezeA, Addr.toBytes_ofBytes]
      rfl
    rwa [blocks] at scan
  · simp only [QueryStateList.advances, List.length_map, List.length_range, le_refl]

/-- Every raw scanner coordinate lies in the pullback of ONE tree's positions.
The other two commitment roots need not be reused. -/
theorem raw_inside_of_one_tree (blocks : Fin 8 → State) (q : Fin 22 → Fin 262144)
    (kind : Nat) (opened : Finset Nat)
    (scan : scanOnly 8 R0C.V3.Q22.q0 (List.ofFn blocks) =
      .ok (List.ofFn (fun pos : Fin 22 => (q pos).val)))
    (paths : ∀ pos : Fin 22, index q kind pos.val ∈ opened) :
    RawScannerInside (AspisRR.Round70.pullback kind opened) blocks := by
  refine ⟨_, scan, ?_⟩
  intro x hx
  obtain ⟨pos, eq⟩ := List.mem_ofFn.mp hx
  subst x
  have same : (⟨(q pos).val % 2^18, Nat.mod_lt _ (by positivity)⟩ : Fin (2^18)) = q pos :=
    Fin.ext (Nat.mod_eq_of_lt (q pos).isLt)
  rw [same]
  exact one_tree_contains_queries q kind opened paths
    (Finset.mem_image.mpr ⟨pos, Finset.mem_univ _, rfl⟩)

/-- Actual model acceptance gives an aligned chain and scanner; the only path
obligation is checked-index membership for the selected single tree. -/
theorem accepted_chain_scanner {O : Type} (D : LiteralByteProtocol.Decoder)
    (P : Prover) (K : Bytes → State) (lane : View Bytes State O)
    (kind : Nat) (opened : Finset Nat)
    (accepted : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true)
    (survives : VerifierQueryReadResidual
      (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).1 lane.1)
    (paths : ∀ q, queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P K)) = some q →
      ∀ pos : Fin 22, index q kind pos.val ∈ opened) :
    ∃ (x : AspisRR.Public) (a : Bytes) (ss bs : Fin 8 → State),
      AspisRR.Round84.Frame x .opening a ∧ AspisRR.Round116.CachedScanner.ChainReceipt a ss bs lane ∧
        RawScannerInside (AspisRR.Round70.pullback kind opened) bs := by
  obtain ⟨p, q, _, _, parsed, query, _, _⟩ :=
    AspisRR.RoundKS22.accepted_parts separatedNode D P K accepted
  obtain ⟨_, _, b, _, shape, _⟩ := AspisRR.Round327.parsed_prefix D (decision separatedNode) P K p parsed
  obtain ⟨x, a, frame, receipt, addresses⟩ := accepted_query_frame D P K accepted
  refine ⟨x, a, _, _, frame,
    receipt_of_query_reads _ lane a _ _ x frame receipt survives, ?_⟩
  apply raw_inside_of_one_tree _ q kind opened _ (paths q query)
  have scan := actual_scanner_output D P K q query (b 31) (shape 31 (by omega) (by omega))
  simpa only [addresses] using scan

#check @actual_scanner_output
#print axioms actual_scanner_output
#check @raw_inside_of_one_tree
#print axioms raw_inside_of_one_tree
#check @accepted_chain_scanner
#print axioms accepted_chain_scanner
end AspisRR.BlitzB2cW2
end
