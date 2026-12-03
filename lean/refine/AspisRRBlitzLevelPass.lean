import AspisRRBlitzLevelWeight

/-! Structural partial-pass bound for the model verifier, with supplied reads
omitted from the decoder table. Every input and every patched oracle is allowed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevel
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.TranscriptView DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisR1.OracleDecisionMultiTree AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisOneTx AspisRR.RoundKS14 AspisRR.RoundKS9 AspisRR.RoundKS5 AspisRR.RoundKS15
open AspisPerStep.WeightedFirstRead AspisCharge40 AspisRowStarts40 AspisR33
attribute [local instance] Classical.propDecidable

theorem masked_row (keep : Bytes → Bool) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (n : Nat) (hn : n < 40) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toProgram).1 ≤ rowCharge40 n := by
  change maskedWeight AspisRows40.FinalStarts.decFinal keep T
    (eval H (LiteralByteSampler.samp n _ (pf n)).toProgram).1 ≤ _
  rw [LiteralByteSampler.eval_eq]
  exact masked_sampler keep (fun a => H a.toBytes) n hn _ _ T

theorem masked_rows (keep : Bytes → Bool) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (ns : List Nat) (hns : ∀ n ∈ ns, n < 40) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (ns.map (fun n =>
        (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toProgram).1)).flatten ≤
        (ns.map rowCharge40).sum := by
  induction ns generalizing T with
  | nil => simp [maskedWeight, decoderFirstWeight]
  | cons n ns ih =>
    rw [List.map_cons, List.flatten_cons, masked_append, List.map_cons, List.sum_cons]
    have hb := masked_row keep D H pub pf n (hns n (List.mem_cons_self ..)) T
    have ht := ih (fun k hk => hns k (List.mem_cons_of_mem n hk))
      (applyTrace T ((eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toProgram).1.filter (fun x => keep x.1)))
    linarith


/-- Piece (c), verifier part, 40 rows. -/
theorem masked_verifier_rows (keep : Bytes → Bool) (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : RawCutProverCompiler.Proof) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (AspisRows40.Starts.verifier D d pub pf)).1 ≤ verifierCharge40 := by
  unfold AspisRows40.Starts.verifier
  rw [FS2.verifier_eval]
  exact masked_rows keep D H pub pf (List.range 40) (fun n hn => List.mem_range.mp hn) T


theorem masked_r33_rows (keep : Bytes → Bool) (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : RawCutProverCompiler.Proof) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (AspisR33.Starts.verifier D s d pub pf)).1 ≤ verifierCharge40 := by
  rw [AspisR33.starts_effective]
  exact masked_verifier_rows keep D d H pub _ T

theorem masked_levels_weight_zero (keep : Bytes → Bool) (node : Node) (hsep : Separated node) (H : Bytes → State)
    (height : Nat) (live : Live) (nodes : Bytes) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (levels node height live nodes)).1 = 0 := by
  apply masked_zero_of_none keep _ _ T
  intro x hx T'
  obtain ⟨l,r,he⟩ := levels_addr node H height live nodes x hx
  rw [he]
  exact hsep l r T'

theorem masked_inPlace_weight_zero (keep : Bytes → Bool) (node : Node) (hsep : Separated node) (H : Bytes → State)
    (n : Nat) (root : State) (live : Live) (nodes : Bytes) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (inPlace node n root live nodes)).1 = 0 := by
  unfold inPlace
  split
  · simp only [eval_bind, eval, List.append_nil]
    exact masked_levels_weight_zero keep node hsep H 18 live nodes T
  · simp [eval, maskedWeight, decoderFirstWeight]

theorem masked_tail_weight_zero (keep : Bytes → Bool) (node : Node) (hsep : Separated node) (H : Bytes → State)
    (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (tail node n cap start p kind live)).1 = 0 := by
  unfold tail
  dsimp only
  split
  · split
    · exact masked_inPlace_weight_zero keep node hsep H _ _ _ _ T
    · simp [eval, maskedWeight, decoderFirstWeight]
  · simp [eval, maskedWeight, decoderFirstWeight]

theorem masked_leaves_weight_zero (keep : Bytes → Bool) (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind : Nat) (hlen : p.wire.length = 55815) (hscan : scan p.wire) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (hashLeaves p q kind (sortedAll q kind) [])).1 = 0 := by
  apply masked_zero_of_none keep _ _ T
  intro x hx T'
  obtain ⟨pos, hpos, he⟩ := hashLeaves_addr H p q kind _ [] x hx
  rw [he]
  exact decFinal_leaf p hlen hscan kind pos (by
    have := sortedAll_mem q kind pos
    by_contra hge
    have hmem : pos ∈ sortedAll q kind := hpos
    simp only [sortedAll, List.mem_mergeSort, List.mem_range] at hmem
    omega) T'

theorem masked_short_cons (keep : Bytes → Bool) (H : Bytes → State) (x : Program Bytes State Bool)
    (xs : List (Program Bytes State Bool)) (w W : ℚ) (hW : 0 ≤ W)
    (hx : ∀ T : Table Bytes State,
      maskedWeight AspisRows40.FinalStarts.decFinal keep T
        (eval H x).1 ≤ w)
    (hxs : ∀ T : Table Bytes State,
      maskedWeight AspisRows40.FinalStarts.decFinal keep T
        (eval H (OraclePortShortCircuit.short xs)).1 ≤ W) :
    ∀ T : Table Bytes State,
      maskedWeight AspisRows40.FinalStarts.decFinal keep T
        (eval H (OraclePortShortCircuit.short (x :: xs))).1 ≤ w + W := by
  intro T
  simp only [OraclePortShortCircuit.short, eval_bind]
  rw [masked_append]
  have h1 := hx T
  cases hb : (eval H x).2
  · simp only [Bool.false_eq_true, if_false, eval, masked_nil]
    linarith
  · simp only [if_true]
    have h2 := hxs (applyTrace T ((eval H x).1.filter (fun x => keep x.1)))
    linarith

theorem masked_merged_weight_zero (keep : Bytes → Bool) (node : Node) (hsep : Separated node) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat)
    (hlen : p.wire.length = 55815) (hscan : scan p.wire) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (merged node p q kind)).1 = 0 := by
  unfold merged
  rw [eval_bind, masked_append, masked_leaves_weight_zero keep H p q kind hlen hscan T]
  simp only [zero_add]
  cases h : (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 with
  | none => simp [h, eval, maskedWeight, decoderFirstWeight]
  | some live =>
    simpa only [h] using (masked_tail_weight_zero keep node hsep H 22 (mergedCapacity kind)
      (mergedStart kind) p kind live (applyTrace T ((eval H (hashLeaves p q kind (sortedAll q kind) [])).1.filter (fun x => keep x.1))))

theorem masked_mergedAll_weight_zero (keep : Bytes → Bool) (node : Node) (hsep : Separated node) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144) (hlen : p.wire.length = 55815)
    (hscan : scan p.wire) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (mergedAll node p q)).1 ≤ 0 := by
  have w0 := fun T => le_of_eq (masked_merged_weight_zero keep node hsep H p q 0 hlen hscan T)
  have w1 := fun T => le_of_eq (masked_merged_weight_zero keep node hsep H p q 1 hlen hscan T)
  have w2 := fun T => le_of_eq (masked_merged_weight_zero keep node hsep H p q 2 hlen hscan T)
  have e : ∀ T : Table Bytes State,
      maskedWeight AspisRows40.FinalStarts.decFinal keep T
        (eval H (OraclePortShortCircuit.short ([] : List (Program Bytes State Bool)))).1 ≤ 0 := by
    intro T; simp [OraclePortShortCircuit.short, eval, maskedWeight, decoderFirstWeight]
  have s2 := masked_short_cons keep H (merged node p q 2) [] 0 0 le_rfl w2 e
  have s1 := masked_short_cons keep H (merged node p q 1) _ 0 (0 + 0) (by norm_num) w1 s2
  have s0 := masked_short_cons keep H (merged node p q 0) _ 0 (0 + (0 + 0)) (by norm_num) w0 s1
  have hs := s0 T
  simp only [mergedAll, List.map_cons, List.map_nil]
  linarith

theorem masked_decision_weight_zero (keep : Bytes → Bool) (node : Node) (hsep : Separated node) (stored : Bytes)
    (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage)
    (H : Bytes → State) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (AspisRR.RoundKS14.decision node stored tr m)).1 ≤ 0 := by
  unfold AspisRR.RoundKS14.decision
  split
  · split
    · rename_i p q hp hq
      obtain ⟨hps, hpw, _⟩ := parsedS stored tr p hp
      have hlen := parsedSummed_length stored p hps
      have hscan := parseSummed_scan stored p hps
      simp only [eval_bind, eval, List.append_nil]
      exact masked_mergedAll_weight_zero keep node hsep H p q hlen hscan T
    · simp [eval, maskedWeight, decoderFirstWeight]
  · simp [eval, maskedWeight, decoderFirstWeight]

theorem masked_pass (keep : Bytes → Bool) (node : Node) (hsep : Separated node) (D : LiteralByteProtocol.Decoder)
    (input : Input) (H : Bytes → State) (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (eval H (AspisR33.HitMass.verifier D (AspisRR.RoundKS14.decision node) input)).1 ≤
      AspisRowStarts40.verifierCharge40 := by
  let row := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
    ⟨input.statement,[]⟩)
  let tail := (eval H (AspisRR.RoundKS14.decision node input.stored
    (LiteralTranscript.erasePrefix row.2) (LiteralTranscript.erase (input.proof 40)))).1
  have rows : maskedWeight AspisRows40.FinalStarts.decFinal keep T
      row.1 ≤ AspisRowStarts40.verifierCharge40 := by
    simpa only [AspisR33.Starts.verifier, eval_bind, eval, List.append_nil] using
      masked_r33_rows keep D input.stored (fun _ _ => true) H
        input.statement input.proof T
  have tailW := masked_decision_weight_zero keep node hsep input.stored (LiteralTranscript.erasePrefix row.2)
    (LiteralTranscript.erase (input.proof 40)) H (applyTrace T (row.1.filter (fun x => keep x.1)))
  rw [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  change maskedWeight _ keep T (row.1 ++ tail) ≤ _
  rw [masked_append]
  linarith


/-- The partial verifier pass, on any effective oracle, costs one pass.
The subset of supplied addresses is arbitrary and need not be decoder-dead. -/
theorem partial_pass_route (keep : Bytes → Bool) (D : LiteralByteProtocol.Decoder)
    (input : Input) (H : Bytes → State) (T : Table Bytes State) :
    AspisRR.RoundKSC3.routeWeightDec AspisRR.RoundKSW4.NodeDec T
      (((eval H (HitMass.verifier D (decision separatedNode) input)).1.filter
        (fun x => keep x.1)).map (fun x => (false,x))) ≤ verifierCharge40 := by
  rw [honest_route_eq]
  change decoderFirstWeight
    (AspisRR.RoundKSC3.decoderOf (AspisRR.RoundKS95.choose AspisRR.RoundKS23.node)) charge40 T _ ≤ _
  rw [AspisRR.RoundKSC3.weight_domain _
    (AspisRR.RoundKSC3.decoder_domain (AspisRR.RoundKS95.choose AspisRR.RoundKS23.node))]
  exact masked_pass keep separatedNode AspisRR.RoundKS15.separated_nodeC D input H T

end AspisRR.BlitzLevel
#check @AspisRR.BlitzLevel.masked_pass
#print axioms AspisRR.BlitzLevel.masked_pass
#check @AspisRR.BlitzLevel.partial_pass_route
#print axioms AspisRR.BlitzLevel.partial_pass_route
end
