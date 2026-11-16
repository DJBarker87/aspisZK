import AspisR33Effective
import AspisRec40Decision

/-! Pointwise OLD/NEW acceptance correspondence. Mathematical effective proofs
may depend on H; they are never oracle Programs or adversaries. Model only. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.Correspondence
open FS FS2 AspisR33 AspisR1 AspisOneTx
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisAcceptance (EW KQ Rounds)
open RecordedBinaryExperimentBin (SourceInputs)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] transcriptR33

/-- The honest-shape equation identifies the effective proof pointwise. -/
theorem effectiveProof_eq (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (h : pf 33 = derived33 stored (transcriptR33 (pr D) stored H pub pf 33)) :
    effectiveProof D stored H pub pf = pf := by
  funext i
  by_cases hi : i = 33
  · subst i; exact h.symm
  · exact effectiveProof_off33 D stored H pub pf i hi

/-- All prefixes and all row traces agree with the OLD 40-row protocol. -/
theorem execution_agreement (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (h : pf 33 = derived33 stored (transcriptR33 (pr D) stored H pub pf 33)) :
    (∀ n, transcriptR33 (pr D) stored H pub pf n =
      (AspisRows40.Protocol.protocol D).transcript H pub pf n) ∧
    (∀ i, chainR33 (pr D) stored H pub pf i =
      (AspisRows40.Protocol.protocol D).chain H pub pf i) := by
  constructor
  · intro n; rw [transcript_effective, effectiveProof_eq D stored H pub pf h]
  · intro i; rw [chain_effective, effectiveProof_eq D stored H pub pf h]

/-- Includes the terminal oracle decision, using the SAME decision on each side. -/
theorem verifier_effective (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (d : OracleDecisionFeasibilityCore.Decision) :
    eval H (Decision.verifier D stored d pub pf) =
      eval H (AspisRec40.Decision.verifier D d pub (effectiveProof D stored H pub pf)) := by
  rw [Decision.verifier_eval, AspisRec40.Decision.verifier_eval]
  simp only [chain_effective, transcript_effective]
  rfl

/-- Canonical derived literals: decoding determines the pair and therefore the
whole message. No assumption on other literal constructors is smuggled in. -/
theorem claims_canonical (a b x y : EW)
    (h : decodePairS (claimsMessage a b) = some (x, y)) :
    claimsMessage a b = claimsMessage x y := by
  rw [decodePairS_claimsMessage] at h
  have hp := Option.some.inj h
  cases hp
  rfl

theorem derived_canonical (stored : Bytes) (P : LiteralTranscript.Prefix) (x y : EW)
    (h : decodePairS (derived33 stored P) = some (x, y)) :
    derived33 stored P = claimsMessage x y := by
  unfold derived33 at h ⊢
  cases hr : read33 stored P with
  | none =>
    simp only [hr] at h ⊢
    exact claims_canonical _ _ x y h
  | some ab =>
    rcases ab with ⟨a, b⟩
    simp only [hr] at h ⊢
    exact claims_canonical a b x y h

/-- The OLD final check becomes the NEW check when its row-33 literal is
known to be in the canonical derived-message family. -/
theorem finalPart_iff (rs : Rounds) (data : MatchingSupport.Data EW)
    (q : Fin 22 → Fin 262144) (rho : KQ)
    (shape : ∀ m c, rs[33]? = some (m, c) → ∃ a b, m = claimsMessage a b) :
    FinalPartR33 rs data q rho ↔ FinalPart rs data q rho := by
  constructor
  · exact FinalPartR33.toOld
  · rintro ⟨m, v, st, x, y, rounds, hl, he, hd, hx, hy, hr, hf⟩
    obtain ⟨a, b, hm⟩ := shape m _ he
    have canonical : m = claimsMessage x y := by
      rw [hm] at hd ⊢
      exact claims_canonical a b x y hd
    exact ⟨m, v, st, x, y, rounds, hl, he, canonical, hd, hx, hy, hr, hf⟩

theorem verify_iff (rs : Rounds) (i : SourceInputs)
    (shape : ∀ m c, rs[33]? = some (m, c) → ∃ a b, m = claimsMessage a b) :
    verifySR33 rs i = verifyS rs i := by
  unfold verifySR33 verifyS
  cases LiteralMatchingData.read (rs.take 33) <;>
    simp only [finalPart_iff rs _ _ _ shape]

/-- No accepted-run premise is needed: restoration preserves the canonical
internally generated row-33 payload, including the failure fallback. -/
theorem typed_row33 (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (p : Parsed) (q : Fin 22 → Fin 262144) :
    ∀ m c, (typedRows p q (LiteralTranscript.erasePrefix
      (transcriptR33 (pr D) stored H pub pf 40)))[33]? = some (m, c) →
      ∃ a b, m = claimsMessage a b := by
  intro m c he
  have e := transcript_index D stored H pub pf 40 33 (by decide)
  simp only [typedRows, LiteralTranscript.erasePrefix, List.getElem?_mapIdx,
    List.getElem?_map, e, Option.map_some] at he
  rw [message_33] at he
  unfold derived33 at he
  split at he
  · cases Option.some.inj he
    exact ⟨_, _, rfl⟩
  · cases Option.some.inj he
    exact ⟨0, 0, rfl⟩

/-- The terminal decisions agree on every causal transcript, even on rejection.
The Merkle programs are unchanged, so the full terminal traces agree too. -/
theorem decision_eq (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (m : RawCutTranscriptRun.ErasedMessage) :
    dV_aspisR33 stored (LiteralTranscript.erasePrefix
      (transcriptR33 (pr D) stored H pub pf 40)) m =
    dV_aspis stored (LiteralTranscript.erasePrefix
      (transcriptR33 (pr D) stored H pub pf 40)) m := by
  have ar : ∀ p q, arithmeticSR33 p q (LiteralTranscript.erasePrefix
      (transcriptR33 (pr D) stored H pub pf 40)) =
      arithmeticS p q (LiteralTranscript.erasePrefix
        (transcriptR33 (pr D) stored H pub pf 40)) := by
    intro p q
    unfold arithmeticSR33 arithmeticS
    cases input p q (take33 (LiteralTranscript.erasePrefix
        (transcriptR33 (pr D) stored H pub pf 40))) with
    | none => rfl
    | some i =>
      exact verify_iff _ i (typed_row33 D stored H pub pf p q)
  simp only [dV_aspisR33, dV_aspis, ar]
  rfl

/-- Full run correspondence on the effective proof: equal traces AND decisions.
No honest-shape or acceptance hypothesis is required here. -/
theorem run_effective (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    eval H (Decision.verifier D stored (dV_aspisR33 stored) pub pf) =
      eval H (AspisRec40.Decision.verifier D (dV_aspis stored) pub
        (effectiveProof D stored H pub pf)) := by
  rw [Decision.verifier_eval, AspisRec40.Decision.verifier_eval]
  simp only [← chain_effective, ← transcript_effective]
  rw [decision_eq]
  rfl

/-- On the honest-shape proof the entire verifier runs agree, including all
row and terminal traces. The final transcripts agree by execution_agreement. -/
theorem run_agreement (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (shape : pf 33 = derived33 stored (transcriptR33 (pr D) stored H pub pf 33)) :
    eval H (Decision.verifier D stored (dV_aspisR33 stored) pub pf) =
      eval H (AspisRec40.Decision.verifier D (dV_aspis stored) pub pf) := by
  rw [run_effective, effectiveProof_eq D stored H pub pf shape]

/-- OLD acceptance transports on exactly the submitted honest-shape proof. -/
theorem old_accepts_new (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (shape : pf 33 = derived33 stored (transcriptR33 (pr D) stored H pub pf 33))
    (accepted : (eval H (AspisRec40.Decision.verifier D (dV_aspis stored) pub pf)).2 = true) :
    (eval H (Decision.verifier D stored (dV_aspisR33 stored) pub pf)).2 = true := by
  rw [run_effective, effectiveProof_eq D stored H pub pf shape]
  exact accepted

/-- NEW acceptance implies OLD acceptance on the effective proof. -/
theorem new_accepts_old (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (accepted : (eval H (Decision.verifier D stored (dV_aspisR33 stored) pub pf)).2 = true) :
    (eval H (AspisRec40.Decision.verifier D (dV_aspis stored) pub
      (effectiveProof D stored H pub pf))).2 = true := by
  rw [← run_effective]
  exact accepted

/-- Pointwise postprocessing of any stored-input prover's output. This does NOT
construct a Program P33: effectiveProof uses H through its transcript. Thus this
is an equality of accepted sets of oracles, not an oracle-query reduction. -/
theorem prover_accepted_iff (D : LiteralByteProtocol.Decoder)
    (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) :
    let i := (eval H P).2
    (eval H (Decision.verifier D i.stored (dV_aspisR33 i.stored) i.statement i.proof)).2 = true ↔
    (eval H (AspisRec40.Decision.verifier D (dV_aspis i.stored) i.statement
      (effectiveProof D i.stored H i.statement i.proof))).2 = true := by
  dsimp only
  rw [run_effective]

#print axioms effectiveProof_eq
#print axioms claims_canonical
#print axioms run_agreement
#print axioms execution_agreement
#print axioms verifier_effective
#print axioms derived_canonical
#print axioms finalPart_iff
#print axioms verify_iff
#print axioms typed_row33
#print axioms decision_eq
#print axioms run_effective
#print axioms old_accepts_new
#print axioms new_accepts_old
#print axioms prover_accepted_iff
end AspisR33.Correspondence
end
