import AspisHonestChosenValues
import AspisHonestSemanticReader
import AspisR33Protocol

/-! A constructor-valid forty-row message schedule. Row 33 remains the actual
prefix-derived R33 message, including its failure branch. All values are
obtained from the same total oracle; stored parsing is a separate obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCausalSchedule
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 FS2.Duplex AspisR1
open HonestOracle HonestOracleRows HonestOracleSchedule HonestChosenValues
attribute [local instance] Classical.propDecidable

abbrev H : Bytes → State := oracle HonestQueryWords.block

def proof (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message) :
    LiteralByteProtocol.Proof := fun i =>
  if h : i < 25 then HonestSemanticReader.rowMessage p root c1 c2 ⟨i,h⟩
  else if i = 30 then .second (tail i) v else .payload (tail i)

theorem proof_zero (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message) :
    proof p root c1 c2 v tail 0 = .initial root c1 := by
  simp only [proof, dite_eq_left (by omega : 0 < 25), HonestSemanticReader.rowMessage,
    HonestSemanticReader.message, ite_true]

theorem proof_payload (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message)
    (i : Nat) (hi : i ≠ 0) :
    ∃ m, LiteralTranscript.erase (proof p root c1 c2 v tail i) = .payload m := by
  unfold proof
  split
  · simp only [HonestSemanticReader.rowMessage, HonestSemanticReader.message,
      show ¬ i = 0 from hi, ite_false]
    split <;> exact ⟨_,rfl⟩
  · split <;> exact ⟨_,rfl⟩

theorem derived_payload (stored : Bytes) (P : LiteralTranscript.Prefix) :
    ∃ m, AspisR33.derived33 stored P = .payload m := by
  unfold AspisR33.derived33
  split <;> exact ⟨_,rfl⟩

/-- The explicit query continuation is retained, rather than being replaced
with an invented zero state. The scan is not evaluated here. -/
def queryChallenge : LiteralTranscript.Challenge :=
  UnifiedSampler.liftQuery (QueryFirstRead.result SelectedTranscriptParams.params
    (bounded HonestQueryWords.block)
    (QuerySampler.state SelectedTranscriptParams.params (bounded HonestQueryWords.block) (code 240)))

theorem query_literal (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval H (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2 = queryChallenge := by
  rw [sampler_value]
  change (eval (bounded HonestQueryWords.block) (UnifiedSampler.samp SelectedTranscriptParams.params
    (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D]) 31
    (LiteralTranscript.erasePrefix P) (.payload m)).toProgram).2 = queryChallenge
  rw [UnifiedSampler.row_query, QuerySamplerBridge.output]
  have ha : bounded HonestQueryWords.block (UnifiedSampler.absorb SelectedTranscriptParams.params
      31 (LiteralTranscript.erasePrefix P) m) = code 240 := by
    simp only [bounded, UnifiedSampler.absorb, absorbA, Addr.toBytes_ofBytes]
    rw [absorb_answer _ _ _ _ (by decide)]
    rfl
  rw [ha]
  rfl

theorem query_value (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    queryChallenge.1 = .queries (.ok (HonestQueryScan.queryPrefix 22)) := by
  rw [← query_literal P m]
  exact HonestAuthenticationJoin.byte_query_result P m

/-- All continuation states and values, including the actual nonzero gamma
mapper, the extra reseed query and the query scanner's continuation. -/
def challenge (pub : LiteralTranscript.Public) (i : Nat) : LiteralTranscript.Challenge :=
  if i = 26 then (.ordinary 0,H (OpeningReseedFrame.frame pub.tag 0))
  else if i = 31 then queryChallenge
  else if i = 27 then (.ordinary (R0C.ModuloField.gamma 0),0)
  else (.ordinary 0,0)

theorem payload_challenge (pub : LiteralTranscript.Public) (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (P : LiteralTranscript.Prefix) (hs : P.statement = pub)
    (m : LiteralTranscript.Message) (payload : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload payload) :
    (eval H (LiteralByteSampler.samp i P m).toProgram).2 = challenge pub i := by
  by_cases h26 : i = 26
  · subst i
    rw [sampler_value, hm]
    have h := reseed_bounded HonestQueryWords.block (LiteralTranscript.erasePrefix P) payload
    rw [sigma_zero 26 (by omega)] at h
    simpa only [challenge, ite_true, LiteralTranscript.erasePrefix, hs] using h
  · by_cases h31 : i = 31
    · subst i
      rw [sampler_value, hm]
      have h := query_literal P payload
      rw [sampler_value] at h
      simpa only [challenge, ite_eq_right (by omega : (31:Nat) ≠ 26), ite_true, LiteralTranscript.erase] using h
    · rw [ordinary_literal _ i hi h0 h26 h31 P m payload hm]
      by_cases h27 : i = 27
      · subst i
        rw [gamma_read.1]
        rfl
      · rw [sigma_zero i h27]
        simp only [challenge, ite_eq_right h26, ite_eq_right h31, ite_eq_right h27]

#print axioms proof_zero
#print axioms proof_payload
#print axioms derived_payload
#print axioms query_literal
#print axioms query_value
#print axioms payload_challenge
end AspisRefine.HonestCausalSchedule
