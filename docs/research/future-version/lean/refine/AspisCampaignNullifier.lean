import AspisCampaignRound7Bound
import RawRecordedPublicSpendExtractorPublicEqualityBin

/-! Model-only note reuse, on the same shared oracle and private extractor coins.
The unestimated term is explicit: collisions of the concrete Poseidon note
commitment inputs or owner-key inputs. No collision-resistance premise is added. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Nullifier
open FS FS2 AspisR1 AspisR1.SpendRelation AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable

abbrev Public := R0P.Public M31Exact

def note (p : Public) (w : Wspend) : R0P.Digest M31Exact :=
  R0P.noteCommitment (R0P.ownerKey w.sk) (w.inputValue.val : M31Exact) p.assetId w.salt

/-- Collision in the exact committed tuple, not in an invented secret-key commitment. -/
def NoteCommitmentCollision (p q : Public) (w z : Wspend) : Prop :=
  note p w = note q z ∧ ¬(R0P.ownerKey w.sk = R0P.ownerKey z.sk ∧
    (w.inputValue.val : M31Exact) = (z.inputValue.val : M31Exact) ∧
    p.assetId = q.assetId ∧ w.salt = z.salt)

def OwnerKeyCollision (w z : Wspend) : Prop :=
  w.sk ≠ z.sk ∧ R0P.ownerKey w.sk = R0P.ownerKey z.sk

/-- The spend relation fixes the nullifier once secret and salt are fixed. -/
theorem same_secret_salt (p q : Public) (w z : Wspend)
    (hp : Rspend p w) (hq : Rspend q z) (sk : w.sk = z.sk) (salt : w.salt = z.salt) :
    p.nullifier = q.nullifier := by
  rw [hp.2.1.nullifier, hq.2.1.nullifier, sk, salt]

/-- No injectivity claim is made about either concrete hash. -/
theorem reuse_collision (p q : Public) (w z : Wspend)
    (hp : Rspend p w) (hq : Rspend q z) (same : note p w = note q z)
    (different : p.nullifier ≠ q.nullifier) :
    NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z := by
  by_cases tuple : R0P.ownerKey w.sk = R0P.ownerKey z.sk ∧
      (w.inputValue.val : M31Exact) = (z.inputValue.val : M31Exact) ∧
      p.assetId = q.assetId ∧ w.salt = z.salt
  · right
    exact ⟨fun sk => different (same_secret_salt p q w z hp hq sk tuple.2.2.2), tuple.1⟩
  · exact Or.inl ⟨same, tuple⟩

/-- Successful extraction and the public parsed from that very extraction view. -/
def Extracted (D : LiteralByteProtocol.Decoder) (item : Submission)
    (coin : GSConcreteByteDecoderBank.RawCoins) (p : Public) (w : Wspend) : Prop :=
  RawCutWordsFromRunPublicValidBin.runDecodedPublic (extractionView D item) = some p ∧
    RawRecordedPublicSpendExtractorBin.extract (extractionView D item) coin = some w

theorem extracted_relation (D : LiteralByteProtocol.Decoder) (item : Submission)
    (coin : GSConcreteByteDecoderBank.RawCoins) (p : Public) (w : Wspend)
    (h : Extracted D item coin p w) : Rspend p w := by
  have he := h.2
  rw [RawRecordedPublicSpendExtractorBin.extract_eq_of_public_parse _ p coin h.1] at he
  exact (RawCutWordsFromRunPublicValidBin.extractFromRun_returned_valid _ p coin w h.1 he).2

/-- i and j are distinct submission positions; both actual verdicts accept.
Both witnesses are actual successful outputs, never freely chosen witnesses. -/
def PairEvent (D : LiteralByteProtocol.Decoder) {k : Nat} (items : List Submission)
    (coins : PrivateCoins k) (event : Public → Public → Wspend → Wspend → Prop) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧ ∃ a b p q w z,
    items[i.val]? = some a ∧ items[j.val]? = some b ∧
    a.verdict = true ∧ b.verdict = true ∧
    Extracted D a (coins i) p w ∧ Extracted D b (coins j) q z ∧ event p q w z

def NoteReuse (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) : Prop :=
  PairEvent D items coins (fun p q w z => note p w = note q z ∧ p.nullifier ≠ q.nullifier)

/-- Named OPEN binding row: a collision of note tuples or of secret owner keys
among accepted, successfully extracted submissions. Estimating its mass for
these concrete hash definitions remains open; it is not the ROM kappa term. -/
def CommitmentBindingFailure (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) : Prop :=
  PairEvent D items coins (fun p q w z =>
    NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z)

def eventProbability (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat)
    (event : List Submission → PrivateCoins k → Prop) : ℚ :=
  lazyMean (run D s []) emptyTable (fun v => mean (fun coins => indicator (event v.2.2 coins)))

def noteReuseProbability (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) : ℚ :=
  eventProbability D s k (NoteReuse D)

def commitmentBindingFailureProbability (D : LiteralByteProtocol.Decoder)
    (s : Strategy) (k : Nat) : ℚ :=
  eventProbability D s k (CommitmentBindingFailure D)

theorem noteReuse_containment (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) :
    NoteReuse D items coins → CommitmentBindingFailure D items coins := by
  rintro ⟨i,j,ne,a,b,p,q,w,z,ha,hb,aa,ab,ea,eb,same,different⟩
  exact ⟨i,j,ne,a,b,p,q,w,z,ha,hb,aa,ab,ea,eb,
    reuse_collision p q w z (extracted_relation D a (coins i) p w ea)
      (extracted_relation D b (coins j) q z eb) same different⟩

/-- Stronger than the requested sum because NoteReuse requires successful extraction. -/
theorem noteReuse_le_binding (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) :
    noteReuseProbability D s k ≤ commitmentBindingFailureProbability D s k := by
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  apply mean_mono
  intro coins
  exact indicator_mono (noteReuse_containment D _ coins)

theorem noteReuse_le_failure_add_binding (D : LiteralByteProtocol.Decoder)
    (s : Strategy) (k : Nat) :
    noteReuseProbability D s k ≤ failureProbability D s k +
      commitmentBindingFailureProbability D s k := by
  have hn : 0 ≤ failureProbability D s k := by
    calc
      0 = lazyMean (run D s []) emptyTable (fun _ => (0 : ℚ)) := (lazyMean_const _ _ _).symm
      _ ≤ failureProbability D s k := AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
        (fun _ => campaignFailureMass_nonneg D k _)
  exact (noteReuse_le_binding D s k).trans (le_add_of_nonneg_left hn)

-- Keep probability observables opaque during the order-theoretic composition.
attribute [local irreducible] failureProbability noteReuseProbability
  commitmentBindingFailureProbability Terminal.candidateRhs

/-- Round-7 model campaign extraction bound plus the exact named open binding row. -/
theorem noteReuse_campaign_bound (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    noteReuseProbability D s k ≤ Terminal.candidateRhs Q k +
      commitmentBindingFailureProbability D s k := by
  have bound : failureProbability D s k ≤ Terminal.candidateRhs Q k :=
    Round7.failureProbability_bound D s Q k budget
  exact (noteReuse_le_failure_add_binding D s k).trans (add_le_add bound (le_refl (commitmentBindingFailureProbability D s k)))

set_option pp.fullNames true
set_option pp.universes true
#check @same_secret_salt
#check @reuse_collision
#check @extracted_relation
#check @noteReuse_containment
#check @noteReuse_le_binding
#check @noteReuse_le_failure_add_binding
#check @noteReuse_campaign_bound
#print axioms same_secret_salt
#print axioms reuse_collision
#print axioms extracted_relation
#print axioms noteReuse_containment
#print axioms noteReuse_le_binding
#print axioms noteReuse_le_failure_add_binding
#print axioms noteReuse_campaign_bound
end AspisCampaign.Nullifier
end
