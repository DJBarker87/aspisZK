-- Port of theft Core at 294d7972c0c2072b83fce662ae73c8dbb4b7e8db; own module/namespace, x22 replay.
import AspisRRKSC5Final

/-! Public-data-only theft games. The current spend relation has ONE input.
The pair leaf has two commitment slots, not two public nullifiers. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzEvent.Theft
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14 AspisRR.RoundKSC2
open AspisV8R15.ExactTowerBase
attribute [local instance] Classical.propDecidable

abbrev Digest := R0P.Digest M31Exact
abbrev KeySalt := Digest × Digest
abbrev Coins := GSConcreteByteDecoderBank.RawCoins

def derived (p : KeySalt) : Digest := R0P.nullifierHash p.1 p.2

structure HonestNote where
  sk : Digest
  salt : Digest
  value : Fin (2^30)
  assetId : M31Exact
  spent : Bool

def HonestNote.commitment (n : HonestNote) : Digest :=
  R0P.noteCommitment (R0P.ownerKey n.sk) (n.value.val : M31Exact) n.assetId n.salt

def HonestNote.nullifier (n : HonestNote) : Digest := derived (n.sk, n.salt)

def targets (notes : List HonestNote) : List Digest := notes.map HonestNote.nullifier

/-- Canonical public-only disclosure: all note commitments and precisely those
nullifiers whose notes have `spent = true`. No honest proof is an input. -/
def chainPublicOf (notes : List HonestNote) : List Digest × List Digest :=
  (notes.map HonestNote.commitment,
    (notes.filter fun n => n.spent).map HonestNote.nullifier)

/-- Parameterized disclosure in the games below may expose a different subset;
its exact definition, and the distribution of notes, are part of the game. -/
def runExtract (D : LiteralByteProtocol.Decoder) (r : RunView) (coins : Coins) :
    Option SpendRelation.Wspend :=
  AspisRR.RoundKS83.extractWords (view r).2.1.1
    (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view r)) coins

def parsed (r : RunView) : Option (R0P.Public M31Exact) :=
  SemanticPublicWire.parsePublic (view r).2.1.1.pubBytes

/-- Return validity is instantiated at the exact parsed statement used by the
campaign extractor, not at an unrelated public input. -/
theorem extracted_nullifier (D : LiteralByteProtocol.Decoder) (r : RunView)
    (coins : Coins) (pub : R0P.Public M31Exact) (w : SpendRelation.Wspend)
    (hp : parsed r = some pub) (hw : runExtract D r coins = some w) :
    pub.nullifier = derived (w.sk, w.salt) := by
  have he : GSByteJointSpendExtractor.extract pub
      (LiteralTypedWords.word ExactBaseProjection.embed
        (algebraMap QM31Exact AspisWideTower.WideExact)
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view r)).c1
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view r)).c2)
      (fun _ => (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view r)).final)
      coins = some w := by
    unfold parsed at hp
    unfold runExtract AspisRR.RoundKS83.extractWords at hw
    rw [hp, Option.bind_some] at hw
    exact hw
  exact (GSByteJointSpendExtractor.returned_valid _ _ _ _ _ he).2.1.nullifier

/-- Winning is judged using secrets by the experiment, never by the reduction. -/
def Theft (ts : List Digest) (runs : List RunView) : Prop :=
  ∃ r ∈ runs, (view r).2.2 = true ∧
    ∃ pub, parsed r = some pub ∧ pub.nullifier ∈ ts

/-- The explicit reduction's candidate from one accepted transcript. -/
def candidate (D : LiteralByteProtocol.Decoder) (coins : Coins) (r : RunView) :
    Option KeySalt :=
  if (view r).2.2 = true then (runExtract D r coins).map (fun w => (w.sk, w.salt))
  else none

/-- This algorithm has no honest-secret argument and makes no target test. -/
def candidates (D : LiteralByteProtocol.Decoder) (runs : List RunView) (coins : Coins) :
    List KeySalt := runs.filterMap (candidate D coins)

def ListOW (ts : List Digest) (ps : List KeySalt) : Prop :=
  ∃ p ∈ ps, derived p ∈ ts

/-- Every theft is either an existing campaign extraction failure or a
nullifier preimage in the reduction's explicit output list. -/
theorem theft_or_listOW (D : LiteralByteProtocol.Decoder) (ts : List Digest)
    (runs : List RunView) (coins : Coins) (ht : Theft ts runs) :
    (∃ r ∈ runs, nodeFails D r coins) ∨ ListOW ts (candidates D runs coins) := by
  by_cases hf : ∃ r ∈ runs, nodeFails D r coins
  · exact Or.inl hf
  right
  obtain ⟨r, hr, ha, pub, hp, hn⟩ := ht
  cases hw : runExtract D r coins with
  | none => exact (hf ⟨r, hr, ha, hw⟩).elim
  | some w =>
      refine ⟨(w.sk, w.salt), ?_, ?_⟩
      · apply List.mem_filterMap.mpr
        exact ⟨r, hr, by simp only [candidate, ha, if_pos, hw, Option.map_some]⟩
      · rw [← extracted_nullifier D r coins pub w hp hw]
        exact hn

#check extracted_nullifier
#check theft_or_listOW
#print axioms extracted_nullifier
#print axioms theft_or_listOW
end AspisRR.BlitzEvent.Theft
end
