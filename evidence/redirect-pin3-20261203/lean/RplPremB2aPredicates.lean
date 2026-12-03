import RplPremClassified
import RplPremAligned
import AspisRRKS60Codec

/-! Exact predicate bodies from archive aspis/blitz-b2a-20261202 at
3bdaeda7104. Sources: AspisRRBlitzB2aModel (ParsedTargetCover),
AspisRRBlitzB2aBridge (FixedShownTargetCover), AspisRRBlitzB2aW2Frontier
(FixedShownAddressInventory), AspisRRBlitzB2aW2Initial (ParserByBytes),
AspisRRBlitzB2aW3Frames (TranscriptFrame40), AspisRRBlitzB2aW3Final
(ExposedFrames40), AspisRRRealSimSplit (ShownBy).
Only namespace and surrounding carrier binders change: native Publication is
retained, as required by the confirmed publication-boundary ruling. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.B2a
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 ManySpend.RplPrem.Alignment
abbrev Pub := AspisRR.Public
variable {Secrets Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
def ParsedTargetCover (points : Bytes → Prop) (T : List State) : Prop :=
  ∀ q, points q → ∀ (j : Fin 5) s,
    AspisRR.RoundKS60.nodeCTarget j q = some s → s ∈ T

def TranscriptFrame40 (x : AspisRR.Public) (q : Bytes) : Prop :=
  (∃ root, q = AspisRR.Fixed.semanticStartAddress x root) ∨
  (∃ s row payload, row < 40 ∧ q = RawTranscriptFrameBytes.absorb s row payload) ∨
  (∃ s, q = AspisRR.Fixed.challengeInput s) ∨
  (∃ s, q = AspisRR.Fixed.advanceInput s) ∨
  (∃ s, q = RawTranscriptFrameBytes.reseed x.tag s)

variable {Statement Nullifier : Type}
def ParserByBytes (V : PublicParser Pub Statement Nullifier) : Prop :=
  ∀ x y : Pub, x.pubBytes = y.pubBytes → V.parse x = V.parse y

section Journal
variable (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
variable (law : Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx) (cls : Classification Bytes)
def simJournal (d : Draw Secrets Bytes State Seed) := (pexecution RP E .simulated ctx C d).journal

def ShownBy (J : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State)) (k : Nat) (q : Bytes) : Prop :=
  ∃ pub, Entry.event (.replyReturned k (some pub) true) ∈ entries J ∧ q ∈ RP.exposed pub

def FixedShownTargetCover (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
    ParsedTargetCover (fun q => ∃ k, ShownBy RP (simJournal RP E ctx C {d with oracle := H}) k q ∧
      cls .transcript q) (tgt d)

def FixedShownAddressInventory (inventory : Draw Secrets Bytes State Seed → List Bytes) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, ∀ k q,
    ShownBy RP (simJournal RP E ctx C {d with oracle := H}) k q →
      cls .transcript q → q ∈ inventory d
end Journal

section Wire
variable (RP : ProgProvider Secrets Pub Witness Request ManySpend2.AspisPublication.Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample) (cls : Classification Bytes)
def ExposedFrames40 : Prop :=
  ∀ pub q, q ∈ RP.exposed pub → cls .transcript q → TranscriptFrame40 pub.statement q
end Wire
end ManySpend.RplPrem.B2a
end
