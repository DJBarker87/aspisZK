import RplPremB2aProvider
import RplPremB2aSourceCodec

/-! Literal declaration-text copies from archive aspis/blitz-b2a-20261202
at 3bdaeda7104. Unlike the first alpha-renamed port, this module retains
RPL/RP variable spelling as well as every predicate declaration byte.
Surrounding binders use the native publication, as authorized by route (b).
The tiny bridges below identify the two local predicate namespaces. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.B2a.Exact
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisR1
open ManySpend.RplPrem.Alignment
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

variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request ManySpend2.AspisPublication.Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed) (ctx : Ctx)
variable (law : Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request ManySpend2.AspisPublication.Publication Bytes State Ctx)
variable (RP : ProgProvider Secrets Pub Witness Request ManySpend2.AspisPublication.Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (cls : Classification Bytes)
def FixedShownTargetCover (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
    ParsedTargetCover (fun q => ∃ k, ShownBy RPL (simJournal RPL E ctx C {d with oracle := H}) k q ∧
      cls .transcript q) (tgt d)

def FixedShownAddressInventory (inventory : Draw Secrets Bytes State Seed → List Bytes) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, ∀ k q,
    ShownBy RPL (simJournal RPL E ctx C {d with oracle := H}) k q →
      cls .transcript q → q ∈ inventory d

def ExposedFrames40 : Prop :=
  ∀ pub q, q ∈ RP.exposed pub → cls .transcript q → TranscriptFrame40 pub.statement q

theorem cover_bridge (tgt : Draw Secrets Bytes State Seed → List State) :
    FixedShownTargetCover RPL E ctx law C cls tgt ↔
      B2a.FixedShownTargetCover RPL E ctx law C cls tgt := Iff.rfl

theorem inventory_bridge (inventory : Draw Secrets Bytes State Seed → List Bytes) :
    FixedShownAddressInventory RPL E ctx law C cls inventory ↔
      B2a.FixedShownAddressInventory RPL E ctx law C cls inventory := Iff.rfl

theorem frames_bridge : ExposedFrames40 RP cls ↔ B2a.ExposedFrames40 RP cls := Iff.rfl

theorem codec_bridge (V : PublicParser Pub Statement Nullifier) :
    ParserByBytes V ↔ B2a.ParserByBytes V := Iff.rfl

theorem source_codec {Nullifier : Type} (nulls : ParsedPublic → List Nullifier) :
    ParserByBytes (sourceParser nulls) := B2a.source_codec nulls
end ManySpend.RplPrem.B2a.Exact
end
#print axioms ManySpend.RplPrem.B2a.Exact.cover_bridge
#print axioms ManySpend.RplPrem.B2a.Exact.inventory_bridge
#print axioms ManySpend.RplPrem.B2a.Exact.frames_bridge
#print axioms ManySpend.RplPrem.B2a.Exact.codec_bridge
#print axioms ManySpend.RplPrem.B2a.Exact.source_codec
