import AspisHonestNonVacuousW5

/-! W7, part 3 (1 December 2026): the wallet-honest relation with the u64 pair index.

Landing lead's decision on finding F-W5b-1 (RECORD-W5B), under the owner's ruling that
completeness models the wallet: the wallet-honest relation gets `nextPairIndex < 2^64`, the Rust
type of the field (`next_pair_index: u64`). It is a new definition; `HonestWallet.WalletHonest`
is not edited. `honestW5_wallet64` is W5b's `honestW5_wallet` with the index bound taken from the
relation instead of a separate premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Wallet64W7
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open MixedLeafEncoding FoldedLeafCodec
open AspisAcceptance (EW)
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFieldsW5 AspisRefine.HonestFinalRowsW5
open AspisRefine.HonestRunW5 AspisRefine.HonestFrontW5

/-- Wallet-honest, with the public pair index a u64. -/
def WalletHonest64 (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) : Prop :=
  HonestWallet.WalletHonest x w ∧ x.nextPairIndex < 2 ^ 64

theorem walletHonest (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (h : WalletHonest64 x w) : HonestWallet.WalletHonest x w := h.1

theorem index_lt (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (h : WalletHonest64 x w) : x.nextPairIndex < 2 ^ 64 := h.2

/-- W5b's non-vacuity at `WalletHonest64`: off the counted row-31 event of the run, at every
oracle, the honest front is in `HonestW5`. -/
theorem honestW5_wallet64 (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletHonest64 x w)
    (H : Bytes → State) (q0 : Fin 1024 → EW)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (c1v : Nat → C1) (c2v : Nat → C2) (v : Nat → Folded) (sl : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :
    ∃ pub : LiteralTranscript.Public,
      pub.tag = 2 ∧ SemanticPublicWire.parsePublic pub.pubBytes = some x ∧
      (¬ CompleteV2Row8.Row31Refused
          (chalAt [] H pub (baseRule semRule root c1 c2 openRule vRule) 31).1 →
        ∃ p q tr data, HonestW5 x w H p q tr data q0) :=
  HonestNonVacuousW5.honestW5_wallet x w hw.1 hw.2 H q0 D E semRule root c1 c2 openRule vRule
    c1v c2v v sl n0 n1 n2

#print axioms walletHonest
#print axioms honestW5_wallet64
end AspisRefine.Wallet64W7
