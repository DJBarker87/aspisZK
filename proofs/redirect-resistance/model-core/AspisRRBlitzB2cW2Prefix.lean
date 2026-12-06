import AspisRRBlitzB2cCut
import AspisRRBlitzB2cModel

/-! Second wave: remove framing, chronology and size from the prefix residual.
Only equality with the prefix decoder remains; it is not silently assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW2
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.BlitzB2c AspisRR.RealCaseR AspisRR.Round116.CachedScanner
attribute [local instance] Classical.propDecidable

/-- The final opening absorb is cached at the earliest of ALL eight squeezes. -/
theorem canonical_absorb_cached {O : Type} (H : Bytes → State)
    (iv : State) (Q : Nat) (v : View Bytes State O) (w : RootData)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (receipt : ChainReceipt w.req.absorb w.states w.blocks v) :
    ∃ value, (w.req.absorb, value) ∈ v.1.take (canonicalCut v w).cut := by
  obtain ⟨av, atRead, i, same⟩ := firstWhere_hit (IsSqueeze w.states) v.1
    ⟨(Fixed.challengeInput (w.states 0), w.blocks 0), receipt.2.2 0, 0, rfl⟩
  have order := absorb_before_squeezes H iv Q v consistent budget clean
    w.req.absorb w.states w.blocks receipt i
  have atSqueeze : v.1[firstWhere (IsSqueeze w.states) v.1]? =
      some (Fixed.challengeInput (w.states i), av.2) := by
    simpa only [← same, Prod.mk.eta] using atRead
  have bound := Round95.firstIdx_le_at v.1 _ av.2 _ atSqueeze
  have lt : firstIdx w.req.absorb v.1 < (canonicalCut v w).cut :=
    lt_of_lt_of_le order.2 bound
  obtain ⟨value, atAbsorb⟩ := Round95.firstIdx_read v.1 w.req.absorb order.1
  refine ⟨value, List.mem_of_getElem? (i := firstIdx w.req.absorb v.1) ?_⟩
  rw [List.getElem?_take]
  simp only [lt, if_pos, atAbsorb]

/-- The ONLY remaining local selector claim, about one prefix decoder. -/
def PrefixDecodeResidual {O : Type}
    (raw : List (Bytes × State) → Bytes → Option Req)
    (v : View Bytes State O) (w : RootData) : Prop :=
  raw (v.1.take (canonicalCut v w).cut) (canonicalCut v w).read.1 = some w.req

/-- Once the frame, receipt and per-call cap are supplied, prefix validity is
proved. The decoder equality is kept separate from these facts. -/
theorem canonical_prefix_of_decode {O : Type}
    (raw : List (Bytes × State) → Bytes → Option Req)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (v : View Bytes State O) (w : RootData) (x : AspisRR.Public)
    (frame : AspisRR.Round84.Frame x .opening w.req.absorb)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (receipt : ChainReceipt w.req.absorb w.states w.blocks v)
    (cap : w.req.inv.card ≤ 264)
    (decode : PrefixDecodeResidual raw v w) :
    PrefixProposal raw v (canonicalCut v w) := by
  refine ⟨decode, ⟨x, .opening, frame, by intro h; cases h⟩, ?_, cap⟩
  exact canonical_absorb_cached H iv Q v w consistent budget clean receipt

/-- An arbitrary proposal function cannot satisfy the old prefix residual.
This counterexample is local, independent of the existence of a failing payment. -/
theorem empty_decoder_never_proposes {O : Type} (v : View Bytes State O) (w : RootData) :
    ¬ PrefixProposal (fun _ _ => none) v w := by
  intro h
  cases h.1

#check @canonical_absorb_cached
#print axioms canonical_absorb_cached
#check @canonical_prefix_of_decode
#print axioms canonical_prefix_of_decode
#check @empty_decoder_never_proposes
#print axioms empty_decoder_never_proposes
#print PrefixDecodeResidual
end AspisRR.BlitzB2cW2
end
