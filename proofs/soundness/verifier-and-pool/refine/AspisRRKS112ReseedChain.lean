import AspisRRKS111Chain
import AspisRRKS112AdvanceLayout
import AspisRRKS112ReseedLayout
import AspisRRKS112AbsorbLayout

/-! The row-26 frame, advance, reseed, and next absorb form targeted links. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS112
open FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem reseed_chain {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (H : Bytes → State) (a : Bytes) (tag : AspisV8R19.DuplexFrames.Byte)
    (hL : 62 ≤ L) (label : AspisV8R19.DuplexFrames.Byte) (data : Bytes)
    (h : data.length ≤ p.D) :
    let advance := (advanceA p (H a)).toBytes
    let reseed := (OpeningReseedFrame.addr tag hL (H advance)).toBytes
    let next := (absorbA p (H reseed) label data h).toBytes
    AspisRR.RoundKS111.targetChain H a [advance, reseed, next] := by
  dsimp only [AspisRR.RoundKS111.targetChain]
  exact ⟨⟨4, advance_target p (H a)⟩,
    ⟨⟨2, reseed_target tag _ hL⟩, ⟨⟨4, absorb_target p _ label data h⟩, trivial⟩⟩⟩

#print axioms reseed_chain
end AspisRR.RoundKS112
end
