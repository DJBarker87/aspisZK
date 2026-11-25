import AspisRRKS111Chain
import AspisRRKS112AdvanceLayout
import AspisRRKS112AbsorbLayout

/-! An ordinary frame links through the advance input to the next absorb. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS112
open FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem plain_chain {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (H : Bytes → State) (a : Bytes) (label : AspisV8R19.DuplexFrames.Byte)
    (data : Bytes) (h : data.length ≤ p.D) :
    let advance := (advanceA p (H a)).toBytes
    let next := (absorbA p (H advance) label data h).toBytes
    AspisRR.RoundKS111.targetChain H a [advance, next] := by
  dsimp only [AspisRR.RoundKS111.targetChain]
  exact ⟨⟨4, advance_target p (H a)⟩, ⟨⟨4, absorb_target p _ label data h⟩, trivial⟩⟩

#print axioms plain_chain
end AspisRR.RoundKS112
end
