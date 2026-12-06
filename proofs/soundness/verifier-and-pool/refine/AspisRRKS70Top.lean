import AspisRRKS69Prediction

/-! The top input of a nodeC authentication path. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS70
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path

 def top : {slots : List (Fin 2)} → Path slots → Bytes → (Bytes → State) → Bytes
  | _, .nil, child, _ => child
  | slot :: _, .cons s p, child, H =>
      top p (AspisRR.RoundKS23.node (fillChild slot s (H child))) H

theorem top_output {slots : List (Fin 2)} (path : Path slots)
    (child : Bytes) (H : Bytes → State) :
    H (top path child H) = AspisRR.RoundKS23.fold path (H child) H := by
  induction path generalizing child with
  | nil => rfl
  | @cons slot slots s p ih =>
    exact ih _

theorem top_mem {slots : List (Fin 2)} (path : Path slots)
    (child : Bytes) (H : Bytes → State) :
    top path child H ∈ child :: AspisRR.RoundKS23.trace path (H child) H := by
  induction path generalizing child with
  | nil => simp [top, AspisRR.RoundKS23.trace]
  | @cons slot slots s p ih =>
    simp only [top, AspisRR.RoundKS23.trace, List.mem_cons]
    exact Or.inr (List.mem_cons.mp (ih _))


#print axioms top_output
#print axioms top_mem
end AspisRR.RoundKS70
end
