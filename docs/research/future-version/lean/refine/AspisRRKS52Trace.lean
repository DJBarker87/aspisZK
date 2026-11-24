import AspisRRKS51Cut

/-! Explicit node inputs of the nodeC path constructed from an indexed cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS52
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OracleDecisionMultiTree
open AspisRR.RoundKS51

def cutInputs (H : Bytes → State) : Nat → (Nat → State) → Nat → List Bytes
  | 0, _, _ => []
  | n+1, layer, i =>
    AspisRR.RoundKS23.node (children (layer (2 * (i / 2))) (layer (2 * (i / 2) + 1))) ::
      cutInputs H n (parentLayer H layer) (i / 2)

theorem cutPath_trace (H : Bytes → State) (n : Nat) (layer : Nat → State) (i : Nat) :
    AspisRR.RoundKS23.trace (cutPath H n layer i) (layer i) H = cutInputs H n layer i := by
  induction n generalizing layer i with
  | zero => rfl
  | succ n ih =>
    have child : children (layer (2 * (i / 2))) (layer (2 * (i / 2) + 1))
        (BinMultiproof.slot i) = layer i := by
      by_cases h : i % 2 = 0
      · have bit : BinMultiproof.slot i = 0 := Fin.ext h
        have eq : 2 * (i / 2) = i := by omega
        simp [bit, children, eq]
      · have bit : BinMultiproof.slot i = 1 := by apply Fin.ext; simp [BinMultiproof.slot]; omega
        have eq : 2 * (i / 2) + 1 = i := by omega
        simp [bit, children, eq]
    have filled : fillChild (BinMultiproof.slot i)
        (children (layer (2 * (i / 2))) (layer (2 * (i / 2) + 1))) (layer i) =
        children (layer (2 * (i / 2))) (layer (2 * (i / 2) + 1)) := by
      rw [← child]; exact Function.update_eq_self _ _
    simp only [cutPath, AspisRR.RoundKS23.trace, cutInputs, filled]
    congr 1
    simpa only [parentLayer] using ih (parentLayer H layer) (i / 2)

#print axioms cutPath_trace
end AspisRR.RoundKS52
end
