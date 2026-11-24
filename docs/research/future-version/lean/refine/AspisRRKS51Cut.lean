import AspisRRKS40Terminal

/-! A nodeC comparison path built from a complete cut of child states. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS51
open FS FS2 AspisR1 AspisR1.BinMerkle32Path AspisRR.RoundKS23
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
attribute [local instance] Classical.propDecidable

def parentLayer (H : Bytes → State) (layer : Nat → State) (i : Nat) : State :=
  H (node (children (layer (2*i)) (layer (2*i+1))))

def cutRoot (H : Bytes → State) : Nat → (Nat → State) → Nat → State
  | 0, layer, i => layer i
  | n+1, layer, i => cutRoot H n (parentLayer H layer) (i/2)

def cutPath (H : Bytes → State) : (n : Nat) → (layer : Nat → State) → (i : Nat) →
    Path (BinMultiproof.slots n i)
  | 0, _, _ => .nil
  | n+1, layer, i => .cons (children (layer (2*(i/2))) (layer (2*(i/2)+1)))
      (cutPath H n (parentLayer H layer) (i/2))

theorem cutPath_root (H : Bytes → State) (n : Nat) (layer : Nat → State) (i : Nat) :
    fold (cutPath H n layer i) (layer i) H = cutRoot H n layer i := by
  induction n generalizing layer i with
  | zero => rfl
  | succ n ih =>
    simp only [cutPath, cutRoot, fold]
    have filled : fillChild (BinMultiproof.slot i)
        (children (layer (2*(i/2))) (layer (2*(i/2)+1))) (layer i) =
        children (layer (2*(i/2))) (layer (2*(i/2)+1)) := by
      have child : children (layer (2*(i/2))) (layer (2*(i/2)+1)) (BinMultiproof.slot i) = layer i := by
       by_cases h : i % 2 = 0
       · have bit : BinMultiproof.slot i = 0 := Fin.ext h
         have eq : 2 * (i / 2) = i := by omega
         simp [bit,children,eq]
       · have bit : BinMultiproof.slot i = 1 := Fin.ext (by dsimp [BinMultiproof.slot]; omega)
         have eq : 2 * (i / 2) + 1 = i := by omega
         simp [bit,children,eq]
      rw [← child]
      exact Function.update_eq_self _ _
    rw [filled]
    exact ih (parentLayer H layer) (i/2)

#print axioms cutPath_root
end AspisRR.RoundKS51
end
