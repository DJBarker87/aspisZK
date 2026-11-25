import CausalTree
import CausalPrelude

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
open PVSim.Prelude PVSim.PreludeJoin

/-- Keep height symbolic while transporting the bounded salt interface. -/
theorem tree_finite_general (x : Public) (a : Nat) (r : Ready) (height n : Nat)
    (hh : PModel.width height 0 ≤ n) :
    treeCode x (input a (finiteReady r n)) height = treeCode x (input a r) height := by
  refine treeCode_congr x (input a (finiteReady r n)) (input a r) height rfl ?_ ?_
  · intro i hi; rfl
  · intro i hi
    exact finiteSalts_lookup r.c1Salt _ i (Nat.lt_of_lt_of_le hi hh)

theorem tree_finite (x : Public) (a : Nat) (r : Ready) :
    treeCode x (input a (finiteReady r)) 18 = treeCode x (input a r) 18 :=
  tree_finite_general x a r 18 (2^18) (Nat.le_refl _)

#print axioms tree_finite_general
#print axioms tree_finite
end PVSim.Causal
end
