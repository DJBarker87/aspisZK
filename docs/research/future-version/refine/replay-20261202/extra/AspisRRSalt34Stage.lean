import AspisRRSalt34Tree
import AspisRRSalt28Run

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt34
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round163Core RoundSalt9 RoundSalt11

/-- An indexed traversal for any stage's actual leaf addresses. -/
def stageProgram (τ : Fin 256) (addr : Nat → Bytes) : Nat → Nat → Program Bytes State State
  | 0, i => .ask (addr i) fun v => .done v
  | n+1, i => bind (stageProgram τ addr n (2*i)) fun a =>
      bind (stageProgram τ addr n (2*i+1)) fun b => .ask (nodeAddrT τ a b) fun v => .done v

theorem stage_program (τ : Fin 256) (addr : Nat → Bytes) (n i : Nat) :
    stageProgram τ addr n i = programT τ addr (Round176.HashTree.perfect n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [stageProgram, programT, Round176.HashTree.perfect, ih]

theorem indexed_stage (τ : Fin 256) (σ : Leaf → Nat → State) (base : Leaf) (n i : Nat) :
    program τ σ base n i = stageProgram τ (indexedAddress σ base) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [program, stageProgram, ih]

/-- The original indexed leaf fixes payload and family tag; it does not express arbitrary stage leaves. -/
theorem indexed_leaf_shape (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) (label root : State) :
    (indexedLeaf σ base i label root).payload = List.replicate 480 0 ∧
    (indexedLeaf σ base i label root).tag = treeTag .C1 := ⟨rfl,rfl⟩

#print axioms stage_program
#print axioms indexed_stage
#print axioms indexed_leaf_shape
end AspisRR.RoundSalt34
end
