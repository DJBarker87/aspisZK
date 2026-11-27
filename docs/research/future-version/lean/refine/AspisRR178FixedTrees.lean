import AspisRR178Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round178
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round102.install Round163Core.indexedValue Round163Core.indexedLog
  Round168.Fixed.campaign Round168.campaign Round168.Fixed.saltAt Round174.stagedTable
open Round176.HashTree

theorem staged_leaf_address (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (i : Fin Round168.Fixed.N) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let t := Round168.expand (Round168.decodeCoins coins)
    Round168.Fixed.indexedAddress t (Round156.base (i.val / Round168.Fixed.L)) K
      (i.val % Round168.Fixed.L) = Round168.leafAddress salt i := by
  intro K t
  have atSalt := (Round174.staged_values coins salt labels good H).1 i
  have ha : i.val / Round168.Fixed.L = 0 ∨ i.val / Round168.Fixed.L = 1 := by
    have := i.isLt
    dsimp [Round168.Fixed.L,Round168.Fixed.N] at *
    omega
  have hp : i.val % Round168.Fixed.L < Round168.Fixed.L := Nat.mod_lt _ (by decide)
  have hs : Round168.Fixed.saltAt t K (Round156.base (i.val / Round168.Fixed.L))
      (Round156.base (i.val / Round168.Fixed.L)) (i.val % Round168.Fixed.L) =
      K (Round168.address coins i) := by
    rcases ha with ha | ha
    · simpa only [ha,Round168.Fixed.saltAt,Round168.Fixed.historyFor,Round156.base,ite_true,
        Round168.Fixed.firstHistory,Round168.address,Round168.Fixed.address] using
        Round168.Fixed.sampled_salt t K 0 (i.val % Round168.Fixed.L) Round168.Fixed.initial hp
    · simpa only [ha,Round168.Fixed.saltAt,Round168.Fixed.historyFor,Round156.base,
        show (1:Nat) ≠ 0 from by omega,ite_false,Round168.Fixed.nextHistory,
        Round168.address,Round168.Fixed.address] using
        Round168.Fixed.sampled_salt t K 1 (i.val % Round168.Fixed.L)
          (Round168.Fixed.afterFirst t K) hp
  change [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes
    (Round168.Fixed.saltAt t K (Round156.base (i.val / Round168.Fixed.L))
      (Round156.base (i.val / Round168.Fixed.L)) (i.val % Round168.Fixed.L)) = _
  change K (Round168.address coins i) = salt i at atSalt
  rw [hs,atSalt]
  rfl

/-- Fixed after the salt stage; no remainder oracle chooses a tree address. -/
def leafCoord (call : Fin 2) (i : Nat) : Fin Round168.Fixed.N :=
  ⟨call.val * Round168.Fixed.L + i % Round168.Fixed.L,by
    have := call.isLt
    have := Nat.mod_lt i (show 0 < Round168.Fixed.L by decide)
    dsimp [Round168.Fixed.N,Round168.Fixed.L] at *
    omega⟩

def fixedLeaf (salt : Fin Round168.Fixed.N → State) (call : Fin 2) (i : Nat) : Bytes :=
  Round168.leafAddress salt (leafCoord call i)

theorem leafCoord_parts (call : Fin 2) (i : Nat) (bound : i < Round168.Fixed.L) :
    (leafCoord call i).val / Round168.Fixed.L = call.val ∧
      (leafCoord call i).val % Round168.Fixed.L = i := by
  have := call.isLt
  simp only [leafCoord,Nat.mod_eq_of_lt bound]
  dsimp [Round168.Fixed.L] at *
  omega

theorem staged_fixed_leaf (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (call : Fin 2)
    (i : Nat) (bound : i < Round168.Fixed.L) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    Round177.callLeafAddress tape K call i = fixedLeaf salt call i := by
  have law := staged_leaf_address coins salt labels good H (leafCoord call i)
  dsimp only at law
  rw [(leafCoord_parts call i bound).1,(leafCoord_parts call i bound).2] at law
  exact law

theorem program_congr_leaves (a b : Nat → Bytes) (tree : Round176.HashTree)
    (same : ∀ i ∈ tree.leaves, a i = b i) : program a tree = program b tree := by
  induction tree with
  | leaf i => rw [program,program,same i List.mem_cons_self]
  | node l r il ir =>
    simp only [program,il (fun i hi => same i (List.mem_append_left _ hi)),
      ir (fun i hi => same i (List.mem_append_right _ hi))]

theorem staged_fixed_program (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (call : Fin 2) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    program (Round177.callLeafAddress tape K call) (perfect 18 0) =
      program (fixedLeaf salt call) (perfect 18 0) := by
  intro K tape
  apply program_congr_leaves
  intro i mem
  apply staged_fixed_leaf coins salt labels good H call i
  have bound := (perfect_leaf_bounds 18 0 i mem).2
  simpa only [Nat.zero_add,Nat.one_mul,show (2:Nat)^18 = Round168.Fixed.L from rfl] using bound

/-- The original honest two-tree log is the evaluation of a single fixed
program after the salt stage. Eligible labels are still installed hits. -/
theorem staged_pair_eval (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    let p := bind (program (fixedLeaf salt 0) (perfect 18 0)) fun left =>
      bind (program (fixedLeaf salt 1) (perfect 18 0)) fun right => .done (left,right)
    (eval K p).1 = pairTreeLog tape K := by
  intro K tape p
  unfold p
  rw [← staged_fixed_program coins salt labels good H 0,
    ← staged_fixed_program coins salt labels good H 1]
  simp only [eval_bind,perfect_program,Round177.callLeafAddress,Round163Core.indexed_eval,
    eval,List.append_nil,pairTreeLog]
  rfl

/-- Partially pre-sampled two-tree product law at the fixed honest addresses.
The full-view score can contain a terminal continuation and the original
Collision indicator. This theorem does not factor that continuation. -/
theorem fixed_pair_product (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (score : View Bytes State (State × State) → ℚ) :
    let t := Round174.stagedTable coins salt labels
    let tree := perfect 18 0
    let p := bind (program (fixedLeaf salt 0) tree) fun left =>
      bind (program (fixedLeaf salt 1) tree) fun right => .done (left,right)
    lazyMean p t (fun r => if PartialFresh t t r.1 then score r else 0) =
      mean (fun s : PartialTree.Samples (fixedLeaf salt 0) t tree ×
          PartialTree.Samples (fixedLeaf salt 1) t tree =>
        let r := (PartialTree.log (fixedLeaf salt 0) t tree s.1 ++
          PartialTree.log (fixedLeaf salt 1) t tree s.2,
          (PartialTree.root (fixedLeaf salt 0) t tree s.1,PartialTree.root (fixedLeaf salt 1) t tree s.2))
        if PartialFresh t t r.1 then score r else 0) :=
  staged_pair_product coins salt labels _ _ score

#print axioms staged_leaf_address
#print axioms leafCoord_parts
#print axioms staged_fixed_leaf
#print axioms program_congr_leaves
#print axioms staged_fixed_program
#print axioms staged_pair_eval
#print axioms fixed_pair_product
end AspisRR.Round178
end
