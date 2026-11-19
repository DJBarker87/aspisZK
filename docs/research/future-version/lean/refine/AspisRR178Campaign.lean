import AspisRR178Clean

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
  Round168.Fixed.campaign Round168.campaign Round168.Fixed.saltAt
  Round177.callLeafAddress Round176.HashTree.program Round176.HashTree.perfect Round174.stagedTable
open Round176.HashTree

def pairTreeLog (tape : Nat → State) (H : Bytes → State) : List (Bytes × State) :=
  Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 0)) (Round156.base 0) H 18 0 ++
  Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 1)) (Round156.base 1) H 18 0

/-- Both actual trees have distinct write addresses, including across calls,
on the original END Collision exclusion. Replays are outside this list. -/
theorem campaign_pair_nodup (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q (run H (Round168.Fixed.campaign tape f D))) :
    ((pairTreeLog tape H).map Prod.fst).Nodup := by
  have width (a : Fin 2) (i : Nat) : (Round177.callLeafAddress tape H a i).length = 514 := by
    rw [Round177.callLeafAddress,Round176.indexed_address_frame]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]
  have included (a : Fin 2) (input : Bytes)
      (mem : input ∈ (perfect 18 0).inputs (Round177.callLeafAddress tape H a) H) :
      input ∈ (run H (Round168.Fixed.campaign tape f D)).1.map Prod.fst := by
    have members : input ∈ (Round163Core.indexedLog
        (Round168.Fixed.saltAt tape H (Round156.base a.val)) (Round156.base a.val) H 18 0).map Prod.fst := by
      simpa only [Round177.callLeafAddress,perfect_inputs] using mem
    obtain ⟨entry,member,eq⟩ := (List.mem_map.mp members : ∃ entry : Bytes × State,
      entry ∈ Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base a.val))
        (Round156.base a.val) H 18 0 ∧ entry.1 = input)
    exact List.mem_map.mpr ⟨entry,Round176.campaign_tree_included tape f D H a entry member,eq⟩
  have separate := SeparateTrees.inputs_disjoint (Round177.callLeafAddress tape H 0)
    (Round177.callLeafAddress tape H 1) H (perfect 18 0) (perfect 18 0) (width 0) (width 1)
    (by
      intro i hi j hj same
      have ib := (perfect_leaf_bounds 18 0 i hi).2
      have jb := (perfect_leaf_bounds 18 0 j hj).2
      have il : i < Round168.Fixed.L := by simpa only [Nat.zero_add,Nat.one_mul,show (2:Nat)^18 = Round168.Fixed.L from rfl] using ib
      have jl : j < Round168.Fixed.L := by simpa only [Nat.zero_add,Nat.one_mul,show (2:Nat)^18 = Round168.Fixed.L from rfl] using jb
      have eq : (Round173.leafAt tape H 0 ⟨i,il⟩).label =
          (Round173.leafAt tape H 1 ⟨j,jl⟩).label := by
        simpa only [Round173.leafAt,Round173.callLeaf,Round163Core.indexedLeaf,Round89.uniformLeaf,Round177.callLeafAddress,Round168.Fixed.saltAt,Round156.base] using congrArg H same
      have inject := Round173.campaign_labels_injective tape f D iv H (by
        simpa only [Round173.queryCap_eq] using clean)
      have pair := inject (a₁ := (0,⟨i,il⟩)) (a₂ := (1,⟨j,jl⟩)) eq
      have impossible := congrArg (fun ap : Fin 2 × Fin Round168.Fixed.L => ap.1.val) pair
      exact (by decide : (0:Nat) ≠ 1) impossible)
    (by
      intro x hx y hy same
      apply Round176.campaign_hash_injective tape f D iv H clean x ?_ y ?_ same
      · exact (List.mem_append.mp hx).elim (included 0 x) (included 1 x)
      · exact (List.mem_append.mp hy).elim (included 0 y) (included 1 y))
  unfold pairTreeLog
  rw [List.map_append]
  apply List.nodup_append.mpr
  refine ⟨Round176.campaign_tree_inputs_nodup tape f D iv H clean 0,
    Round176.campaign_tree_inputs_nodup tape f D iv H clean 1,?_⟩
  intro x hx y hy same
  exact separate x (by simpa only [Round177.callLeafAddress,perfect_inputs,Fin.val_zero,Fin.val_one] using hx)
    y (by simpa only [Round177.callLeafAddress,perfect_inputs,Fin.val_zero,Fin.val_one] using hy) same

/-- Round177's all-fresh mismatch is repaired at the actual staged cache:
installed leaf hits are allowed; every other cell is a logical first write. -/
theorem staged_pair_partial_fresh (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : let K := complete (Round174.stagedTable coins salt labels) H
      ¬ Round56.Collision iv Round168.Fixed.Q (run K (Round168.campaign coins f D))) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let tape := Round168.expand (Round168.decodeCoins coins)
    PartialFresh t t (pairTreeLog tape K) := by
  intro t K tape
  let p := bind (program (Round177.callLeafAddress tape K 0) (perfect 18 0)) fun left =>
    bind (program (Round177.callLeafAddress tape K 1) (perfect 18 0)) fun right => .done (left,right)
  have exactLog : (eval K p).1 = pairTreeLog tape K := by
    simp only [p,eval_bind,perfect_program,Round163Core.indexed_eval,eval,List.append_nil,pairTreeLog,
      Round177.callLeafAddress,Fin.val_zero,Fin.val_one]
  have valid := Round172.eval_read_log p t H
  change Round172.ReadLog t (eval K p).1 at valid
  rw [exactLog] at valid
  apply partial_fresh_of_nodup t t _ (fun _ _ hit => hit) valid
    (campaign_pair_nodup tape f D iv K ?_) (fun _ _ absent => absent)
  simpa only [Round168.campaign_eq] using clean

/-- The staged two-tree product law retains the terminal event as an
arbitrary score. It includes no all-reads-fresh premise. Its remaining
PartialFresh indicator is proved on the actual END clean branch above. -/
theorem staged_pair_product (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (a b : Nat → Bytes) (score : View Bytes State (State × State) → ℚ) :
    let t := Round174.stagedTable coins salt labels
    let tree := perfect 18 0
    let p := bind (program a tree) fun left => bind (program b tree) fun right => .done (left,right)
    lazyMean p t (fun r => if PartialFresh t t r.1 then score r else 0) =
      mean (fun s : PartialTree.Samples a t tree × PartialTree.Samples b t tree =>
        let r := (PartialTree.log a t tree s.1 ++ PartialTree.log b t tree s.2,
          (PartialTree.root a t tree s.1,PartialTree.root b t tree s.2))
        if PartialFresh t t r.1 then score r else 0) := by
  exact PartialTree.two_tree_law a b _ _ _ _ (fun _ _ hit => hit) (staged_no_parents coins salt labels) score

#print axioms campaign_pair_nodup
#print axioms staged_pair_partial_fresh
#print axioms staged_pair_product
end AspisRR.Round178
end
