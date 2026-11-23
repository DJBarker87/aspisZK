import AspisRR199Collide

/-! Round 201, item 3: the in-tree alias branch of `PartialFresh` lies inside round 170's
`Collision`, for every honest call of `genN`.

`PartialFresh` fails on a renewed (non-installed) entry whose address is already in the
cache; `AspisRR201NodeHit.not_fresh_cases` separates the cache of earlier views from the
addresses of the tree's own log. For the tree's own log, this module shows by event inclusion:
if the input list of call block `S ++ CL` of the run of `genN` (the tree log
`indexedLog sigma b K 18 0`, `sigma` the salts of the call) has a repeated address, then either
two leaf positions of the tree carry equal salts, or two distinct read inputs have equal
answers, and the second is `Round170.HashedInputCollision`, hence `Round56.Collision`
(`hashed_input_collision_included`, which needs the consumer's first-read budget premise).
The first alternative is the salt coincidence of round 199 (`salt_noninj_collision`), already in
`Collision`. No new term is added to the charging table by the alias branch.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round201
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196 AspisRR.Round198
attribute [local instance] Classical.propDecidable

/-- Every call block of a good block list carries the joint log of its call, from the history
at the call. -/
theorem good_call_block (tape : Nat → State) (K : Bytes → State) :
    ∀ (bs : List Blk) (k : Nat), Good tape K bs k → ∀ S CL v, Blk.call S CL v ∈ bs →
      ∃ k', v.history.replies.length = k' ∧
        CL = Round163Core.jointLog (saltsN tape v.history) (baseN k') 18 K Round155.fixedPublic
  | [], _, _, _, _, _, mem => absurd mem (List.not_mem_nil)
  | .adv _ :: bs, k, g, S, CL, v, mem => by
      rcases List.mem_cons.mp mem with e | mem
      · exact Blk.noConfusion e
      · exact good_call_block tape K bs k g S CL v mem
  | .call S' CL' v' :: bs, k, g, S, CL, v, mem => by
      rcases List.mem_cons.mp mem with e | mem
      · injection e with e1 e2 e3
        subst e1; subst e2; subst e3
        exact ⟨k, g.2.2.1, g.2.2.2.2.1⟩
      · exact good_call_block tape K bs (k+1) g.2.2.2.2.2.2 S CL v mem

theorem alias_in_collision {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval K (erase (genN tape C D))).1 ≤ Q)
    (S CL : List (Bytes × State)) (v : Invocation SRun)
    (mem : Blk.call S CL v ∈ cb tape K C)
    (salts : ∀ j ∈ (Round176.HashTree.perfect 18 0).leaves,
      ∀ k ∈ (Round176.HashTree.perfect 18 0).leaves,
      saltsN tape v.history (baseN v.history.replies.length) j =
        saltsN tape v.history (baseN v.history.replies.length) k → j = k)
    (dup : ¬ ((Round163Core.indexedLog (saltsN tape v.history) (baseN v.history.replies.length)
      K 18 0).map Prod.fst).Nodup) :
    Round56.Collision iv Q (run K (genN tape C D)) := by
  obtain ⟨V, lg, _, _, _, g⟩ := genN_canon tape C D K
  obtain ⟨k', hk', hCL⟩ := good_call_block tape K (cb tape K C) 0 g S CL v mem
  rw [hk'] at salts dup
  by_contra hc
  apply dup
  apply Round176.HashTree.indexed_inputs_nodup _ _ K 18 0 salts
  intro x hx y hy eq
  by_contra ne
  apply hc
  have sub : ∀ z ∈ (Round163Core.indexedLog (saltsN tape v.history) (baseN k') K 18 0).map Prod.fst,
      z ∈ (run K (genN tape C D)).1.map Prod.fst := by
    intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hz
    refine List.mem_map.mpr ⟨(a, b), ?_, rfl⟩
    rw [lg]
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨Blk.call S CL v, mem, ?_⟩
    simp only [Blk.log]
    apply List.mem_append_right
    rw [hCL]
    unfold Round163Core.jointLog
    simp only [List.mem_append]
    exact Or.inl (Or.inl hab)
  exact Round170.hashed_input_collision_included (genN tape C D) iv Q K budget
    ⟨x, y, sub x hx, sub y hy, ne, eq⟩

#print axioms good_call_block
#print axioms alias_in_collision
end AspisRR.Round201
end
