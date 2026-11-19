import AspisRR178Trees
import AspisRR177Campaign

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

/-- Distinct honest reads need only be fresh outside the installed table.
Installed labels retain their values throughout this chronological log. -/
theorem partial_fresh_of_nodup {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (installed current : Table I A) (tr : List (I × A))
    (extension : Extends installed current) (valid : Round172.ReadLog current tr)
    (distinct : (tr.map Prod.fst).Nodup)
    (missing : ∀ input ∈ tr.map Prod.fst, installed input = none → current input = none) :
    PartialFresh installed current tr := by
  induction tr generalizing current with
  | nil => trivial
  | cons entry rest ih =>
    rcases entry with ⟨input,answer⟩
    have distinctTail := List.nodup_cons.mp distinct
    have head : match installed input with
        | some value => answer = value
        | none => current input = none := by
      cases hit : installed input with
      | none => exact missing input List.mem_cons_self hit
      | some value =>
        have actual := extension input value hit
        rcases valid.1 with fresh | cached
        · rw [actual] at fresh; cases fresh
        · exact Option.some.inj (cached.symm.trans actual)
    refine ⟨head,ih (put current input answer) ?_ valid.2 distinctTail.2 ?_⟩
    · apply extends_put installed current extension input answer
      intro value hit
      simpa only [hit] using head
    · intro key mem absent
      have ne : key ≠ input := by
        intro eq; subst key; exact distinctTail.1 mem
      simpa only [put,if_neg ne] using missing key (List.mem_cons_of_mem _ mem) absent

namespace SeparateTrees
open Round176.HashTree

/-- Two expression trees with disjoint leaves cannot share a hash value
on a locally injective oracle. This is an honest-tree fact only. -/
theorem values_ne (a b : Nat → Bytes) (H : Bytes → State)
    (left right : Round176.HashTree)
    (wa : ∀ i, (a i).length = 514) (wb : ∀ i, (b i).length = 514)
    (leaves : ∀ i ∈ left.leaves, ∀ j ∈ right.leaves, a i ≠ b j)
    (clean : ∀ x ∈ left.inputs a H ++ right.inputs b H,
      ∀ y ∈ left.inputs a H ++ right.inputs b H, H x = H y → x = y) :
    left.value a H ≠ right.value b H := by
  induction left generalizing right with
  | leaf i =>
    intro same
    have eq := clean _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,self_node _,rfl⟩))
      _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,self_node _,rfl⟩))
      (by simpa only [value_address] using same)
    cases right with
    | leaf j => exact leaves i List.mem_cons_self j List.mem_cons_self eq
    | node l r =>
      have width := congrArg List.length eq
      simp only [address,wa,Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length] at width
      omega
  | node l r il _ =>
    intro same
    have eq := clean _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,self_node _,rfl⟩))
      _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,self_node _,rfl⟩))
      (by simpa only [value_address] using same)
    cases right with
    | leaf j =>
      have width := congrArg List.length eq
      simp only [address,wb,Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length] at width
      omega
    | node u v =>
      have child := (parent_values_injective _ _ _ _ eq).1
      apply il u (fun i hi j hj => leaves i (List.mem_append_left _ hi) j (List.mem_append_left _ hj))
        (fun x hx y hy same => clean x ?_ y ?_ same) child
      all_goals
        simp only [inputs,nodes,List.map_append,List.mem_append] at *
        tauto

theorem inputs_disjoint (a b : Nat → Bytes) (H : Bytes → State)
    (left right : Round176.HashTree)
    (wa : ∀ i, (a i).length = 514) (wb : ∀ i, (b i).length = 514)
    (leaves : ∀ i ∈ left.leaves, ∀ j ∈ right.leaves, a i ≠ b j)
    (clean : ∀ x ∈ left.inputs a H ++ right.inputs b H,
      ∀ y ∈ left.inputs a H ++ right.inputs b H, H x = H y → x = y) :
    ∀ x ∈ left.inputs a H, ∀ y ∈ right.inputs b H, x ≠ y := by
  intro x hx y hy same
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
  apply values_ne a b H l r wa wb
    (fun i hi j hj => leaves i (subtree_leaves_subset left l hl i hi)
      j (subtree_leaves_subset right r hr j hj))
    (fun x hx y hy eq => clean x ?_ y ?_ eq)
    (by simpa only [value_address,same])
  all_goals
    first
    | exact (List.mem_append.mp hx).elim
        (fun h => List.mem_append_left _ (subtree_inputs_subset a H left l hl _ h))
        (fun h => List.mem_append_right _ (subtree_inputs_subset b H right r hr _ h))
    | exact (List.mem_append.mp hy).elim
        (fun h => List.mem_append_left _ (subtree_inputs_subset a H left l hl _ h))
        (fun h => List.mem_append_right _ (subtree_inputs_subset b H right r hr _ h))
end SeparateTrees

/-- Derivation and eligible-leaf installs contain no internal-node address. -/
theorem staged_no_parents (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State) (l r : State) :
    Round174.stagedTable coins salt labels (Fixed.nodeAddress l r) = none := by
  cases hit : Round174.stagedTable coins salt labels (Fixed.nodeAddress l r) with
  | none => rfl
  | some value =>
    rcases Round177.install_source (Round174.hiddenAddress salt) labels
      (Round102.install (Round168.address coins) salt emptyTable) _ value hit with old | ⟨j,eq,_⟩
    · rcases Round177.install_source (Round168.address coins) salt emptyTable _ value old with
        absent | ⟨j,eq,_⟩
      · cases absent
      · have width := congrArg List.length eq
        have derivation := Round168.derivation_length coins j
        simp only [Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length] at width
        change (Round168.address coins j).length = 138 at derivation
        omega
    · have width := congrArg List.length eq
      have leafWidth : (Round174.hiddenAddress salt j).length = 514 := by
        simp only [Round174.hiddenAddress,Round168.leafAddress,Round166.leafAddress,
          List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]
      simp only [Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length] at width
      omega

#print axioms partial_fresh_of_nodup
#print axioms SeparateTrees.values_ne
#print axioms SeparateTrees.inputs_disjoint
#print axioms staged_no_parents
end AspisRR.Round178
end
