import AspisRR170Frontier
import AspisRR170CampaignCollision

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round170
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round168.Fixed.indexedValue
  Round168.Fixed.indexedAddress Round168.Fixed.saltAt

/-- Honest tree grammar, before oracle evaluation. No adversary occurs. -/
def HonestTreeGrammar (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat)
    (p : Program Bytes State State) : Prop :=
  p = Round163Core.indexedProgram σ b n i

/-- Values whose literal windows guard the tree cache. Salt answers and
internal child answers are retained explicitly; these are not identified
with the consumer's eligible hidden leaf-label inventory. -/
def treeGuards (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) :
    Nat → Nat → List State
  | 0, i => [σ b i]
  | n+1, i => treeGuards σ b H n (2*i) ++ treeGuards σ b H n (2*i+1) ++
      [Round163Core.indexedValue σ b H n (2*i)]

/-- Every private tree write is guarded by a literal salt or child window. -/
theorem tree_write_shape (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) (entry : Bytes × State)
    (mem : entry ∈ Round163Core.indexedLog σ b H n i) :
    ∃ label ∈ treeGuards σ b H n i, Round56.SuppliedLabel entry.1 label := by
  induction n generalizing i with
  | zero =>
    have eq := List.mem_singleton.mp mem
    subst entry
    refine ⟨σ b i,List.mem_cons_self,482,?_,?_⟩
    · change 482+32 ≤ ([16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (σ b i)).length
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]
    · change (([16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (σ b i)).drop 482).take 32 = _
      have prelen : ([16,Round84.treeTag .C1] ++ List.replicate 480 0 : Bytes).length = 482 := by simp
      rw [List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),
        List.nil_append,show 482-482=0 from rfl,List.drop_zero,
        ← bytes_length (σ b i),List.take_length]
  | succ n ih =>
    rcases List.mem_append.mp mem with children | parent
    · rcases List.mem_append.mp children with left | right
      · obtain ⟨label,owned,window⟩ := ih (2*i) left
        exact ⟨label,List.mem_append_left _ (List.mem_append_left _ owned),window⟩
      · obtain ⟨label,owned,window⟩ := ih (2*i+1) right
        exact ⟨label,List.mem_append_left _ (List.mem_append_right _ owned),window⟩
    · have eq := List.mem_singleton.mp parent
      subst entry
      exact ⟨_,List.mem_append_right _ List.mem_cons_self,parent_left_window _ _⟩

/-- Symbolic guard census, without reducing a concrete tree. -/
theorem tree_guards_length (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) : (treeGuards σ b H n i).length = Round89.cellCount n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [treeGuards,List.length_append,List.length_singleton,ih,Round89.cellCount]

/-- The terminal continuation is entirely arbitrary. This derives safe-cache
factorization from the tree grammar, rather than taking blindness as a field. -/
theorem tree_terminal_cache {O : Type} (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n i : Nat) (base : Table Bytes State)
    (p : Program Bytes State O) (score : View Bytes State (Option O) → ℚ) :
    let danger := fun input => ∃ label ∈ treeGuards σ b H n i,
      Round56.SuppliedLabel input label
    lazyMean (Round167.stopBefore danger p)
      (Round167.cacheWrites (Round163Core.indexedLog σ b H n i) base) score =
    lazyMean (Round167.stopBefore danger p) base score := by
  intro danger
  exact Round167.boundary_observation_blindness danger _ base
    (tree_write_shape σ b H n i) p score

/-- Every actual round168 tree-building component is in the honest grammar,
for each private tape, history, subtree and height. -/
theorem round168_tree_grammar (t : Nat → State) (h : History) (b : Leaf) (n i : Nat) :
    HonestTreeGrammar (Round168.Fixed.salts t h) b n i
      (Round163Core.indexedProgram (Round168.Fixed.salts t h) b n i) := rfl

/-- The two actual campaign replies factor through their roots and public
input. No private label or private cache is added to the public observation. -/
theorem round168_reply_factorization (t : Nat → State) (H : Bytes → State) :
    (Round168.Fixed.firstTrack t H).2.1.reply =
      some (Round155.proofInput Round155.fixedPublic
        (Round168.Fixed.indexedValue t (Round156.base 0) H 18 0)) ∧
    (Round168.Fixed.secondTrack t H).2.1.reply =
      some (Round155.proofInput Round155.fixedPublic
        (Round168.Fixed.indexedValue t (Round156.base 1) H 18 0)) := by
  rw [(Round168.Fixed.tracked_source t H).2.1,(Round168.Fixed.tracked_source t H).2.2]
  exact ⟨rfl,rfl⟩

/-- Equal saved leaf labels at distinct logical coordinates are covered even
when their two input bytes are equal. Repeated ordinary queries alone are
not claimed to satisfy Collision. -/
theorem equal_saved_labels_included (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q N : Nat) (address : Fin N → Bytes)
    (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord)
    (H : Bytes → State) (t u : Tree) (l m : Leaf)
    (savedL : Round67.HonestSave (run H T).2.2.2 t l)
    (savedM : Round67.HonestSave (run H T).2.2.2 u m)
    (different : Round67.coordinate t l ≠ Round67.coordinate u m)
    (readL : (l.address,l.label) ∈ (run H T).1)
    (readM : (m.address,m.label) ∈ (run H T).1)
    (same : l.label = m.label)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    Round56.Collision iv Q (run H T) := by
  by_cases eq : l.address = m.address
  · exact duplicate_included_collision T iv Q N address coord source H budget
      ⟨t,u,l,m,savedL,savedM,different,eq⟩
  · have consistent : ∀ av ∈ (run H T).1, av.2 = H av.1 := by
      rw [congrArg Prod.fst (run_projection H T)]
      exact FS.eval_consistent H _
    apply hashed_input_collision_included T iv Q H budget
    exact ⟨l.address,m.address,List.mem_map.mpr ⟨_,readL,rfl⟩,
      List.mem_map.mpr ⟨_,readM,rfl⟩,eq,(consistent _ readL).symm.trans
        (same.trans (consistent _ readM))⟩

#print axioms tree_write_shape
#print axioms tree_guards_length
#print axioms tree_terminal_cache
#print axioms round168_tree_grammar
#print axioms round168_reply_factorization
#print axioms equal_saved_labels_included
end AspisRR.Round170
end
