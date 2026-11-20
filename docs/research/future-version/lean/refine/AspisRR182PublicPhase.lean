import AspisRR182PublicLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round182
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired PVSim.Round23 Round84 Round176.HashTree Round178
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round174.stagedTable fixedLeaf perfect mean Round77.buildProgram Round173.semanticPhase

def PublicAddress (input : Bytes) : Prop :=
  input = [] ∨ ∃ k, Round87.TranscriptKind k ∧ Frame Round155.fixedPublic k input

def PrivateAddress (input : Bytes) : Prop :=
  Frame Round155.fixedPublic .leaf input ∨ Frame Round155.fixedPublic .node input ∨
    Frame Round155.fixedPublic .tagged input

theorem private_not_public (input : Bytes) (h : PrivateAddress input) : ¬ PublicAddress input := by
  rintro (empty | ⟨k,kind,fr⟩)
  · subst input
    rcases h with h | h | h
    · have sig := frame_signature h
      simp [Signature] at sig
    · have sig := frame_signature h
      simp [Signature] at sig
    · have sig := frame_signature h
      simp [Signature] at sig
  · rcases h with h | h | h
    all_goals
      exact frames_separate h fr
        (by rcases kind with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) rfl

theorem build_public_reads (root : State) (n : Nat) (bound : n ≤ 71) :
    PublicReads PublicAddress (Round77.buildProgram Round155.fixedPublic root Round87.payload n) := by
  induction n with
  | zero =>
    rw [Round77.buildProgram]
    exact ⟨Or.inr ⟨.initial,Or.inl rfl,Frame.initial root ⟨by decide,Or.inl rfl⟩⟩,fun _ => True.intro⟩
  | succ n ih =>
    rw [Round77.buildProgram]
    apply public_reads_bind _ _ _ (ih (by omega))
    intro s
    obtain ⟨k,kind,fr⟩ := Round87.producing_source Round155.fixedPublic
      ⟨by decide,Or.inl rfl⟩ root s (n+1) bound
    exact ⟨Or.inr ⟨k,kind,fr⟩,fun _ => True.intro⟩

theorem semantic_public_reads (root : State) :
    PublicReads PublicAddress (Round173.semanticPhase Round155.fixedPublic root) := by
  unfold Round173.semanticPhase
  apply public_reads_bind _ _ _ (build_public_reads root 71 (by omega))
  intro s
  exact ⟨Or.inr ⟨.squeeze,by simp [Round87.TranscriptKind],Frame.squeeze s⟩,fun _ => True.intro⟩

/-- The public reference's honest prefix retains all semantic reads and the
shared empty cell. Its only parameters are the two published roots. -/
def publicProgram (roots : Fin 2 → State) : Program Bytes State Unit :=
  .ask [] fun _ => bind (Round173.semanticPhase Round155.fixedPublic (roots 0)) fun _ =>
    bind (Round173.semanticPhase Round155.fixedPublic (roots 1)) fun _ => .done ()

theorem public_program_reads (roots : Fin 2 → State) : PublicReads PublicAddress (publicProgram roots) := by
  refine ⟨Or.inl rfl,fun _ => ?_⟩
  apply public_reads_bind _ _ _ (semantic_public_reads (roots 0))
  intro _
  exact public_reads_bind _ _ _ (semantic_public_reads (roots 1)) (fun _ => True.intro)

theorem public_program_eval (roots : Fin 2 → State) (H : Bytes → State) :
    eval H (publicProgram roots) = (Round181.publicEntries H roots,()) := by
  simp only [publicProgram,eval,eval_bind,Round173.semantic_phase_eval,
    Round181.publicEntries,List.append_nil,List.cons_append,List.nil_append]

theorem staged_public_empty (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State) :
    ∀ input, PublicAddress input → Round174.stagedTable coins salt labels input = none := by
  intro input visible
  have derivation (j : Fin Round168.Fixed.N) : Round168.address coins j ≠ input := by
    intro same
    apply private_not_public input _ visible
    rw [← same]
    exact Or.inr (Or.inr (Round168.Fixed.derive_frame _ _ _ _))
  have leaf (j : Fin Round174.B) : Round174.hiddenAddress salt j ≠ input := by
    intro same
    apply private_not_public input _ visible
    rw [← same]
    let l : Leaf := { Round156.base 0 with tag := treeTag .C1,
      payload := List.replicate 480 0, salt := salt (Round174.hiddenCoord j) }
    have fr := Frame.leaf (x := Round155.fixedPublic) .C1 l
      (show SourceLeaf .C1 l from ⟨rfl,List.length_replicate⟩)
    exact Or.inl (by simpa only [Round174.hiddenAddress,Round168.leafAddress,
      Round166.leafAddress,l,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput,List.cons_append,List.nil_append,List.append_assoc] using fr)
  unfold Round174.stagedTable
  rw [Round102.install_outside _ _ _ input leaf,Round102.install_outside _ _ _ input derivation]
  rfl

theorem partial_tree_private (salt : Fin Round168.Fixed.N → State) (call : Fin 2)
    (installed : Table Bytes State) (tree : Round176.HashTree)
    (s : PartialTree.Samples (fixedLeaf salt call) installed tree) :
    ∀ entry ∈ PartialTree.log (fixedLeaf salt call) installed tree s, PrivateAddress entry.1 := by
  induction tree with
  | leaf i =>
    intro entry mem
    cases List.mem_singleton.mp mem
    exact Or.inl (Round180.fixed_leaf_frame salt call i)
  | node l r il ir =>
    intro entry mem
    rcases List.mem_append.mp mem with old | last
    · rcases List.mem_append.mp old with left | right
      · exact il s.1 entry left
      · exact ir s.2.1 entry right
    · cases List.mem_singleton.mp last
      exact Or.inr (Or.inl (Frame.node _ _))

/-- The concrete public prefix has the same complete-view law with both
sampled tree caches and the installed salts/eligible labels removed. Roots
are fixed parameters; all private indicators may remain inside the score. -/
theorem two_tree_public_cache_law (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (roots : Fin 2 → State)
    (left : PartialTree.Samples (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (perfect 18 0))
    (right : PartialTree.Samples (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (perfect 18 0))
    (score : View Bytes State Unit → ℚ) :
    lazyMean (publicProgram roots)
      (Round167.cacheWrites
        (PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (perfect 18 0) left ++
          PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (perfect 18 0) right)
        (Round174.stagedTable coins salt labels)) score =
      lazyMean (publicProgram roots) emptyTable score := by
  apply public_cache_law PublicAddress _ (public_program_reads roots) _ (staged_public_empty coins salt labels)
  intro entry mem
  apply private_not_public
  rcases List.mem_append.mp mem with leftMem | rightMem
  · exact partial_tree_private salt 0 _ _ left entry leftMem
  · exact partial_tree_private salt 1 _ _ right entry rightMem

#print axioms private_not_public
#print axioms build_public_reads
#print axioms semantic_public_reads
#print axioms public_program_reads
#print axioms public_program_eval
#print axioms staged_public_empty
#print axioms partial_tree_private
#print axioms two_tree_public_cache_law
end AspisRR.Round182
end
