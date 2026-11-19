import AspisRR179Obstacle

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round180
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 PVSim.Round23.Provenance
open Round176.HashTree Round178 Round179 Round84
attribute [local instance] Classical.propDecidable
attribute [local irreducible] perfect program Round174.stagedTable fixedLeaf
  Round168.Fixed.sample Round168.Fixed.sampleLog Round168.Fixed.inputs

theorem fixed_leaf_frame (salt : Fin Round168.Fixed.N → State) (a : Fin 2) (i : Nat) :
    Frame Round155.fixedPublic .leaf (fixedLeaf salt a i) := by
  let l : Leaf := { Round156.base a.val with tag := treeTag .C1, payload := List.replicate 480 0, salt := salt (leafCoord a i) }
  have h : SourceLeaf .C1 l := ⟨rfl,List.length_replicate⟩
  simpa only [l,fixedLeaf,Round168.leafAddress,Round166.leafAddress,Leaf.address,
    Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput,
    List.cons_append,List.nil_append,List.append_assoc] using (Frame.leaf (x := Round155.fixedPublic) .C1 l h)

theorem tree_input_frame (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (tree : Round176.HashTree) (input : Bytes)
    (mem : input ∈ tree.inputs (fixedLeaf salt a) H) :
    Frame Round155.fixedPublic .leaf input ∨ Frame Round155.fixedPublic .node input := by
  obtain ⟨sub,_,rfl⟩ := List.mem_map.mp mem
  cases sub with
  | leaf i => exact Or.inl (fixed_leaf_frame salt a i)
  | node l r => exact Or.inr (Frame.node _ _)

theorem semantic_input_frame (H : Bytes → State) (root : State) (entry : Bytes × State)
    (mem : entry ∈ Round173.semanticLog H Round155.fixedPublic root) :
    ∃ k, Round87.TranscriptKind k ∧ Frame Round155.fixedPublic k entry.1 := by
  rcases List.mem_append.mp mem with chain | last
  · obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp chain
    obtain ⟨bound,_,addr⟩ := Round87.build_read H Round155.fixedPublic root Round87.payload 71
      i entry.1 entry.2 hit
    rcases addr with ⟨_,eq⟩ | ⟨j,_,eq⟩
    · exact ⟨.initial,Or.inl rfl,eq.symm ▸ Frame.initial root ⟨by decide,Or.inl rfl⟩⟩
    · obtain ⟨k,kind,fr⟩ := Round87.producing_source Round155.fixedPublic
        ⟨by decide,Or.inl rfl⟩ root (Round77.buildState H Round155.fixedPublic root Round87.payload j) i bound
      exact ⟨k,kind,eq.symm ▸ fr⟩
  · cases List.mem_singleton.mp last
    exact ⟨.squeeze,by simp [Round87.TranscriptKind],Frame.squeeze _⟩

theorem semantic_tree_disjoint (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (root : State) (tree : Round176.HashTree) :
    ∀ input ∈ tree.inputs (fixedLeaf salt a) H,
      ∀ entry ∈ Round173.semanticLog H Round155.fixedPublic root, input ≠ entry.1 := by
  intro input hi entry he
  obtain ⟨k,kind,fr⟩ := semantic_input_frame H root entry he
  rcases tree_input_frame salt a H tree input hi with leaf | node
  · exact frames_separate leaf fr (by rcases kind with h|h|h|h|h|h <;> subst k <;> decide)
  · exact frames_separate node fr (by rcases kind with h|h|h|h|h|h <;> subst k <;> decide)

theorem sampler_tree_disjoint (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (tree : Round176.HashTree) (call : Nat) :
    ∀ input ∈ tree.inputs (fixedLeaf salt a) H,
      ∀ entry ∈ Round168.Fixed.sampleLog (Round168.expand (Round168.decodeCoins coins)) H call,
        input ≠ entry.1 := by
  intro input hi entry he same
  have width : input.length = 514 ∨ input.length = 65 := by
    rcases tree_input_frame salt a H tree input hi with leaf | node
    · have sig := frame_signature leaf
      obtain ⟨sub,_,eq⟩ := List.mem_map.mp hi
      cases sub with
      | leaf i =>
        exact Or.inl (by rw [← eq]; simpa only [address,fixedLeaf] using Round166.leafAddress_length salt (leafCoord a i))
      | node l r =>
        exact Or.inr (by rw [← eq]; simp [address,Fixed.nodeAddress,bytes_length])
    · exact Or.inr ((frame_signature node).2)
  rw [Round168.Fixed.sampleLog] at he
  rcases List.mem_append.mp he with derivation | empty
  · obtain ⟨key,hk,rfl⟩ := List.mem_map.mp derivation
    rw [Round168.Fixed.inputs] at hk
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
    have fr := Round168.Fixed.derive_frame
      (Round168.expand (Round168.decodeCoins coins)) Round155.fixedPublic call i.val
    rcases tree_input_frame salt a H tree input hi with leaf | node
    · exact frames_separate leaf fr (by decide) same
    · exact frames_separate node fr (by decide) same
  · cases List.mem_singleton.mp empty
    have eq := congrArg List.length same
    simp only [List.length_nil] at eq
    rcases width with w|w <;> omega

/-- Prefix writes at other addresses preserve absence. -/
theorem cache_absent {I A : Type} [DecidableEq I] (tr : List (I × A))
    (t : Table I A) (input : I) (absent : t input = none)
    (apart : ∀ entry ∈ tr, input ≠ entry.1) :
    Round167.cacheWrites tr t input = none := by
  induction tr generalizing t with
  | nil => exact absent
  | cons e es ih =>
    apply ih (put t e.1 e.2) ?_ (fun e he => apart e (List.mem_cons_of_mem _ he))
    simpa only [put,if_neg (apart e List.mem_cons_self)] using absent

/-- Consistent retained writes preserve agreement with the completed oracle. -/
theorem cache_agrees {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (t : Table I A) (H : I → A) (tr : List (I × A))
    (agree : ∀ i v, t i = some v → H i = v)
    (consistent : ∀ e ∈ tr, e.2 = H e.1) :
    ∀ i v, Round167.cacheWrites tr t i = some v → H i = v := by
  induction tr generalizing t with
  | nil => exact agree
  | cons e es ih =>
    apply ih (put t e.1 e.2) ?_ (fun e he => consistent e (List.mem_cons_of_mem _ he))
    intro i v hit
    by_cases eq : i = e.1
    · subst i
      simp only [put,ite_true,Option.some.injEq] at hit
      exact (consistent e List.mem_cons_self).symm.trans hit
    · exact agree i v (by simpa only [put,if_neg eq] using hit)

theorem eval_at_agree {O : Type} (p : Program Bytes State O) (t : Table Bytes State)
    (H : Bytes → State) (agree : ∀ i v, t i = some v → H i = v) :
    eval (complete t H) p = eval H p := by
  have eq : complete t H = H := by
    funext i
    cases hit : t i with
    | none => simp only [complete,hit,Option.getD_none]
    | some v => rw [complete_cached t H i v hit,agree i v hit]
  rw [eq]

#print axioms fixed_leaf_frame
#print axioms tree_input_frame
#print axioms semantic_input_frame
#print axioms semantic_tree_disjoint
#print axioms sampler_tree_disjoint
#print axioms cache_absent
#print axioms cache_agrees
#print axioms eval_at_agree
end AspisRR.Round180
end
