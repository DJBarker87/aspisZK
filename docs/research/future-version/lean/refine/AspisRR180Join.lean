import AspisRR180Collect
import AspisRR180TreeClean

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round180
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179
attribute [local instance] Classical.propDecidable
attribute [local irreducible] perfect program Round174.stagedTable fixedLeaf
  Round168.Fixed.sample Round168.Fixed.sampleLog Round168.Fixed.inputs
  phaseProgram blocksProgram middlePhase tailPhase openings Round174.twoCallProgram

theorem middle_eval (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (root : State) (H : Bytes → State) :
    eval H (middlePhase coins salt root) =
      (Round173.semanticLog H Round155.fixedPublic root ++
        (eval H (openings (fixedLeaf salt 0))).1 ++
        Round168.Fixed.sampleLog (Round168.expand (Round168.decodeCoins coins)) H 1,()) := by
  simp only [middlePhase,eval_bind,Round173.semantic_phase_eval,Round168.Fixed.sample_eval,
    Round168.Fixed.sampleLog,eval,List.append_nil,List.append_assoc]

theorem tree_eval_inputs (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (tree : Round176.HashTree) :
    (eval H (program (fixedLeaf salt a) tree)).1.map Prod.fst =
      tree.inputs (fixedLeaf salt a) H := by
  rw [program_eval,List.map_map]
  exact List.map_id _

theorem captured_suffix_log {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).1 =
      (eval H (Round174.twoCallProgram tape post)).1 := by
  simp only [Round174.two_call_eval,Round87.capture_eval]

/-- Both in-place tree markers hold on every complete clean execution.
Only the original first-read budget and honest injective salts are used. -/
theorem clean_blocks_fresh {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (iv : State) (Q : Nat)
    (post : Reply → Reply → Program Bytes State O)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (H : Bytes → State)
    (clean : let K := complete (Round174.stagedTable coins salt labels) H
      ¬ BinCombinedMerkleCollision.Coll iv Q
        (eval K (phaseProgram coins salt (fun l r => Round87.capture (post l r))))) :
    blocksFresh (Round174.stagedTable coins salt labels)
      (eval (complete (Round174.stagedTable coins salt labels) H)
        (blocksProgram coins salt (fun l r => Round87.capture (post l r)))).2 := by
  let t := Round174.stagedTable coins salt labels
  let K := complete t H
  let tape := Round168.expand (Round168.decodeCoins coins)
  let suffix := fun l r => Round87.capture (post l r)
  generalize hp : eval K (Round168.Fixed.sample tape 0 0) = p
  generalize hl : eval K (program (fixedLeaf salt 0) (perfect 18 0)) = l
  generalize hm : eval K (middlePhase coins salt l.2) = m
  generalize hr : eval K (program (fixedLeaf salt 1) (perfect 18 0)) = r
  generalize hz : eval K (tailPhase salt suffix l.2 r.2) = z
  have data : (eval K (blocksProgram coins salt suffix)).2 = (p,l,m,r,z) :=
    by rw [blocksProgram,collect_eval,hp,hl,hm,hr,hz]
  have view : eval K (phaseProgram coins salt suffix) =
      (p.1 ++ l.1 ++ m.1 ++ r.1 ++ z.1,z.2) := by
    rw [← blocks_eval coins salt suffix K,data]
    rfl
  have cap : firstReads emptyTable (eval K (phaseProgram coins salt suffix)).1 ≤ Q := by
    rw [staged_phase_eval coins salt labels good suffix H,captured_suffix_log]
    exact budget K
  have included : ∀ input ∈ l.1.map Prod.fst ++ r.1.map Prod.fst,
      input ∈ (eval K (phaseProgram coins salt suffix)).1.map Prod.fst := by
    intro input mem
    rw [view]
    simp only [List.map_append,List.mem_append] at mem ⊢
    rcases mem with left|right
    · exact Or.inl (Or.inl (Or.inl (Or.inr left)))
    · exact Or.inl (Or.inr right)
  have inject : ∀ x ∈ l.1.map Prod.fst ++ r.1.map Prod.fst,
      ∀ y ∈ l.1.map Prod.fst ++ r.1.map Prod.fst, K x = K y → x = y := by
    intro x hx y hy same
    by_contra ne
    exact AllAddressCollisionTrace.outputs_injective iv BinRawByteCollisionTargets.pred K
      (eval K (phaseProgram coins salt suffix)).1 Q (FS.eval_consistent K _) cap clean
      x y (included x hx) (included y hy) ne same
  have li : l.1.map Prod.fst = (perfect 18 0).inputs (fixedLeaf salt 0) K :=
    by rw [← hl]; exact tree_eval_inputs salt 0 K _
  have ri : r.1.map Prod.fst = (perfect 18 0).inputs (fixedLeaf salt 1) K :=
    by rw [← hr]; exact tree_eval_inputs salt 1 K _
  have trees := clean_fixed_trees salt good K (by simpa only [li,ri] using inject)
  have ndl : (l.1.map Prod.fst).Nodup := by rw [li]; exact trees.1
  have ndr : (r.1.map Prod.fst).Nodup := by rw [ri]; exact trees.2.1
  have apart : ∀ x ∈ l.1.map Prod.fst, ∀ y ∈ r.1.map Prod.fst, x ≠ y := by
    simpa only [li,ri] using trees.2.2
  have pLog : p.1 = Round168.Fixed.sampleLog tape K 0 := by
    rw [← hp]; exact congrArg Prod.fst (Round168.Fixed.sample_eval tape K 0)
  have mLog : m.1 = Round173.semanticLog K Round155.fixedPublic l.2 ++
      (eval K (openings (fixedLeaf salt 0))).1 ++ Round168.Fixed.sampleLog tape K 1 := by
    rw [← hm]; exact congrArg Prod.fst (middle_eval coins salt l.2 K)
  have absentP (a : Fin 2) (input : Bytes)
      (mem : input ∈ (perfect 18 0).inputs (fixedLeaf salt a) K)
      (absent : t input = none) : Round167.cacheWrites p.1 t input = none := by
    apply cache_absent _ t input absent
    rw [pLog]
    exact sampler_tree_disjoint coins salt a K _ 0 input mem
  have agree : ∀ input value, t input = some value → K input = value :=
    fun input value hit => complete_cached t H input value hit
  rw [show (eval (complete (Round174.stagedTable coins salt labels) H)
    (blocksProgram coins salt (fun l r => Round87.capture (post l r)))).2 = (p,l,m,r,z) from data]
  constructor
  · apply partial_of_oracle t _ K l.1 agree (by rw [← hl]; exact FS.eval_consistent K _) ndl
    intro input mem absent
    exact absentP 0 input (li ▸ mem) absent
  · apply partial_of_oracle t _ K r.1 agree (by rw [← hr]; exact FS.eval_consistent K _) ndr
    intro input mem absent
    have inR : input ∈ (perfect 18 0).inputs (fixedLeaf salt 1) K := ri ▸ mem
    apply cache_absent m.1 _ input
    · apply cache_absent l.1 _ input (absentP 1 input inR absent)
      intro entry he eq
      exact apart entry.1 (List.mem_map.mpr ⟨entry,he,rfl⟩) input mem eq.symm
    · intro entry he
      rw [mLog] at he
      rcases List.mem_append.mp he with prior | sample
      · rcases List.mem_append.mp prior with semantic | opening
        · exact semantic_tree_disjoint salt 1 K l.2 _ input inR entry semantic
        · have inL := openings_in_tree salt 0 K entry opening
          exact fun eq => trees.2.2 entry.1 inL input inR eq.symm
      · exact sampler_tree_disjoint coins salt 1 K _ 1 input inR entry sample

/-- Round179's CleanPhaseJoin, with its exact original quantifiers. -/
theorem clean_phase_join (O : Type) (iv : State) (Q : Nat) : CleanPhaseJoin O iv Q := by
  intro coins salt labels good post budget
  let t := Round174.stagedTable coins salt labels
  let suffix := fun l r => Round87.capture (post l r)
  let score := fun (p : View Bytes State Public) (l : View Bytes State State)
    (m : View Bytes State Unit) (r : View Bytes State State)
    (z : View Bytes State (View Bytes State O)) => cleanSuffixScore labels iv Q (joinedSuffixView p l m r z)
  rw [← blocks_indicator_law coins salt labels suffix score]
  apply cached_eval_transport
  intro H
  have data := blocks_eval coins salt suffix (complete t H)
  change cleanSuffixScore labels iv Q (eval (complete t H) (phaseProgram coins salt suffix)) = _
  by_cases clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval (complete t H) (phaseProgram coins salt suffix))
  · have markers := clean_blocks_fresh coins salt labels good iv Q post budget H clean
    rw [if_pos markers]
    exact congrArg (cleanSuffixScore labels iv Q) data.symm
  · have zero : cleanSuffixScore labels iv Q
        (eval (complete t H) (phaseProgram coins salt suffix)) = 0 := by
      simp only [cleanSuffixScore,clean,false_and,ite_false]
    rw [zero]
    split
    · exact zero.symm.trans (congrArg (cleanSuffixScore labels iv Q) data.symm)
    · rfl

#print axioms middle_eval
#print axioms tree_eval_inputs
#print axioms captured_suffix_log
#print axioms clean_blocks_fresh
#print axioms clean_phase_join
end AspisRR.Round180
end
