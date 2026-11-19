import AspisRR179Cached

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round179
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open Round176.HashTree
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round168.Fixed.sample Round168.Fixed.callCode
  Round168.Fixed.sampleLog Round168.Fixed.inputs Round163Core.indexedLog
  Round163Core.indexedValue Round174.stagedTable Round178.fixedLeaf
  Round177.callLeafAddress Round168.Fixed.indexedValue perfect program

theorem indexed_value_eq (tape : Nat → State) (b : Leaf) (H : Bytes → State) (n i : Nat) :
    Round168.Fixed.indexedValue tape b H n i =
      Round163Core.indexedValue (Round168.Fixed.saltAt tape H b) b H n i := by
  unfold Round168.Fixed.indexedValue
  rfl

def openings (a : Nat → Bytes) : Program Bytes State Unit :=
  .ask (a 0) fun _ => .ask (a 1) fun _ => .done ()

theorem openings_eval (a : Nat → Bytes) (H : Bytes → State) :
    eval H (openings a) = ([(a 0,H (a 0)),(a 1,H (a 1))],()) := rfl

/-- Symbolic phase combinator; neither tree is reduced during composition. -/
def phaseChain {P O : Type}
    (sample0 : Program Bytes State P) (tree0 : Program Bytes State State)
    (semantic0 : State → Program Bytes State Unit) (opening0 : Program Bytes State Unit)
    (sample1 : Program Bytes State P) (tree1 : Program Bytes State State)
    (semantic1 : State → Program Bytes State Unit) (opening1 : Program Bytes State Unit)
    (post : State → State → Program Bytes State O) : Program Bytes State O :=
  bind sample0 fun _ => bind tree0 fun left =>
    bind (semantic0 left) fun _ => bind opening0 fun _ =>
      bind sample1 fun _ => bind tree1 fun right =>
        bind (semantic1 right) fun _ => bind opening1 fun _ => post left right

/-- Assemble views without evaluating either tree expression. -/
def joinPhases {O : Type} (sample0 sample1 : List (Bytes × State))
    (semantic0 semantic1 : State → List (Bytes × State))
    (opening0 opening1 : List (Bytes × State))
    (post : State → State → View Bytes State O)
    (left right : View Bytes State State) : View Bytes State O :=
  (sample0 ++ left.1 ++ semantic0 left.2 ++ opening0 ++ sample1 ++ right.1 ++
    semantic1 right.2 ++ opening1 ++ (post left.2 right.2).1,(post left.2 right.2).2)

attribute [local irreducible] joinPhases

theorem phase_chain_eval {P O : Type}
    (sample0 : Program Bytes State P) (tree0 : Program Bytes State State)
    (semantic0 : State → Program Bytes State Unit) (opening0 : Program Bytes State Unit)
    (sample1 : Program Bytes State P) (tree1 : Program Bytes State State)
    (semantic1 : State → Program Bytes State Unit) (opening1 : Program Bytes State Unit)
    (post : State → State → Program Bytes State O) (H : Bytes → State) :
    eval H (phaseChain sample0 tree0 semantic0 opening0 sample1 tree1 semantic1 opening1 post) =
      joinPhases (eval H sample0).1 (eval H sample1).1
        (fun r => (eval H (semantic0 r)).1) (fun r => (eval H (semantic1 r)).1)
        (eval H opening0).1 (eval H opening1).1 (fun l r => eval H (post l r))
        (eval H tree0) (eval H tree1) := by
  simp only [phaseChain,eval_bind,joinPhases,List.append_assoc]

/-- Original chronological order, including the public empty cell and hits. -/
def phaseProgram {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State)
    (post : Reply → Reply → Program Bytes State O) : Program Bytes State O :=
  let tape := Round168.expand (Round168.decodeCoins coins)
  phaseChain (Round168.Fixed.sample tape 0 0)
    (program (Round178.fixedLeaf salt 0) (perfect 18 0))
    (Round173.semanticPhase Round155.fixedPublic) (openings (Round178.fixedLeaf salt 0))
    (Round168.Fixed.sample tape 1 0)
    (program (Round178.fixedLeaf salt 1) (perfect 18 0))
    (Round173.semanticPhase Round155.fixedPublic) (openings (Round178.fixedLeaf salt 1))
    (fun left right => post (some (Round155.proofInput Round155.fixedPublic left))
      (some (Round155.proofInput Round155.fixedPublic right)))

theorem staged_tree_eval (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (a : Fin 2) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    eval K (program (Round178.fixedLeaf salt a) (perfect 18 0)) =
      (Round163Core.indexedLog (Round168.Fixed.saltAt tape K (Round156.base a.val))
        (Round156.base a.val) K 18 0,
       Round168.Fixed.indexedValue tape (Round156.base a.val) K 18 0) := by
  intro K tape
  rw [indexed_value_eq]
  rw [← Round178.staged_fixed_program coins salt labels good H a]
  simp only [Round177.callLeafAddress,perfect_program,Round163Core.indexed_eval]
  rfl

theorem pair_replies (tape : Nat → State) (H : Bytes → State) :
    (Round168.Fixed.firstTrack tape H).2.1.reply =
      some (Round155.proofInput Round155.fixedPublic
        (Round168.Fixed.indexedValue tape (Round156.base 0) H 18 0)) ∧
    (Round168.Fixed.secondTrack tape H).2.1.reply =
      some (Round155.proofInput Round155.fixedPublic
        (Round168.Fixed.indexedValue tape (Round156.base 1) H 18 0)) := by
  rw [(Round168.Fixed.tracked_source tape H).2.2.1,
    (Round168.Fixed.tracked_source tape H).2.2.2]
  exact ⟨rfl,rfl⟩

theorem phase_program_eval {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    let tape := Round168.expand (Round168.decodeCoins coins)
    eval H (phaseProgram coins salt post) =
      joinPhases (eval H (Round168.Fixed.sample tape 0 0)).1
        (eval H (Round168.Fixed.sample tape 1 0)).1
        (fun r => (eval H (Round173.semanticPhase Round155.fixedPublic r)).1)
        (fun r => (eval H (Round173.semanticPhase Round155.fixedPublic r)).1)
        (eval H (openings (Round178.fixedLeaf salt 0))).1
        (eval H (openings (Round178.fixedLeaf salt 1))).1
        (fun l r => eval H (post (some (Round155.proofInput Round155.fixedPublic l))
          (some (Round155.proofInput Round155.fixedPublic r))))
        (eval H (program (Round178.fixedLeaf salt 0) (perfect 18 0)))
        (eval H (program (Round178.fixedLeaf salt 1) (perfect 18 0))) := by
  exact phase_chain_eval _ _ _ _ _ _ _ _ _ H

theorem phase_view_join {O : Type} (v : View Bytes State O)
    (prefix s0 s1 l0 l1 o0 o1 : List (Bytes × State))
    (sem0 sem1 : State → List (Bytes × State)) (post : State → State → View Bytes State O)
    (left right : State)
    (law : v = (prefix ++ (post left right).1,(post left right).2))
    (phases : prefix = s0 ++ (l0 ++ sem0 left ++ o0) ++
      s1 ++ (l1 ++ sem1 right ++ o1)) :
    v = joinPhases s0 s1 sem0 sem1 o0 o1 post (l0,left) (l1,right) := by
  rw [law,phases]
  simp only [joinPhases,List.append_assoc]

theorem two_call_public_eval {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    eval H (Round174.twoCallProgram tape post) =
      let z := eval H (post
        (some (Round155.proofInput Round155.fixedPublic
          (Round168.Fixed.indexedValue tape (Round156.base 0) H 18 0)))
        (some (Round155.proofInput Round155.fixedPublic
          (Round168.Fixed.indexedValue tape (Round156.base 1) H 18 0))))
      (Round174.pairLog tape H ++ z.1,z.2) := by
  simpa only [(pair_replies tape H).1,(pair_replies tape H).2] using
    Round174.two_call_eval tape post H

theorem actual_pair_phased_eval {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    eval H (Round174.twoCallProgram tape post) =
      joinPhases (Round168.Fixed.sampleLog tape H 0) (Round168.Fixed.sampleLog tape H 1)
        (Round173.semanticLog H Round155.fixedPublic) (Round173.semanticLog H Round155.fixedPublic)
        [(Round168.Fixed.indexedAddress tape (Round156.base 0) H 0,
            H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 0)),
          (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1,
            H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1))]
        [(Round168.Fixed.indexedAddress tape (Round156.base 1) H 0,
            H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 0)),
          (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1,
            H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1))]
        (fun l r => eval H (post (some (Round155.proofInput Round155.fixedPublic l))
          (some (Round155.proofInput Round155.fixedPublic r))))
        (Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 0))
          (Round156.base 0) H 18 0,Round168.Fixed.indexedValue tape (Round156.base 0) H 18 0)
        (Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 1))
          (Round156.base 1) H 18 0,Round168.Fixed.indexedValue tape (Round156.base 1) H 18 0) :=
  phase_view_join _ _ _ _ _ _ _ _ _ _ _ _ _ (two_call_public_eval tape post H)
    (Round174.honest_pair_phases tape H)

theorem staged_openings_eval (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (a : Fin 2) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    eval K (openings (Round178.fixedLeaf salt a)) =
      eval K (openings (Round168.Fixed.indexedAddress tape (Round156.base a.val) K)) := by
  intro K tape
  have leaf (i : Nat) (bound : i < Round168.Fixed.L) :
      Round178.fixedLeaf salt a i = Round168.Fixed.indexedAddress tape (Round156.base a.val) K i := by
    simpa only [Round177.callLeafAddress,Round168.Fixed.indexedAddress] using
      (Round178.staged_fixed_leaf coins salt labels good H a i bound).symm
  simp only [openings_eval,leaf 0 (by decide),leaf 1 (by decide)]

/-- Complete original view and output for every suffix program. -/
theorem staged_phase_eval {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    eval K (phaseProgram coins salt post) = eval K (Round174.twoCallProgram tape post) := by
  intro K tape
  rw [phase_program_eval,actual_pair_phased_eval]
  have t0 := staged_tree_eval coins salt labels good H 0
  have t1 := staged_tree_eval coins salt labels good H 1
  have o0 := staged_openings_eval coins salt labels good H 0
  have o1 := staged_openings_eval coins salt labels good H 1
  dsimp only at t0 t1 o0 o1
  rw [t0,t1,o0,o1]
  simp only [Round168.Fixed.sample_eval,← Round168.Fixed.sampleLog,
    Round173.semantic_phase_eval,openings_eval,K,tape,Fin.val_zero,Fin.val_one]

/-- Same retained-cache law for every complete-view score, including an
unnormalized Collision indicator. No property of the suffix is a premise. -/
theorem staged_phase_law {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State O) (score : View Bytes State O → ℚ) :
    lazyMean (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)
      (Round174.stagedTable coins salt labels) score =
    lazyMean (phaseProgram coins salt post) (Round174.stagedTable coins salt labels) score := by
  apply cached_eval_transport
  intro H
  rw [staged_phase_eval coins salt labels good post H]

#print axioms indexed_value_eq
#print axioms phase_chain_eval
#print axioms openings_eval
#print axioms staged_tree_eval
#print axioms pair_replies
#print axioms phase_program_eval
#print axioms phase_view_join
#print axioms two_call_public_eval
#print axioms actual_pair_phased_eval
#print axioms staged_openings_eval
#print axioms staged_phase_eval
#print axioms staged_phase_law
end AspisRR.Round179
end
