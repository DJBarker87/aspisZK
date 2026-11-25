import ComposeReplayXh7

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


/-- Program order by block rank, independent of oracle answers. -/
def OrderedBlocksX {O : Type} : Code33 O → Prop
  | .done _ => True
  | .ask ra k => ∀ v, AllRoles33 (fun r => blockRank33 ra.1.2.1 ≤ blockRank33 r.2.1) (k v) ∧ OrderedBlocksX (k v)

theorem ordered_bindX {O Z : Type} {P Q : Occurrence33 → Prop}
    (p : Code33 O) (f : O → Code33 Z) (hp : OrderedBlocksX p) (ap : AllRoles33 P p)
    (hf : ∀ o, OrderedBlocksX (f o)) (af : ∀ o, AllRoles33 Q (f o))
    (separated : ∀ r s, P r → Q s → blockRank33 r.2.1 ≤ blockRank33 s.2.1) : OrderedBlocksX (bind p f) := by
  induction p with
  | done o => exact hf o
  | ask ra k ih =>
    intro v
    exact ⟨all_bind33 _ _ _ (hp v).1 (fun o => all_mono33 _ (af o) (fun s hs => separated _ _ ap.1 hs)),
      ih v (hp v).2 (ap.2 v)⟩

theorem ordered_recordX {O : Type} (p : Code33 O) (h : OrderedBlocksX p) : OrderedBlocksX (record33 p) := by
  induction p with
  | done _ => trivial
  | ask ra k ih =>
    intro v
    constructor
    · exact all_bind33 _ _ _ (all_record33 _ _ (h v).1) (fun _ => trivial)
    · exact ordered_bindX _ _ (ih v (h v).2) (all_record33 _ _ (h v).1)
        (fun _ => trivial) (fun _ => trivial) (fun _ _ _ hs => False.elim hs)

theorem ordered_markX {O : Type} (a : Nat) (b : Block33) (p : Program Bytes State O) (j : Nat) :
    OrderedBlocksX (mark33 a b p j) := by
  induction p generalizing j with
  | done _ => trivial
  | ask addr k ih =>
    intro v
    exact ⟨all_mono33 _ (mark_all33 a b (k v) (j+1)) (by intro r h; rw [h.2.1]), ih v (j+1)⟩

def RankBoundsX {O : Type} (a lo hi : Nat) (p : Code33 O) : Prop :=
  AllRoles33 (fun r => r.1 = a ∧ lo ≤ blockRank33 r.2.1 ∧ blockRank33 r.2.1 ≤ hi) p ∧ OrderedBlocksX p

theorem rank_markX {O : Type} (a : Nat) (b : Block33) (p : Program Bytes State O) :
    RankBoundsX a (blockRank33 b) (blockRank33 b) (mark33 a b p 0) :=
  ⟨(mark_bounds33 a b p).1, ordered_markX a b p 0⟩

theorem rank_doneX {O : Type} (a lo hi : Nat) (o : O) : RankBoundsX a lo hi (.done o) := ⟨trivial,trivial⟩
theorem rank_recordX {O : Type} {a lo hi : Nat} (p : Code33 O) (h : RankBoundsX a lo hi p) :
    RankBoundsX a lo hi (record33 p) := ⟨all_record33 _ _ h.1, ordered_recordX _ h.2⟩
theorem rank_bindX {O Z : Type} {a lo mid next hi : Nat}
    (p : Code33 O) (f : O → Code33 Z) (hp : RankBoundsX a lo mid p)
    (hf : ∀ o, RankBoundsX a next hi (f o)) (sep : mid < next) (low : lo ≤ next) (high : mid ≤ hi) :
    RankBoundsX a lo hi (bind p f) := by
  constructor
  · exact all_bind33 _ _ _ (all_mono33 _ hp.1 (fun r h => ⟨h.1,h.2.1,h.2.2.trans high⟩))
      (fun o => all_mono33 _ (hf o).1 (fun r h => ⟨h.1,low.trans h.2.1,h.2.2⟩))
  · exact ordered_bindX _ _ hp.2 hp.1 (fun o => (hf o).2) (fun o => (hf o).1) (by
      intro r s hr hs; omega)

theorem material_rankX (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) : RankBoundsX a 2 8 (material33 a enc w c s store) := by
  unfold material33
  apply rank_bindX (mid:=2) (next:=3) _ _ (rank_markX a .maskSeed _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro mv
  apply rank_bindX (mid:=3) (next:=4) _ _ (rank_markX a .maskStream _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro m
  cases m.value with
  | none => exact rank_doneX _ _ _ _
  | some ms =>
    apply rank_bindX (mid:=4) (next:=5) _ _ (rank_markX a .sourceBinding _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro sv
    apply rank_bindX (mid:=5) (next:=6) _ _ (rank_markX a .dSeed _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro dv
    apply rank_bindX (mid:=6) (next:=7) _ _ (rank_markX a .dStream _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro d
    cases d.value with
    | none => exact rank_doneX _ _ _ _
    | some ds =>
      apply rank_bindX (mid:=7) (next:=8) _ _ (rank_markX a .c1Salts _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
      intro c1
      apply rank_bindX (mid:=8) (next:=9) _ _ (rank_markX a .c2Salts _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
      intro c2
      exact rank_doneX _ _ _ _

theorem prelude_rankX (a : Nat) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) :
    RankBoundsX a 0 8 (prelude33 a st w coins enc available store) := by
  unfold prelude33
  cases getSecrets coins available with
  | error os => exact rank_doneX _ _ _ _
  | ok sec =>
    apply rank_bindX (mid:=0) (next:=1) _ _ (rank_markX a .statement _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro pv
    apply rank_bindX (mid:=1) (next:=2) _ _ (rank_markX a .precommit _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro bv
    split
    · exact rank_doneX _ _ _ _
    · apply rank_bindX (mid:=8) (next:=9) _ _ (material_rankX _ _ _ _ _ _) _
        (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
      intro r
      exact rank_doneX _ _ _ _

theorem afterPrelude_rankX {C D : Type} (a : Nat) (d : AttemptData) (x : AspisRR.Public)
    (h : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × Prelude.Result) :
    RankBoundsX a 9 11 (afterPrelude33 a d x h helper padding enc mask a4 a5 r) := by
  unfold afterPrelude33
  apply rank_bindX (mid:=9) (next:=10) _ _
    (rank_recordX _ (rank_markX a .prefixTranscript _)) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro q3
  apply rank_bindX (mid:=10) (next:=11) _ _
    (rank_recordX _ (rank_markX a .arithmetic _)) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro q4
  exact rank_markX a .opening _

theorem attempt_rankX {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) :
    RankBoundsX k 0 11 (attempt33 s k store) := by
  unfold attempt33
  apply rank_bindX (mid:=8) (next:=9) _ _
    (rank_recordX _ (prelude_rankX _ _ _ _ _ _ _)) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro r
  apply rank_bindX (mid:=11) (next:=12) _ _
    (rank_recordX _ (afterPrelude_rankX _ _ _ _ _ _ _ _ _ _ _)) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro q
  exact rank_doneX _ _ _ _


theorem ordered_evalX {O : Type} (p : Code33 O) (L : (Occurrence33 × Bytes) → State)
    (h : OrderedBlocksX p) : ((eval L p).1).Pairwise
      (fun x y => blockRank33 x.1.1.2.1 ≤ blockRank33 y.1.1.2.1) := by
  induction p with
  | done o => simp [eval]
  | ask ra k ih =>
    simp only [eval, List.pairwise_cons]
    exact ⟨fun x hx => eval_all33 _ _ L (h (L ra)).1 x hx, ih _ (h (L ra)).2⟩

#print axioms attempt_rankX
#print axioms ordered_evalX
end PTOP.ComposeReplayX
end
