import AspisRR186Trees

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round186
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round174.twoCallProgram Round174.honestPair Round174.pairLog
  Round174.stagedTable Round181.actualRoots phaseProgram mean Round163Core.indexedLog
  Round163Core.indexedValue Round168.Fixed.saltAt Round180.blocksProgram Round180.blocksFresh
  Round178.pairTreeLog perfect program

/-! ## The salts and the left-child values at the staged completion -/

theorem salt_at_coord (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt) (H : Bytes → State)
    (i : Fin Round168.Fixed.N) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let t := Round168.expand (Round168.decodeCoins coins)
    Round168.Fixed.saltAt t K (Round156.base (i.val / Round168.Fixed.L))
      (Round156.base (i.val / Round168.Fixed.L)) (i.val % Round168.Fixed.L) = salt i := by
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
  rw [hs]
  exact atSalt

theorem salt_guards_eq (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt) (H : Bytes → State)
    (a : Fin 2) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let t := Round168.expand (Round168.decodeCoins coins)
    Round174.saltGuards (Round168.Fixed.saltAt t K (Round156.base a.val))
      (Round156.base a.val) 18 0 = saltList salt a := by
  intro K t
  rw [Round181.salt_guards_leaves]
  unfold saltList
  apply List.map_congr_left
  intro p hp
  have bound := (perfect_leaf_bounds 18 0 p hp).2
  have hL : p < Round168.Fixed.L := by
    simpa only [Nat.zero_add, Nat.one_mul, show (2:Nat)^18 = Round168.Fixed.L from rfl] using bound
  have parts := leafCoord_parts a p hL
  have := salt_at_coord coins salt labels good H (leafCoord a p)
  dsimp only at this
  rw [parts.1, parts.2] at this
  exact this

def treeLogOf (a : Fin 2) (tlog : List (Bytes × State)) : List (Bytes × State) :=
  if a = 0 then tlog.take (Round89.cellCount 18) else tlog.drop (Round89.cellCount 18)

theorem tree_log_of_pair (tape : Nat → State) (K : Bytes → State) (a : Fin 2) :
    treeLogOf a (Round178.pairTreeLog tape K) =
      Round163Core.indexedLog (Round168.Fixed.saltAt tape K (Round156.base a.val))
        (Round156.base a.val) K 18 0 := by
  have len := Round163Core.indexed_log_length (Round168.Fixed.saltAt tape K (Round156.base 0))
    (Round156.base 0) K 18 0
  have two : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  unfold treeLogOf Round178.pairTreeLog
  rcases two with rfl | rfl
  · simp only [ite_true, Fin.val_zero]
    exact List.take_left' len
  · simp only [Fin.val_one, show ((1 : Fin 2) = 0) = False from by decide, ite_false]
    exact List.drop_left' len

/-- The full single-candidate guard grammar, written on the two tree logs and
the sampled secrets alone. -/
def dangerL (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (tlog : List (Bytes × State)) (input : Bytes) : Prop :=
  (∃ j, Round56.SuppliedLabel input (labels j)) ∨
    Round167.secretInput (Round168.decodeCoins coins) Round168.seedCandidate input ∨
    ∃ a : Fin 2, ∃ value, (value ∈ saltList salt a ∨
        value ∈ childValsT (perfect 18 0) (treeLogOf a tlog)) ∧
      bytes value = Round123.seedSuffix (Round176.touchCandidate input)

theorem danger_eq (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt) (H : Bytes → State)
    (input : Bytes) :
    dangerL coins salt labels (Round178.pairTreeLog (Round168.expand (Round168.decodeCoins coins))
        (complete (Round174.stagedTable coins salt labels) H)) input ↔
      Round181.fullDanger (Round168.decodeCoins coins)
        (complete (Round174.stagedTable coins salt labels) H) labels input := by
  unfold dangerL Round181.fullDanger
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply exists_congr
  intro a
  simp only [Round176.treeTouch, salt_guards_eq coins salt labels good H a,
    child_guards_log, tree_log_of_pair]

/-! ## The trees-first program -/

def treeProg (salt : Fin Round168.Fixed.N → State) : Program Bytes State (State × State) :=
  bind (program (fixedLeaf salt 0) (perfect 18 0)) fun left =>
    bind (program (fixedLeaf salt 1) (perfect 18 0)) fun right => .done (left, right)

def treeFirst (salt : Fin Round168.Fixed.N → State) :
    Program Bytes State (View Bytes State (State × State)) :=
  bind (Round87.capture (treeProg salt)) fun cv =>
    bind (Round182.publicProgram (Round182.rootsOf cv.2.1 cv.2.2)) fun _ => .done cv

theorem tree_first_eval (salt : Fin Round168.Fixed.N → State) (K : Bytes → State) :
    eval K (treeFirst salt) =
      ((eval K (treeProg salt)).1 ++ Round181.publicEntries K
        (Round182.rootsOf (eval K (treeProg salt)).2.1 (eval K (treeProg salt)).2.2),
        eval K (treeProg salt)) := by
  simp only [treeFirst, eval_bind, Round87.capture_eval, Round182.public_program_eval, eval,
    List.append_nil]

theorem tree_prog_eval (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt) (H : Bytes → State) :
    eval (complete (Round174.stagedTable coins salt labels) H) (treeProg salt) =
      (Round178.pairTreeLog (Round168.expand (Round168.decodeCoins coins))
          (complete (Round174.stagedTable coins salt labels) H),
        (Round181.actualRoots (Round168.decodeCoins coins)
          (complete (Round174.stagedTable coins salt labels) H) 0,
         Round181.actualRoots (Round168.decodeCoins coins)
          (complete (Round174.stagedTable coins salt labels) H) 1)) := by
  have t0 := Round179.staged_tree_eval coins salt labels good H 0
  have t1 := Round179.staged_tree_eval coins salt labels good H 1
  simp only [treeProg, eval_bind, t0, t1, eval, List.append_nil]
  unfold Round178.pairTreeLog Round181.actualRoots
  simp only [Fin.val_zero, Fin.val_one]

/-! ## The score carried by the trees-first program -/

def refParts {O : Type} (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (r : View Bytes State (State × State)) (pub : List (Bytes × State)) : ℚ :=
  lazyMean (Round182.budgetReference Q W []
      (Round182.publicSuffix post (Round182.rootsOf r.2.1 r.2.2)))
    (Round167.cacheWrites pub emptyTable) (fun z =>
      if ∃ input answer, (input, answer) ∈ z.1 ∧ dangerL coins salt labels r.1 input
      then (1:ℚ) else 0)

def markedParts {O : Type} (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (r : View Bytes State (State × State)) (pub : List (Bytes × State)) : ℚ :=
  if PartialFresh (Round174.stagedTable coins salt labels) (Round174.stagedTable coins salt labels) r.1
  then refParts coins salt labels post Q W r pub else 0

def firstScore {O : Type} (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (u : View Bytes State (View Bytes State (State × State))) : ℚ :=
  markedParts coins salt labels post Q W u.2 (u.1.drop u.2.1.length)

theorem honest_score_eq {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (H : Bytes → State) :
    Round185.markedViewReference coins salt labels post Q W
        (eval (complete (Round174.stagedTable coins salt labels) H)
          (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))) =
      firstScore coins salt labels post Q W
        (eval (complete (Round174.stagedTable coins salt labels) H) (treeFirst salt)) := by
  have hv := tree_prog_eval coins salt labels good H
  unfold firstScore
  rw [tree_first_eval, hv]
  simp only [List.drop_left]
  unfold Round185.markedViewReference markedParts
  by_cases m : Round185.pairMarker coins salt labels (complete (Round174.stagedTable coins salt labels) H)
  · have fr := (Round185.pair_fresh_iff coins salt labels H).mpr m
    rw [if_pos fr, Round184.view_reference_eq]
    have m' : PartialFresh (Round174.stagedTable coins salt labels)
        (Round174.stagedTable coins salt labels)
        (Round178.pairTreeLog (Round168.expand (Round168.decodeCoins coins))
          (complete (Round174.stagedTable coins salt labels) H)) := m
    simp only [if_pos m']
    unfold refParts Round183.referenceAt
    have roots : Round182.rootsOf
        (Round181.actualRoots (Round168.decodeCoins coins)
          (complete (Round174.stagedTable coins salt labels) H) 0)
        (Round181.actualRoots (Round168.decodeCoins coins)
          (complete (Round174.stagedTable coins salt labels) H) 1) =
        Round181.actualRoots (Round168.decodeCoins coins)
          (complete (Round174.stagedTable coins salt labels) H) := by
      funext a
      fin_cases a <;> rfl
    simp only [roots]
    have hd := danger_eq coins salt labels good H
    simp only [hd]
    rfl
  · have nf : ¬ Round185.pairFresh coins salt labels (eval
        (complete (Round174.stagedTable coins salt labels) H)
        (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))) :=
      fun h => m ((Round185.pair_fresh_iff coins salt labels H).mp h)
    have m' : ¬ PartialFresh (Round174.stagedTable coins salt labels)
        (Round174.stagedTable coins salt labels)
        (Round178.pairTreeLog (Round168.expand (Round168.decodeCoins coins))
          (complete (Round174.stagedTable coins salt labels) H)) := m
    simp only [if_neg nf, if_neg m']

#print axioms child_vals_log
#print axioms child_guards_log
#print axioms salt_guards_eq
#print axioms danger_eq
#print axioms tree_prog_eval
#print axioms honest_score_eq
end AspisRR.Round186
end
