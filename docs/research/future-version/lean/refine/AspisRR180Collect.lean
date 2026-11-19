import AspisRR180Fresh

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round180
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179
attribute [local instance] Classical.propDecidable
attribute [local irreducible] perfect program Round174.stagedTable fixedLeaf mean

theorem lazy_bind {X Y : Type} (p : Program Bytes State X)
    (next : X → Program Bytes State Y) (t : Table Bytes State)
    (score : View Bytes State Y → ℚ) :
    lazyMean (bind p next) t score = lazyMean p t (fun r =>
      lazyMean (next r.2) (Round167.cacheWrites r.1 t)
        (fun s => score (r.1 ++ s.1,s.2))) := by
  induction p generalizing t score with
  | done x => rfl
  | ask input tail ih =>
    cases hit : t input with
    | some answer =>
      simp only [AspisV8R19.OracleProgramOps.bind,lazyMean,hit]
      rw [ih]
      simp only [Round167.cacheWrites,List.foldl_cons]
      rw [Round172.put_hit t input answer hit]
      rfl
    | none =>
      simp only [AspisV8R19.OracleProgramOps.bind,lazyMean,hit]
      apply mean_congr
      intro answer
      rw [ih]
      rfl

theorem captured_bind {X Y : Type} (p : Program Bytes State X)
    (next : View Bytes State X → Program Bytes State Y) (t : Table Bytes State)
    (score : Y → ℚ) :
    lazyMean (bind (Round87.capture p) next) t (fun r => score r.2) =
      lazyMean p t (fun r => lazyMean (next r) (Round167.cacheWrites r.1 t)
        (fun s => score s.2)) := by
  rw [lazy_bind]
  apply cached_eval_transport
  intro H
  rw [Round87.capture_eval]

abbrev Blocks (O : Type) := View Bytes State Public × View Bytes State State ×
  View Bytes State Unit × View Bytes State State × View Bytes State O

def collectFive {O : Type} (pre : Program Bytes State Public)
    (left : Program Bytes State State) (middle : State → Program Bytes State Unit)
    (right : Program Bytes State State) (tail : State → State → Program Bytes State O) :
    Program Bytes State (Blocks O) :=
  bind (Round87.capture pre) fun p =>
    bind (Round87.capture left) fun l =>
      bind (Round87.capture (middle l.2)) fun m =>
        bind (Round87.capture right) fun r =>
          bind (Round87.capture (tail l.2 r.2)) fun z => .done (p,l,m,r,z)

theorem collect_eval {O : Type} (pre : Program Bytes State Public)
    (left : Program Bytes State State) (middle : State → Program Bytes State Unit)
    (right : Program Bytes State State) (tail : State → State → Program Bytes State O)
    (H : Bytes → State) :
    (eval H (collectFive pre left middle right tail)).2 =
      (eval H pre,eval H left,eval H (middle (eval H left).2),eval H right,
        eval H (tail (eval H left).2 (eval H right).2)) := by
  simp only [collectFive,eval_bind,Round87.capture_eval,eval]

def blocksProgram {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (post : Reply → Reply → Program Bytes State O) :
    Program Bytes State (Blocks O) :=
  collectFive (Round168.Fixed.sample (Round168.expand (Round168.decodeCoins coins)) 0 0)
    (program (fixedLeaf salt 0) (perfect 18 0)) (middlePhase coins salt)
    (program (fixedLeaf salt 1) (perfect 18 0)) (tailPhase salt post)

def blocksView {O : Type} (b : Blocks O) : View Bytes State O :=
  (b.1.1 ++ b.2.1.1 ++ b.2.2.1.1 ++ b.2.2.2.1.1 ++ b.2.2.2.2.1,b.2.2.2.2.2)

def blocksFresh {O : Type} (t : Table Bytes State) (b : Blocks O) : Prop :=
  PartialFresh t (Round167.cacheWrites b.1.1 t) b.2.1.1 ∧
    PartialFresh t (Round167.cacheWrites b.2.2.1.1
      (Round167.cacheWrites b.2.1.1 (Round167.cacheWrites b.1.1 t))) b.2.2.2.1.1

theorem collect_phase_eval {O : Type}
    (s0 s1 : Program Bytes State Public) (t0 t1 : Program Bytes State State)
    (m0 m1 : State → Program Bytes State Unit) (o0 o1 : Program Bytes State Unit)
    (post : State → State → Program Bytes State O) (H : Bytes → State) :
    blocksView (eval H (collectFive s0 t0
      (fun l => bind (m0 l) fun _ => bind o0 fun _ => bind s1 fun _ => .done ())
      t1 (fun l r => bind (m1 r) fun _ => bind o1 fun _ => post l r))).2 =
      eval H (phaseChain s0 t0 m0 o0 s1 t1 m1 o1 post) := by
  simp only [collectFive,blocksView,phaseChain,eval_bind,Round87.capture_eval,eval,
    List.append_assoc,List.nil_append,List.append_nil]

/-- Capture every phase without changing any read or its chronological position. -/
theorem blocks_eval {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (post : Reply → Reply → Program Bytes State O)
    (H : Bytes → State) :
    blocksView (eval H (blocksProgram coins salt post)).2 = eval H (phaseProgram coins salt post) :=
  collect_phase_eval _ _ _ _ _ _ _ _ _ H

def markedScore {O : Type} (t : Table Bytes State)
    (score : View Bytes State Public → View Bytes State State → View Bytes State Unit →
      View Bytes State State → View Bytes State O → ℚ) (b : Blocks O) : ℚ :=
  if blocksFresh t b then score b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 else 0

/-- The chronological mean is the original phase observation with both
freshness markers applied after collecting the complete execution. -/
theorem blocks_indicator_law {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (score : View Bytes State Public → View Bytes State State → View Bytes State Unit →
      View Bytes State State → View Bytes State O → ℚ) :
    lazyMean (blocksProgram coins salt post) (Round174.stagedTable coins salt labels)
      (fun v => if blocksFresh (Round174.stagedTable coins salt labels) v.2 then
        score v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 else 0) =
      chronologicalMean coins salt labels post score := by
  change lazyMean (blocksProgram coins salt post) (Round174.stagedTable coins salt labels)
    (fun v => markedScore (Round174.stagedTable coins salt labels) score v.2) = _
  unfold blocksProgram collectFive chronologicalMean
  rw [captured_bind]
  apply lazyMean_congr
  intro p
  rw [captured_bind]
  apply lazyMean_congr
  intro l
  by_cases hl : PartialFresh (Round174.stagedTable coins salt labels)
      (Round167.cacheWrites p.1 (Round174.stagedTable coins salt labels)) l.1
  · rw [if_pos hl,captured_bind]
    apply lazyMean_congr
    intro m
    rw [captured_bind]
    apply lazyMean_congr
    intro r
    by_cases hr : PartialFresh (Round174.stagedTable coins salt labels)
        (Round167.cacheWrites m.1 (Round167.cacheWrites l.1
          (Round167.cacheWrites p.1 (Round174.stagedTable coins salt labels)))) r.1
    · rw [if_pos hr,captured_bind]
      apply lazyMean_congr
      intro z
      simp only [lazyMean,markedScore,blocksFresh,hl,hr,and_self,ite_true]
    · rw [if_neg hr,captured_bind]
      simp only [lazyMean,markedScore,blocksFresh,hl,hr,and_false,ite_false,lazyMean_const]
  · rw [if_neg hl,captured_bind]
    trans lazyMean (middlePhase coins salt l.2)
      (Round167.cacheWrites l.1 (Round167.cacheWrites p.1 (Round174.stagedTable coins salt labels)))
      (fun _ => (0:ℚ))
    swap
    · exact lazyMean_const _ _ 0
    apply lazyMean_congr
    intro m
    rw [captured_bind]
    trans lazyMean (program (fixedLeaf salt 1) (perfect 18 0))
      (Round167.cacheWrites m.1 (Round167.cacheWrites l.1
        (Round167.cacheWrites p.1 (Round174.stagedTable coins salt labels)))) (fun _ => (0:ℚ))
    swap
    · exact lazyMean_const _ _ 0
    apply lazyMean_congr
    intro r
    rw [captured_bind]
    simp only [lazyMean,markedScore,blocksFresh,hl,false_and,ite_false,lazyMean_const]

#print axioms lazy_bind
#print axioms captured_bind
#print axioms blocks_eval
#print axioms blocks_indicator_law
end AspisRR.Round180
end
