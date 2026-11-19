import AspisRR169Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round169
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round102.install
abbrev FourTape := Fin 4 → State

def deriveFour (secret : PairTape) (i : Fin 4) : Bytes :=
  Round168.Fixed.derive (Round168.expand secret) (i.val/2) (i.val%2)

def leafFour (salt : FourTape) (i : Fin 4) : Bytes := leafOne (salt i)

/-- Two complete height-one trees; every child is a salted oracle leaf.
Both private per-call seeds are coins, and only the two roots are returned. -/
def honestFour (secret : PairTape) : Program Bytes State (State × State) :=
  .ask (deriveFour secret 0) fun s0 => .ask (deriveFour secret 1) fun s1 =>
  .ask (deriveFour secret 2) fun s2 => .ask (deriveFour secret 3) fun s3 =>
  .ask (leafOne s0) fun l0 => .ask (leafOne s1) fun l1 =>
  .ask (leafOne s2) fun l2 => .ask (leafOne s3) fun l3 =>
  .ask (Fixed.nodeAddress l0 l1) fun r0 =>
  .ask (Fixed.nodeAddress l2 l3) fun r1 => .done (r0,r1)

theorem deriveFour_length (secret : PairTape) (i : Fin 4) : (deriveFour secret i).length = 138 := by
  norm_num [deriveFour,Round168.Fixed.derive,Round84.privateTag,bytes_length]

theorem leafFour_length (salt : FourTape) (i : Fin 4) : (leafFour salt i).length = 514 := by
  simp only [leafFour,leafOne,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,bytes_length]

theorem deriveFour_injective (secret : PairTape) : Function.Injective (deriveFour secret) := by
  intro i j eq
  have pair := Round168.Fixed.derive_injective (Round168.expand secret)
    (i.val/2) (j.val/2) (i.val%2) (j.val%2)
    (by omega) (by omega) (by have := Nat.mod_lt i.val (by omega : 0 < 2); dsimp [Round168.Fixed.L]; omega)
    (by have := Nat.mod_lt j.val (by omega : 0 < 2); dsimp [Round168.Fixed.L]; omega) eq
  apply Fin.ext
  omega

theorem leafFour_injective (salt : FourTape) (good : Function.Injective salt) :
    Function.Injective (leafFour salt) := by
  intro i j eq
  apply good
  let l := Round163Core.indexedLeaf (fun _ _ => salt i) (Round156.base 0) 0 0 0
  let m := Round163Core.indexedLeaf (fun _ _ => salt j) (Round156.base 0) 0 0 0
  exact Round124.address_salt l m eq

theorem four_separate (secret : PairTape) (salt : FourTape) (i j : Fin 4) :
    deriveFour secret i ≠ leafFour salt j := by
  intro eq
  have e := congrArg List.length eq
  rw [deriveFour_length,leafFour_length] at e
  omega

attribute [local irreducible] honestFour deriveFour leafFour

theorem four_presampling (secret : PairTape) (score : State × State → ℚ) :
    lazyMean (honestFour secret) emptyTable (fun r => score r.2) =
      mean (fun salt : FourTape => if Function.Injective salt then
        mean (fun labels : FourTape => lazyMean (honestFour secret)
          (Round102.install (leafFour salt) labels
            (Round102.install (deriveFour secret) salt emptyTable)) (fun r => score r.2))
      else lazyMean (honestFour secret) (Round102.install (deriveFour secret) salt emptyTable)
        (fun r => score r.2)) := by
  have law := Round166.adaptive_presampling (I := Bytes) (A := State) (O := State × State)
    4 4 (deriveFour secret) leafFour (fun s : FourTape => Function.Injective s)
    (deriveFour_injective secret) leafFour_injective (fun salt _ => four_separate secret salt)
    (honestFour secret) (emptyTable : Table Bytes State) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun r : View Bytes State (State × State) => score r.2)
  convert law using 1
  apply mean_congr
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
  · simp only [if_neg good]

/-- Fix the two other unopened coordinates while comparing the left children.
These are leaf-answer samples, not constants substituted into honest code. -/
def fourLabels (labels : PairTape) (i : Fin 4) : State :=
  if i = 0 then labels 0 else if i = 2 then labels 1 else 0

theorem four_staged_publication (secret : PairTape) (salt : FourTape) (labels : PairTape)
    (good : Function.Injective salt) (score : State × State → ℚ) :
    lazyMean (honestFour secret)
      (Round102.install (leafFour salt) (fourLabels labels)
        (Round102.install (deriveFour secret) salt emptyTable)) (fun r => score r.2) =
      lazyMean (publishParents (labels 0) (labels 1)) emptyTable (fun r => score r.2) := by
  let t := Round102.install (leafFour salt) (fourLabels labels)
    (Round102.install (deriveFour secret) salt emptyTable)
  have hd (i : Fin 4) : t (deriveFour secret i) = some (salt i) := by
    dsimp only [t]
    rw [Round102.install_outside (leafFour salt) (fourLabels labels) _ _
      (fun j => (four_separate secret salt i j).symm)]
    exact Round102.install_at (deriveFour secret) (deriveFour_injective secret) salt emptyTable i
  have hl (i : Fin 4) : t (leafOne (salt i)) = some (fourLabels labels i) := by
    have same : leafOne (salt i) = leafFour salt i := by unfold leafFour; rfl
    rw [same]
    exact Round102.install_at (leafFour salt) (leafFour_injective salt good) (fourLabels labels) _ i
  have hp (label : State) : t (Fixed.nodeAddress label 0) = none := by
    have plen : (Fixed.nodeAddress label 0).length = 65 := by
      simp only [Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length]
    dsimp only [t]
    rw [Round102.install_outside (leafFour salt) (fourLabels labels) _ _ (fun j => by
      intro eq; have e := congrArg List.length eq; rw [leafFour_length,plen] at e; omega)]
    rw [Round102.install_outside (deriveFour secret) salt _ _ (fun i => by
      intro eq; have e := congrArg List.length eq; rw [deriveFour_length,plen] at e; omega)]
    rfl
  change lazyMean (honestFour secret) t _ = _
  simp only [honestFour,lazyMean,hd,hl,fourLabels,
    show (1 : Fin 4) ≠ 0 from by decide,show (1 : Fin 4) ≠ 2 from by decide,
    show (2 : Fin 4) ≠ 0 from by decide,show (3 : Fin 4) ≠ 0 from by decide,
    show (3 : Fin 4) ≠ 2 from by decide,ite_true,ite_false]
  simpa only [publishParents,lazyMean] using
    parents_fresh (labels 0) (labels 1) t (hp _) (hp _) score

/-- Full-tree honest-code counterexample on the good salt branch. No opened
label, seed, salt or private query log is included in the public result. -/
theorem four_leaf_publication_counterexample (secret : PairTape) (salt : FourTape)
    (good : Function.Injective salt) :
    let staged := fun labels : PairTape => lazyMean (honestFour secret)
      (Round102.install (leafFour salt) (fourLabels labels)
        (Round102.install (deriveFour secret) salt emptyTable))
      (fun r => if r.2.1 = r.2.2 then (1:ℚ) else 0)
    staged (fun _ => 0) = 1 ∧
      staged (fun i => if i = 0 then (fun _ => 1) else 0) = 1/(2:ℚ)^256 := by
  intro staged
  have eq0 := four_staged_publication secret salt (fun _ => 0) good
    (fun roots => if roots.1 = roots.2 then (1:ℚ) else 0)
  have eq1 := four_staged_publication secret salt
    (fun i => if i = 0 then (fun _ => 1) else 0) good
    (fun roots => if roots.1 = roots.2 then (1:ℚ) else 0)
  refine ⟨eq0.trans publication_blindness_counterexample.1,?_⟩
  simpa only [show (1 : Fin 2) ≠ 0 from by decide,if_pos rfl,if_neg] using
    eq1.trans publication_blindness_counterexample.2.1

#print axioms deriveFour_length
#print axioms leafFour_length
#print axioms deriveFour_injective
#print axioms leafFour_injective
#print axioms four_separate
#print axioms four_presampling
#print axioms four_staged_publication
#print axioms four_leaf_publication_counterexample
end AspisRR.Round169
end
