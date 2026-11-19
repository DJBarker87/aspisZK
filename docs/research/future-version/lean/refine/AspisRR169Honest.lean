import AspisRR169Publication

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round169
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round102.install

abbrev PairTape := Fin 2 → State

/-- The existing secret-seed derivation frame, one coordinate per call. -/
def derive (secret : PairTape) (i : Fin 2) : Bytes :=
  Round168.Fixed.derive (Round168.expand secret) i.val 0

/-- The same salted leaf frame used by the END fixture. -/
def leaf (salt : PairTape) (i : Fin 2) : Bytes :=
  [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (salt i)

def leafOne (salt : State) : Bytes :=
  [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes salt

/-- Fixed honest code: two private seeds, two derived salts, two salted leaf
answers and two parent hashes. The sole public result is the pair of roots. -/
def honest (secret : PairTape) : Program Bytes State (State × State) :=
  .ask (derive secret 0) fun salt0 =>
    .ask (derive secret 1) fun salt1 =>
      .ask (leafOne salt0) fun label0 =>
        .ask (leafOne salt1) fun label1 => publishParents label0 label1

theorem derive_length (secret : PairTape) (i : Fin 2) : (derive secret i).length = 138 := by
  norm_num [derive,Round168.Fixed.derive,Round84.privateTag,bytes_length]

theorem leaf_length (salt : PairTape) (i : Fin 2) : (leaf salt i).length = 514 := by
  simp only [leaf,List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]

theorem derive_injective (secret : PairTape) : Function.Injective (derive secret) := by
  intro i j eq
  apply Fin.ext
  exact (Round168.Fixed.derive_injective (Round168.expand secret) i.val j.val 0 0
    (by omega) (by omega) (by decide) (by decide) eq).1

theorem leaf_injective (salt : PairTape) (good : Function.Injective salt) :
    Function.Injective (leaf salt) := by
  intro i j eq
  apply good
  let l := Round163Core.indexedLeaf (fun _ _ => salt i) (Round156.base 0) 0 0 0
  let m := Round163Core.indexedLeaf (fun _ _ => salt j) (Round156.base 0) 0 0 0
  exact Round124.address_salt l m eq

theorem derive_leaf_separate (secret salt : PairTape) (i j : Fin 2) :
    derive secret i ≠ leaf salt j := by
  intro eq
  have lengths := congrArg List.length eq
  rw [derive_length,leaf_length] at lengths
  omega

attribute [local irreducible] honest derive leaf

/-- This equality is on the chronological lazy byte-string oracle. Uniform
private seeds are the outer independent honest coin draw. -/
theorem honest_presampling (secret : PairTape) (score : State × State → ℚ) :
    lazyMean (honest secret) emptyTable (fun r => score r.2) =
      mean (fun salt : PairTape => if Function.Injective salt then
        mean (fun labels : PairTape => lazyMean (honest secret)
          (Round102.install (leaf salt) labels (Round102.install (derive secret) salt emptyTable))
          (fun r => score r.2))
      else lazyMean (honest secret) (Round102.install (derive secret) salt emptyTable)
        (fun r => score r.2)) := by
  have law := Round166.adaptive_presampling (I := Bytes) (A := State) (O := State × State)
    2 2 (derive secret) leaf (fun s : PairTape => Function.Injective s)
    (derive_injective secret) leaf_injective (fun salt _ => derive_leaf_separate secret salt)
    (honest secret) (emptyTable : Table Bytes State) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun r : View Bytes State (State × State) => score r.2)
  convert law using 1
  apply mean_congr
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
  · simp only [if_neg good]

/-- Only the fresh parent cells influence a score on the published roots. -/
theorem parents_fresh (left right : State) (t : Table Bytes State)
    (freshLeft : t (Fixed.nodeAddress left 0) = none)
    (freshRight : t (Fixed.nodeAddress right 0) = none) (score : State × State → ℚ) :
    lazyMean (publishParents left right) t (fun r => score r.2) =
      lazyMean (publishParents left right) emptyTable (fun r => score r.2) := by
  simp only [publishParents,lazyMean,freshLeft,emptyTable]
  apply mean_congr
  intro root
  by_cases same : Fixed.nodeAddress right 0 = Fixed.nodeAddress left 0
  · simp only [put,if_pos same,lazyMean]
  · simp only [put,if_neg same,freshRight,emptyTable,lazyMean]

/-- On every injective salt branch, the installed leaves have the requested
answers; parent cells are fresh by the three frame lengths. -/
theorem honest_staged_publication (secret salt labels : PairTape)
    (good : Function.Injective salt) (score : State × State → ℚ) :
    lazyMean (honest secret)
      (Round102.install (leaf salt) labels (Round102.install (derive secret) salt emptyTable))
      (fun r => score r.2) =
    lazyMean (publishParents (labels 0) (labels 1)) emptyTable (fun r => score r.2) := by
  let t := Round102.install (leaf salt) labels (Round102.install (derive secret) salt emptyTable)
  have hd (i : Fin 2) : t (derive secret i) = some (salt i) := by
    dsimp only [t]
    rw [Round102.install_outside (leaf salt) labels _ _
      (fun j => (derive_leaf_separate secret salt i j).symm)]
    exact Round102.install_at (derive secret) (derive_injective secret) salt emptyTable i
  have hl (i : Fin 2) : t (leafOne (salt i)) = some (labels i) := by
    have same : leafOne (salt i) = leaf salt i := by unfold leafOne leaf; rfl
    rw [same]
    exact Round102.install_at (leaf salt) (leaf_injective salt good) labels _ i
  have hp (label : State) : t (Fixed.nodeAddress label 0) = none := by
    have plen : (Fixed.nodeAddress label 0).length = 65 := by
      simp only [Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length]
    dsimp only [t]
    rw [Round102.install_outside (leaf salt) labels _ _ (fun j => by
      intro eq; have e := congrArg List.length eq; rw [leaf_length,plen] at e; omega)]
    rw [Round102.install_outside (derive secret) salt _ _ (fun i => by
      intro eq; have e := congrArg List.length eq; rw [derive_length,plen] at e; omega)]
    rfl
  change lazyMean (honest secret) t _ = _
  simp only [honest,lazyMean,hd,hl]
  exact parents_fresh (labels 0) (labels 1) t (hp _) (hp _) score

/-- The finding persists with arbitrary secret seeds and with distinct salt
coordinates. It concerns publication, before any adversary/verifier input. -/
theorem secret_salted_publication_counterexample (secret salt : PairTape)
    (good : Function.Injective salt) :
    let staged := fun labels : PairTape =>
      lazyMean (honest secret)
        (Round102.install (leaf salt) labels (Round102.install (derive secret) salt emptyTable))
        (fun r => if r.2.1 = r.2.2 then (1:ℚ) else 0)
    staged (fun _ => 0) = 1 ∧
    staged (fun i => if i = 0 then (fun _ => 1) else 0) = 1/(2:ℚ)^256 := by
  intro staged
  have same := honest_staged_publication secret salt (fun _ => 0) good
    (fun roots => if roots.1 = roots.2 then (1:ℚ) else 0)
  have diff := honest_staged_publication secret salt
    (fun i => if i = 0 then (fun _ => 1) else 0) good
    (fun roots => if roots.1 = roots.2 then (1:ℚ) else 0)
  constructor
  · exact same.trans publication_blindness_counterexample.1
  · simpa only [show (1 : Fin 2) ≠ 0 from by decide,if_pos rfl,if_neg] using
      diff.trans publication_blindness_counterexample.2.1

#print axioms derive_length
#print axioms leaf_length
#print axioms derive_injective
#print axioms leaf_injective
#print axioms derive_leaf_separate
#print axioms honest_presampling
#print axioms parents_fresh
#print axioms honest_staged_publication
#print axioms secret_salted_publication_counterexample
end AspisRR.Round169
end
