import E2EHarvestCollision

/-! Counted Merkle path evaluation from a valid extracted witness.
The selected commitment is already present in its pair leaf. -/
set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.UtxoConservation AspisE2E.MerkleForest
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local irreducible] R0P.poseidonPermutation

def compress (p : Pair) : Prog DigestM31 :=
  .ask (block p.1 p.2) fun ans => .done (digestOf ans)

abbrev runP {X : Type} (p : Prog X) := eval R0P.poseidonPermutation p

theorem compress_spec (p : Pair) :
    (runP (compress p)).1.length = 1 ∧
    (runP (compress p)).2 = nodeCompress p.1 p.2 ∧ Seen (runP (compress p)).1 p :=
  ⟨rfl, rfl, List.mem_cons_self⟩

def ordered (v : DigestM31) (step : Bool × DigestM31) : Pair :=
  if step.1 then (step.2, v) else (v, step.2)

theorem ordered_spec (v : DigestM31) (step : Bool × DigestM31) :
    (runP (compress (ordered v step))).2 = merkleStep nodeCompress v step.1 step.2 := by
  rw [(compress_spec _).2.1, ordered, merkleStep]
  split <;> rfl

def pathProg (leaf : DigestM31) : (d : Nat) → (Fin d → Bool × DigestM31) → Prog DigestM31
  | 0, _ => .done leaf
  | d+1, path =>
    bind (pathProg leaf d (fun i => path i.castSucc)) fun prev =>
      compress (ordered prev (path ⟨d, Nat.lt_succ_self d⟩))

def Logs (a : Log) (ps : List Pair) := ∀ p ∈ ps, Seen a p

theorem path_spec (leaf : DigestM31) (d : Nat) (path : Fin d → Bool × DigestM31) :
    let v := runP (pathProg leaf d path)
    v.1.length = d ∧ v.2 = merklePathFold nodeCompress leaf d path ∧
      Logs v.1 (pathCompressPairs leaf d path) := by
  induction d with
  | zero => exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | succ d ih =>
    obtain ⟨cost, value, logged⟩ := ih (fun i => path i.castSucc)
    unfold runP at *
    rw [pathProg, eval_bind]
    dsimp only
    rw [value, List.length_append, merklePathFold, pathCompressPairs]
    refine ⟨by rw [cost, (compress_spec _).1], ordered_spec _ _, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | earlier
    · exact List.mem_append.mpr (.inr (compress_spec _).2.2)
    · exact List.mem_append.mpr (.inl (logged p earlier))

def witnessProg (w : SpendWitness) : Prog DigestM31 :=
  bind (compress (w.pair.firstCommitment, w.pair.secondCommitment)) fun _ =>
    pathProg (w.pair.selectedCommitment (w.path 0).1) 24 w.path

theorem witness_spec (pub : R0P.Public M31) (w : SpendWitness) (ok : SpendRelationCore pub w) :
    let v := runP (witnessProg w)
    v.1.length = 25 ∧ Logs v.1 ((w.pair.firstCommitment, w.pair.secondCommitment) ::
      pathCompressPairs (inputCommitment pub w) 24 w.path) := by
  have leaf : w.pair.selectedCommitment (w.path 0).1 = inputCommitment pub w := ok.2.1.commitment
  obtain ⟨cost, _, log⟩ := path_spec (inputCommitment pub w) 24 w.path
  unfold runP at *
  rw [witnessProg, leaf, eval_bind]
  dsimp only
  refine ⟨by rw [List.length_append, cost, (compress_spec _).1], ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | tail
  · exact List.mem_append.mpr (.inl (compress_spec _).2.2)
  · exact List.mem_append.mpr (.inr (log p tail))

#print axioms path_spec
#print axioms witness_spec
end AspisE2E.HarvestCache
