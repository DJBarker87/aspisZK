import AspisRR51AuthenticationInstance

/-! First-definer audit. Ordinary prover queries are retained explicitly.
The diagnostic below is not a counterexample to accepted verifier soundness. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round52
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.UniformStateFirstHit
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1
attribute [local instance] Classical.propDecidable

/-- The first definer is the one classified by the node receipt, not the
current build's annotation. No earlier occurrence reads the same address. -/
theorem node_first_definer (x : Public) (os : List Occurrence) (q : NodeReceipt)
    (atReceipt : q.at os) :
    ∃ r, FirstAt (runPrefix x os).ledger (q.address x) r ∧
      origins (runPrefix x os) (q.address x) = some r.origin ∧
      (Owned q.owner r.origin ∨ Reuse q.owner r.origin ∨ Outside r.origin) := by
  obtain ⟨found,reported,casesFound,_⟩ := node_receipt_classification x os q atReceipt
  have origin : origins (runPrefix x os) (q.address x) = some found := reported
  obtain ⟨r,firstAt,same⟩ := (origin_first x os (q.address x) found).mp origin
  refine ⟨r,firstAt,?_,?_⟩
  · simpa [same] using origin
  · simpa [same] using casesFound

/-- Table presence also recovers this exact first read, independently of tags. -/
theorem table_first_definer (x : Public) (os : List Occurrence) (a : Bytes)
    (present : (runPrefix x os).history.table a ≠ none) :
    ∃ r, FirstAt (runPrefix x os).ledger a r ∧
      origins (runPrefix x os) a = some r.origin :=
  table_origin_first x os a present

/-- A single ordinary node query is legal even under the v2 tree predicate. -/
theorem ordinary_wellformed (x : Public) (h : History) (a b v : State) :
    Round49.WellFormedCommit x h (Round49.nodeOnly a b v) ∧
      Round50.WellFormedTree x h (Round49.nodeOnly a b v) := by
  refine ⟨(Round49.node_only_wellformed x h a b v).1,?_,?_,?_⟩
  · intro t l saved
    exact False.elim ((Round49.node_only_wellformed x h a b v).2.2 t l saved)
  · intro j id t level index le re left right answer pole commit origin hit
    cases j with
    | zero => simp [SRun.eventAt,Round49.nodeOnly] at hit
    | succ j => simp [SRun.eventAt,Round49.nodeOnly] at hit
  · intro done id t n rootEvent root hit
    cases done with
    | zero => simp [SRun.eventAt,Round49.nodeOnly] at hit
    | succ j => simp [SRun.eventAt,Round49.nodeOnly] at hit

/-- Six forbidden outputs cannot cover the 256^32 state space. -/
theorem safe_answer (iv : State) (address : Bytes) :
    ∃ v : State, v ≠ iv ∧ ∀ j : Fin 5,
      BinRawByteCollisionTargets.pred j address ≠ some v := by
  let s : Finset State := insert iv (Finset.univ.image fun j : Fin 5 =>
    (BinRawByteCollisionTargets.pred j address).getD iv)
  have small : s.card ≤ 6 := by
    have h := Finset.card_insert_le iv (Finset.univ.image fun j : Fin 5 =>
      (BinRawByteCollisionTargets.pred j address).getD iv)
    have h' := Finset.card_image_le (s := (Finset.univ : Finset (Fin 5)))
      (f := fun j => (BinRawByteCollisionTargets.pred j address).getD iv)
    simp only [Finset.card_univ, Fintype.card_fin] at h'
    dsimp [s]
    omega
  have existsMissing : ∃ v : State, v ∉ s := by
    by_contra! allPresent
    have sub : (Finset.univ : Finset State) ⊆ s := by
      intro v _; exact allPresent v
    have bound := Finset.card_le_card sub
    rw [Finset.card_univ,state_card] at bound
    have large : 6 < 256^32 := by norm_num
    omega
  obtain ⟨v,missing⟩ := existsMissing
  refine ⟨v,?_,?_⟩
  · intro eq; subst v; exact missing (Finset.mem_insert_self _ _)
  · intro j eq
    apply missing
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [eq]⟩

/-- Counterexample to an OWNED-NODE / OUTSIDE / COLLISION exhaustive
first-definer claim under the retained well-formedness predicates. The exact
unrestricted-byte collision event is false; no output-injectivity shortcut. -/
theorem ordinary_first_without_collision (x : Public) (iv a b : State) :
    ∃ v : State,
      let r := Round49.nodeOnly a b v
      let os := [Occurrence.call r]
      Round49.WellFormedCommit x Provenance.empty.history r ∧
      Round50.WellFormedTree x Provenance.empty.history r ∧
      (Round47.drawn x Provenance.empty.history
        (Round47.replay x Provenance.empty.history r)).roots = [v] ∧
      FirstAt (runPrefix x os).ledger (Fixed.nodeAddress a b)
        ⟨Fixed.nodeAddress a b,v,.ordinary 0 0⟩ ∧
      origins (runPrefix x os) (Fixed.nodeAddress a b) = some (.ordinary 0 0) ∧
      ¬ Outside (.ordinary 0 0) ∧
      (∀ k j id t level index, Origin.ordinary 0 0 ≠
        .ownedNode k j id t level index) ∧
      (∀ t l, ¬ Round49.Saved r t l) ∧
      ¬ BinCombinedMerkleCollision.Coll iv 1
        ((runPrefix x os).history.log, ()) := by
  obtain ⟨v,notIV,notPred⟩ := safe_answer iv (Fixed.nodeAddress a b)
  refine ⟨v,(ordinary_wellformed x Provenance.empty.history a b v).1,
    (ordinary_wellformed x Provenance.empty.history a b v).2,
    Round49.node_only_received x a b v,?_,?_,?_,?_,
    (Round49.node_only_wellformed x Provenance.empty.history a b v).2.2,?_⟩
  · exact ⟨[],[],rfl,rfl,by simp⟩
  · apply (origin_first x _ _ _).mpr
    exact ⟨_,⟨[],[],rfl,rfl,by simp⟩,rfl⟩
  · simp [Outside]
  · intro k j id t level index; simp
  · change ¬ FS.hitsBad
      (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 1)
      FS.emptyTable [(Fixed.nodeAddress a b,v)]
    simp only [FS.hitsBad,FS.emptyTable,true_and,or_false]
    rintro ⟨_,eq | old | parsed⟩
    · exact notIV eq
    · obtain ⟨_,impossible⟩ := old; cases impossible
    · obtain ⟨j,address,eq | impossible,hit⟩ := parsed
      · subst address; exact notPred j hit
      · exact impossible rfl

#print axioms node_first_definer
#print axioms table_first_definer
#print axioms ordinary_wellformed
#print axioms safe_answer
#print axioms ordinary_first_without_collision
end AspisRR.Round52
end
