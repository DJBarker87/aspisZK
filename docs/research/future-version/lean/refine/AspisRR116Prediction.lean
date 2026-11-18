import AspisRR116EarliestEligible

/-! An undetermined chain state used in an earlier squeeze predicts a fresh
producer answer. This uses the existing parsed-target arm of Coll. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round116
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open Round102
attribute [local instance] Classical.propDecidable

private theorem prefix_target (s : State) (tail : Bytes) :
    BinRawByteCollisionTargets.pred 4 (bytes s ++ tail) = some s := by
  rw [BinRawByteCollisionTargets.pred_prefix]
  apply BinRawByteCollisionTargets.prefix_of_take
  simp [bytes_length]

/-- A squeeze present in a prefix forces its full producing chain into that
same prefix, off Coll. No producer-order invariant is added. -/
theorem queried_determined (H : Bytes → State) (iv : State) (Q : Nat)
    (log pre tail : List (Bytes × State)) (b : Bytes) (answer : State)
    (whole : log = pre ++ (b,answer)::tail)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (a : Bytes) (i : Fin 8)
    (start : (a,H a) ∈ log)
    (steps : ∀ n, n < i.val →
      (Fixed.advanceInput (chainState H a n),chainState H a (n+1)) ∈ log)
    (queried : Read pre (Fixed.challengeInput (chainState H a i.val))) :
    Determined pre a i.val (chainState H a i.val) := by
  have read (av : Bytes × State) (mem : av ∈ log) : Read log av.1 :=
    List.mem_map.mpr ⟨av,mem,rfl⟩
  have descend : ∀ n, n ≤ i.val → ∀ frame,
      Read log frame →
      BinRawByteCollisionTargets.pred 4 frame = some (chainState H a n) →
      firstIdx frame log < pre.length →
      (a,H a) ∈ pre ∧ ∀ m, m < n →
        (Fixed.advanceInput (chainState H a m),chainState H a (m+1)) ∈ pre := by
    intro n
    induction n with
    | zero =>
      intro hn frame frameRead target cutoff
      have before := AllAddressCollisionTrace.parsed_target_after iv
        BinRawByteCollisionTargets.pred H log Q consistent budget noColl
        4 a frame (read _ start) frameRead target
      have strict := before.2
      exact ⟨Round98.pair_in_prefix H log pre tail b answer whole consistent a
        (read _ start) (by omega),fun m hm => by omega⟩
    | succ n ih =>
      intro hn frame frameRead target cutoff
      have hit := steps n (by omega)
      have before := AllAddressCollisionTrace.parsed_target_after iv
        BinRawByteCollisionTargets.pred H log Q consistent budget noColl
        4 (Fixed.advanceInput (chainState H a n)) frame (read _ hit) frameRead target
      have strict := before.2
      have cutoff' : firstIdx (Fixed.advanceInput (chainState H a n)) log < pre.length := by omega
      obtain ⟨base,prior⟩ := ih (by omega) _ (read _ hit)
        (prefix_target _ _) cutoff'
      refine ⟨base,?_⟩
      intro m hm
      by_cases eq : m = n
      · subst m
        exact Round98.pair_in_prefix H log pre tail b answer whole consistent _ (read _ hit) cutoff'
      · exact prior m (by omega)
  obtain ⟨av,mem,address⟩ := List.mem_map.mp queried
  have memFull : av ∈ log := by rw [whole]; exact List.mem_append_left _ mem
  have queryRead : Read log (Fixed.challengeInput (chainState H a i.val)) := by
    rw [← address]
    exact read _ memFull
  obtain ⟨j,atQuery⟩ := List.mem_iff_getElem?.mp mem
  have jBound := (List.getElem?_eq_some_iff.mp atQuery).1
  have atFull : log[j]? = some av := by
    rw [whole,List.getElem?_append_left jBound]
    exact atQuery
  have cutoff : firstIdx (Fixed.challengeInput (chainState H a i.val)) log < pre.length :=
    lt_of_le_of_lt (Round95.firstIdx_le_at log _ av.2 j (by
      simpa only [← address,Prod.mk.eta] using atFull)) jBound
  obtain ⟨base,prior⟩ := descend i.val (le_refl _) _ queryRead (prefix_target _ _) cutoff
  exact ⟨chainState H a,base,prior,rfl⟩

/-- All eight actual squeeze inputs are absent before an EarliestEligible
cut, including states not initially computable from the prefix. -/
theorem all_eight_fresh (H : Bytes → State) (iv : State) (Q : Nat)
    (log tail : List (Bytes × State)) (f : Round105.Prefix) (s : Round105.Selection)
    (answer : State) (whole : log = f.log ++ (f.address,answer)::tail)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (earliest : EarliestEligible f s)
    (receipt : ChainReceipt (Round113.selectedAbsorb f s)
      (fun i => chainState H (Round113.selectedAbsorb f s) i.val)
      (fun i => H (Fixed.challengeInput (chainState H (Round113.selectedAbsorb f s) i.val)))
      (log,())) :
    ∀ i : Fin 8, ∀ value,
      (Fixed.challengeInput (chainState H (Round113.selectedAbsorb f s) i.val),value) ∉ f.log := by
  intro i value hit
  have determined := queried_determined H iv Q log f.log tail f.address answer whole
    consistent budget noColl _ i receipt.1
    (fun n hn => receipt.2.1 ⟨n,by omega⟩)
    (List.mem_map.mpr ⟨_,hit,rfl⟩)
  exact earliest.2 i _ determined value hit

#print axioms queried_determined
#print axioms all_eight_fresh
end AspisRR.Round116
end
