import AspisRR98ChainDecoder

/-! Off the existing collision event, every recorded producing-chain edge is
strictly before its consuming frame. This includes a guessed/cached query's
first definition; no forward-evaluation order is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round98
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired Round77
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

theorem predecessor_target (n : Nat) (a : Bytes) (s : State)
    (parsed : predecessor n a = some s) :
    ∃ j : Fin 5, BinRawByteCollisionTargets.pred j a = some s := by
  unfold predecessor at parsed
  split at parsed
  · exact ⟨2,by simpa only [BinRawByteCollisionTargets.pred_tail] using parsed⟩
  · exact ⟨4,by simpa only [BinRawByteCollisionTargets.pred_prefix] using parsed⟩

theorem pair_in_prefix (H : Bytes → State) (log pre tail : List (Bytes × State))
    (b : Bytes) (v : State) (whole : log = pre ++ (b,v)::tail)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (a : Bytes) (read : Read log a) (earlier : firstIdx a log < pre.length) : (a,H a) ∈ pre := by
  obtain ⟨s,atRead⟩ := Round95.firstIdx_read log a read
  have value := consistent _ (List.mem_of_getElem? atRead)
  have bound : firstIdx a log < pre.length := earlier
  have looked := congrArg (fun xs : List (Bytes × State) => xs[firstIdx a log]?) whole
  rw [List.getElem?_append_left bound] at looked
  rw [looked] at atRead
  simpa only [value] using List.mem_of_getElem? atRead

/-- All canonical producers lie in the strict pre-answer log, using the SAME
parsed-target event already charged by the experiment. -/
theorem recorded_prefix (H : Bytes → State) (iv : State) (Q : Nat)
    (log pre tail : List (Bytes × State)) (b : Bytes) (v : State)
    (whole : log = pre ++ (b,v)::tail)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (x : Public) (c : State) (p : Nat → Bytes) (n : Nat)
    (recorded : BuildRecorded H log x c p n)
    (target : ∃ j : Fin 5, BinRawByteCollisionTargets.pred j b = some (buildState H x c p n)) :
    BuildRecorded H pre x c p n := by
  have bRead : Read log b := List.mem_map.mpr ⟨(b,v),by rw [whole]; simp,rfl⟩
  have bBound : firstIdx b log ≤ pre.length :=
    Round95.firstIdx_le_at log b v pre.length (by rw [whole]; simp)
  have allBefore : ∀ (m : Nat), m ≤ n →
      BuildRecorded H log x c p m →
      ∀ (a : Bytes), Read log a →
      (∃ j : Fin 5, BinRawByteCollisionTargets.pred j a = some (buildState H x c p m)) →
      firstIdx a log ≤ pre.length → BuildRecorded H pre x c p m := by
    intro m
    induction m with
    | zero =>
      intro le rec a read ⟨j,hit⟩ cutoff av mem
      have last := rec _ (buildAddress_mem H x c p 0)
      have before := AllAddressCollisionTrace.parsed_target_after iv BinRawByteCollisionTargets.pred H log Q
        consistent budget noCollision j (buildAddress H x c p 0) a
        (List.mem_map.mpr ⟨_,last,rfl⟩) read
        (by simpa only [buildAddress_state H x c p _] using hit)
      have pref := pair_in_prefix H log pre tail b v whole consistent _
        (List.mem_map.mpr ⟨_,last,rfl⟩) (lt_of_lt_of_le before.2 cutoff)
      have eq := List.mem_singleton.mp mem
      subst av
      simpa only [buildAddress,buildState] using pref
    | succ m ih =>
      intro le rec a read ⟨j,hit⟩ cutoff av mem
      have last := rec _ (buildAddress_mem H x c p (m+1))
      have lastRead : Read log (buildAddress H x c p (m+1)) := List.mem_map.mpr ⟨_,last,rfl⟩
      have before := AllAddressCollisionTrace.parsed_target_after iv BinRawByteCollisionTargets.pred H log Q
        consistent budget noCollision j (buildAddress H x c p (m+1)) a lastRead read
        (by simpa only [buildAddress_state H x c p _] using hit)
      have strict := before.2
      have previous : BuildRecorded H pre x c p m :=
        ih (by omega) (recorded_previous H log x c p m rec) _ lastRead
          (predecessor_target (m+1) _ _ (predecessor_producing x c _ p (m+1) (by omega)))
          (by omega)
      rcases List.mem_append.mp mem with old | final
      · exact previous av old
      · have eq := List.mem_singleton.mp final
        subst av
        have pref := pair_in_prefix H log pre tail b v whole consistent _ lastRead (by omega)
        simpa only [buildAddress_state,buildAddress] using pref
  exact allBefore n (le_refl _) recorded b bRead target bBound

theorem prefix_injective (H : Bytes → State) (iv : State) (Q : Nat)
    (log pre : List (Bytes × State)) (sub : ∀ av ∈ pre, av ∈ log)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (log,())) :
    ∀ a b, (a,H a) ∈ pre → (b,H b) ∈ pre → H a = H b → a = b := by
  intro a b ha hb same
  exact (Round50.recorded_equal_or_collision iv Q H (log,()) consistent budget a b
    (sub _ ha) (sub _ hb) same).resolve_right noCollision

#print axioms predecessor_target
#print axioms pair_in_prefix
#print axioms recorded_prefix
#print axioms prefix_injective
end AspisRR.Round98
end
