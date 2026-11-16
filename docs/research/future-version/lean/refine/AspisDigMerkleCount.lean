import AspisDigCallCount
import OraclePortFrozenOrderBounds

/-! Request counts for the unchanged merged Merkle MODEL, including rejection.
These count hashes, not stored siblings. No emitted traversal is identified. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CallCount
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortFrozenOrder

def frontierSize : Option (Live × Bytes) → Nat
  | none => 0
  | some (live,_) => live.length

/-- One parent digest per fuel cell; the next frontier also has at most fuel
entries. A missing sibling rejects before the corresponding digest. -/
theorem merkle_level_count (H : Oracle) (fuel : Nat) (live : Live) (nodes : Bytes) :
    count H (runLevel fuel live nodes) ≤ fuel ∧
    frontierSize (eval H (runLevel fuel live nodes)).2 ≤ fuel := by
  induction fuel generalizing live nodes with
  | zero => simp [runLevel, count, eval, frontierSize]
  | succ fuel ih =>
    have step (cs : BinMerkle32Path.Children) (rest : Live) (ns : Bytes) (i : Nat) :
        let p : Program Bytes State (Option (Live × Bytes)) :=
          .ask (BinMerkle32Path.nodeInput cs) fun d =>
            bind (runLevel fuel rest ns) fun out =>
              .done (out.map fun x => ((i/2,d)::x.1,x.2))
        count H p ≤ fuel+1 ∧ frontierSize (eval H p).2 ≤ fuel+1 := by
      dsimp only
      have bound := ih rest ns
      simp only [count, eval, eval_bind, List.length_cons, List.length_append,
        List.length_nil, Nat.add_zero]
      cases out : (eval H (runLevel fuel rest ns)).2 with
      | none =>
        simp only [out, Option.map_none, frontierSize] at *
        dsimp only [count] at bound
        constructor <;> omega
      | some pair =>
        rcases pair with ⟨next,remaining⟩
        simp only [out, Option.map_some, frontierSize, List.length_cons] at *
        dsimp only [count] at bound
        constructor <;> omega
    cases live with
    | nil => simp [runLevel, count, eval, frontierSize]
    | cons item rest =>
      rcases item with ⟨i,v⟩
      cases rest with
      | nil =>
        simp only [runLevel, Bool.false_eq_true, ↓reduceIte]
        split
        · simp [count, eval, frontierSize]
        · exact step _ _ _ _
      | cons item tail =>
        rcases item with ⟨j,w⟩
        simp only [runLevel]
        split
        · exact step _ _ _ _
        · split
          · simp [count, eval, frontierSize]
          · exact step _ _ _ _

theorem merkle_levels_count (H : Oracle) (height : Nat) (live : Live) (nodes : Bytes) :
    count H (runLevels height live nodes) ≤ height * live.length := by
  induction height generalizing live nodes with
  | zero => simp [runLevels, count, eval]
  | succ height ih =>
    have first := merkle_level_count H live.length live nodes
    simp only [runLevels, count_bind]
    cases out : (eval H (runLevel live.length live nodes)).2 with
    | none =>
      simp only [count, eval, List.length_nil, Nat.add_zero] at *
      have mult := Nat.mul_le_mul_right live.length (Nat.succ_le_succ (Nat.zero_le height))
      have mult' : live.length ≤ (height+1)*live.length := by simpa only [Nat.one_mul] using mult
      exact first.1.trans mult'
    | some pair =>
      rcases pair with ⟨next,remaining⟩
      have nextBound := ih next remaining
      have size : next.length ≤ live.length := by
        simpa only [out, frontierSize] using first.2
      have mult := Nat.mul_le_mul_left height size
      calc
        count H (runLevel live.length live nodes) + count H (runLevels height next remaining)
            ≤ live.length + height * live.length := Nat.add_le_add first.1 (nextBound.trans mult)
        _ = (height+1)*live.length := by simp [Nat.add_mul, Nat.add_comm]

/-- Exact campaign-facing model interface: all Parsed values and all queries,
without acceptance, parse, canonicality or sufficient-node hypotheses. -/
theorem MerkleFact_nodeCount (H : Oracle) (p : OraclePortCompactDraft.Parsed)
    (q : Fin 22 → Fin 262144) :
    count H (AspisOneTx.verifyMergedAll p q) ≤ 1254 := by
  have inPlace (n : Nat) (root : State) (live : Live) (nodes : Bytes) :
      count H (AspisOneTx.verifyInPlaceB n root live nodes) ≤ 18 * live.length := by
    unfold AspisOneTx.verifyInPlaceB
    split
    · simpa only [count, eval_bind, eval, List.append_nil] using merkle_levels_count H 18 live nodes
    · simp [count, eval]
  have tail (cap start : Nat) (kind : Nat) (live : Live) :
      count H (AspisOneTx.tailB 22 cap start p kind live) ≤ 396 := by
    unfold AspisOneTx.tailB
    dsimp only
    split
    · rename_i wf
      have size : live.length ≤ 22 := by
        simpa only [List.length_map] using wf.2.1
      split
      · exact (inPlace _ _ _ _).trans (by omega)
      · simp [count, eval]
    · simp [count, eval]
  have tree (kind : Nat) : count H (AspisOneTx.verifyMerged p q kind) ≤ 418 := by
    have leaves := leaves_bound H p q kind (AspisOneTx.sortedAll q kind) []
    have size : (AspisOneTx.sortedAll q kind).length = 22 := by
      simp only [AspisOneTx.sortedAll, List.length_mergeSort, List.length_range]
    simp only [AspisOneTx.verifyMerged, AspisOneTx.slotB, count_bind]
    cases out : (eval H (hashLeaves p q kind (AspisOneTx.sortedAll q kind) [])).2 with
    | none =>
      simp only [count, eval, List.length_nil, Nat.add_zero]
      omega
    | some live =>
      have last := tail (AspisOneTx.mergedCapacity kind) (AspisOneTx.mergedStart kind) kind live
      dsimp only [count] at *
      omega
  have short (ps : List (Program Bytes State Bool))
      (hp : ∀ v ∈ ps, count H v ≤ 418) :
      count H (OraclePortShortCircuit.short ps) ≤ 418 * ps.length := by
    induction ps with
    | nil => simp [OraclePortShortCircuit.short, count, eval]
    | cons v rest ih =>
      have first := hp v (List.mem_cons_self)
      have last := ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))
      simp only [OraclePortShortCircuit.short, count_bind, List.length_cons]
      cases (eval H v).2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, count, eval, List.length_nil, Nat.add_zero] at * <;> omega
  have result := short (AspisOneTx.mergedPrograms p q) (by
    intro v hv
    simp only [AspisOneTx.mergedPrograms, List.mem_map] at hv
    obtain ⟨kind,_,rfl⟩ := hv
    exact tree kind)
  simpa only [AspisOneTx.verifyMergedAll, AspisOneTx.mergedPrograms, List.length_map,
    List.length_cons, List.length_nil] using result

/-- Input-only conservative charge for the model schedule plus merged trees.
The arbitrary carrier can include account images and other entry context. -/
def submissionCharge {Input : Type} (_ : Input) : Nat := 1390

theorem schedule_merkle_count {Input : Type} (input : Input) (H : Oracle)
    (pr : AspisR33.ProtocolR33) (stored : Bytes) (pf : LiteralByteProtocol.Proof)
    (P : LiteralTranscript.Prefix) (p : OraclePortCompactDraft.Parsed)
    (queries : LiteralTranscript.Prefix → Fin 22 → Fin 262144) :
    count H (bind (Operations.run pr stored pf 40 0 P)
      (fun Q => AspisOneTx.verifyMergedAll p (queries Q))) ≤ submissionCharge input := by
  rw [count_bind]
  have first := schedule40_count H pr stored pf P
  have last := MerkleFact_nodeCount H p (queries (eval H (Operations.run pr stored pf 40 0 P)).2)
  dsimp only [submissionCharge]
  omega

theorem campaign_charge {Input : Type} (inputs : List Input) :
    (inputs.map submissionCharge).sum = 1390 * inputs.length := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    simp only [List.map_cons, List.sum_cons, submissionCharge, List.length_cons, ih]
    omega

#print axioms merkle_level_count
#print axioms merkle_levels_count
#print axioms MerkleFact_nodeCount
#print axioms schedule_merkle_count
#print axioms campaign_charge
end AspisRefine.CallCount
