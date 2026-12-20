import E2EPortHNightCanonicalPoolCoverage

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Std AspisX2 AspisRefine AspisRefine.Payment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- A direct verifier submission counts immediately. A Pool submission counts
its verifier only if preparation reaches the calling cut. Neither case tests
whether the ABI or enclosing Pool call returns a record. -/
def ShaCall.reachesVerifier {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) : ShaCall R → Prop
  | .direct _ _ => True
  | .terminal c =>
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)),
      let cut := Classical.choose (terminal_loaded_canonical_history c dc lc inputs loaded)
      ∃ a ix infos next,
        outcome (sharedDigest H) (prepareTrace32Reads c.inst c.pool c.accounts
          inputs c.rent c.runtime c.initial) = .ok a ∧ cut a = .call ix infos next

/-- The verifier suffix is empty if a terminal never invokes the verifier.
In particular a failing loader, a failing preparation and a stopped cut
are all covered, independently of the returned Pool result. -/
theorem canonical_no_reached_reads {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) (notReached : ¬ c.reachesVerifier dc lc H) :
    (eval H (c.canonicalProgram dc lc)).1.drop (c.poolHistory H).length = [] := by
  classical
  cases c with
  | direct ix infos => exact False.elim (notReached trivial)
  | terminal c =>
    change (eval H (c.canonicalProgram dc lc)).1.drop (c.poolHistory H).length = []
    unfold TerminalCall.canonicalProgram
    split
    next h =>
      let inputs := Classical.choose h
      let loaded := Classical.choose_spec h
      let prep := prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial
      let witness := terminal_loaded_canonical_history c dc lc inputs loaded
      let cut := Classical.choose witness
      let terminal := Classical.choose (Classical.choose_spec witness)
      change (eval H terminal).1.drop (c.poolHistory H).length = []
      have hist := ((Classical.choose_spec (Classical.choose_spec witness)).2.1 H).1
      change (eval H terminal).1 =
        (eval H (readBind (oracleProgram prep) (fun a => (cut a).reads dc lc))).1 at hist
      have pre := congrArg Prod.fst (oracleProgram_eval prep H)
      change (eval H (oracleProgram prep)).1 = c.preparation H inputs at pre
      have prepOut := congrArg Prod.snd (oracleProgram_eval prep H)
      change (eval H (oracleProgram prep)).2 = outcome (sharedDigest H) prep at prepOut
      rw [TerminalCall.poolHistory, loaded, hist, readBind_eval]
      change List.drop (c.preparation H inputs).length _ = []
      rw [← pre]
      rcases running : eval H (oracleProgram prep) with ⟨history, status⟩
      rw [running] at prepOut
      rcases AspisE2E.PoolCostF.result_trichotomy status with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
      · change List.drop history.length (history ++ (eval H ((cut a).reads dc lc)).1) = []
        rw [List.drop_left]
        cases chosen : cut a with
        | stop r => rfl
        | call ix infos next =>
          exact False.elim (notReached ⟨inputs, loaded, a, ix, infos, next, prepOut.symm, chosen⟩)
      · exact List.drop_length
      · exact List.drop_length
    next h =>
      exact List.drop_nil

/-- A returned record requires a reached verifier even if its SHA suffix is
empty. This implication is independent of the charge for nonempty histories. -/
theorem canonical_record_reached {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n i j : Nat) (state : S) (own : ShaHistory)
    (f : ShaFrame R)
    (atFrame : (eval H (canonicalShaCampaign dc lc select step n state own)).2[i]? = some f)
    (record : AspisRefine.Pool.Combined30.VerifierRecord Unit)
    (atRecord : f.returnedRecords[j]? = some record) :
    f.call.reachesVerifier dc lc H := by
  rcases f with ⟨call, answer, reads, calls⟩
  cases call with
  | direct ix infos => trivial
  | terminal c =>
    rcases AspisE2E.PoolCostF.result_trichotomy answer with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
    · obtain ⟨_, inputs, loaded, a', ix, infos, next, _, _, _, prep, cut, _⟩ :=
        (canonicalShaCampaign_pool_returned_at dc lc select step H n i j state own
          c a reads calls atFrame record).mp atRecord
      exact ⟨inputs, loaded, a', ix, infos, next, prep, cut⟩
    · change ([] : List (AspisRefine.Pool.Combined30.VerifierRecord Unit))[j]? = some record at atRecord
      simp at atRecord
    · change ([] : List (AspisRefine.Pool.Combined30.VerifierRecord Unit))[j]? = some record at atRecord
      simp at atRecord

#print axioms canonical_no_reached_reads
#print axioms canonical_record_reached

end AspisE2E.PortH.Night.Sha
