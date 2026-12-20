import E2EPortHNightCanonicalIndex

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

private abbrev Prepared (R : Type) :=
  (core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
    nullifier.PlannedPairForestNullifierMarkerV1 × Option pair_forest.TerminalWithdrawalPlanV1 ×
    Option pair_forest.TerminalWithdrawalPlanV1 × Option Usize)
    solana_program_error.ProgramError × R) × List (Entry32 R)

private abbrev Verified (R : Type) :=
  (core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError × R × Unit) ×
    List (Entry32 R)

private def inertVerifierSpec : TerminalSpec :=
  ⟨⟨fun _ _ _ => .div⟩, fun v _ => .ok v⟩

/-- Choose the translated verification cut after preparation, before
reading any verifier digest. The same choice works in every world. -/
theorem verifyPrepared_canonical_cut {R : Type} (dc : DataCells) (lc : LamportCells)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (slot : U64) (v : Unit) (prepared : Prepared R) :
    ∃ cut : VerifierCut (Verified R),
      (∀ H, cut.run (oracleSpec dc lc H).vr =
        verifyPrepared dc lc pool accounts inputs slot v prepared H) ∧
      (∀ ix infos next H answer out, cut = .call ix infos next →
        verifyPrepared dc lc pool accounts inputs slot v prepared H = .ok (answer, out) →
          ∃ ret owned clock,
            out = prepared.2 ++ [.verifier (.invoke_for_return_data () () ix infos ret)] ∧
            out[prepared.2.length]? = some (.verifier (.invoke_for_return_data () () ix infos ret)) ∧
            paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
            observedReply ix.program_id (eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)).2 =
              .ok (ret, ())) ∧
      ∀ r H answer out, cut = .stop r →
        verifyPrepared dc lc pool accounts inputs slot v prepared H = .ok (answer, out) →
        out = prepared.2 := by
  unfold verifyPrepared
  split
  · rename_i err _
    refine ⟨.stop (.ok ((.Err err, prepared.1.2, v), prepared.2)),
      fun _ => rfl, by intros; contradiction, ?_⟩
    intro r H answer out atCut run
    exact (congrArg Prod.snd (Result.ok_injective run)).symm
  · rename_i layout _ _ _ _ _
    obtain ⟨head, hHead⟩ :=
      verifyTrace32_cut inertVerifierSpec pool accounts inputs layout slot v prepared.2
    let finish : ((core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError ×
        Unit) × List (Entry32 R)) → Result (Verified R) :=
      fun ((answer, vOut), log) => .ok ((answer, prepared.1.2, vOut), log)
    have realize (H : Oracle) :
        head.run (oracleSpec dc lc H).vr =
          verifyTrace32S (oracleSpec dc lc H) pool accounts inputs layout slot v prepared.2 :=
      hHead (oracleSpec dc lc H).vr
    cases head with
    | stop r =>
      refine ⟨.stop (r >>= finish), ?_, by intros; contradiction, ?_⟩
      · intro H
        change _ = (_ >>= finish)
        rw [← realize H]
        rfl
      · intro _ H answer out _ run
        change (_ >>= finish) = _ at run
        rw [← realize H] at run
        change (r >>= finish) = _ at run
        obtain ⟨⟨⟨verdict, after⟩, log⟩, headRun, final⟩ :=
          AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
        have eq : log = out := congrArg Prod.snd (Result.ok_injective final)
        subst log
        exact verifyTrace32_cut_stop_log inertVerifierSpec pool accounts inputs layout slot v after
          prepared.2 out verdict (fun vr => (hHead vr).symm.trans headRun)
    | call i a k =>
      refine ⟨.call i a (fun reply => k reply >>= finish), ?_, ?_, by intros; contradiction⟩
      · intro H
        change _ = (_ >>= finish)
        rw [← realize H]
        simp only [VerifierCut.run, bind_tc_eq, Aeneas.Std.bind_assoc]
      · intro ix infos next H answer out atCut run
        cases atCut
        obtain ⟨⟨⟨verdict, after⟩, log⟩, verified, final⟩ :=
          AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
        have eq : log = out := congrArg Prod.snd (Result.ok_injective final)
        subst log
        exact verifyTrace32_cut_call_indexed dc lc H pool accounts inputs layout slot v after
          prepared.2 out verdict i a k hHead verified

/-- Execute preparation's actual SHA prefix, then use the canonical Stage2
program at the reached cut. The suffix equality is an equality of ordered
query and answer pairs. In a returned calling branch the same arguments
and ABI reply are present at the prepared log's boundary. -/
theorem prepareVerify_canonical_history {R : Type} (dc : DataCells) (lc : LamportCells)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R) (v : Unit) (initial : List (Entry32 R)) :
    let prep := prepareTrace32Reads inst pool accounts inputs rent runtime initial
    ∃ select : Prepared R → VerifierCut (Verified R),
      let program := readBind (oracleProgram prep) (fun a => (select a).reads dc lc)
      Realizes program 1587 (fun H => do
        let a ← outcome (sharedDigest H) prep
        verifyPrepared dc lc pool accounts inputs slot v a H) ∧
      ∀ H : Oracle,
        let prefixReads := (eval H (oracleProgram prep)).1
        prefixReads.length ≤ 2 ∧
        match (outcome (sharedDigest H) prep).match with
        | .ok prepared =>
          (eval H program).1 = prefixReads ++ (eval H ((select prepared).reads dc lc)).1 ∧
          match select prepared with
          | .stop _ => (eval H ((select prepared).reads dc lc)).1 = []
          | .call ix infos _ =>
            ∀ answer out, (eval H program).2 = .ok (answer, out) →
              ∃ ret owned clock,
                out[prepared.2.length]? = some (.verifier (.invoke_for_return_data () () ix infos ret)) ∧
                paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
                let stage := eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)
                (eval H program).1.drop prefixReads.length = stage.1 ∧
                observedReply ix.program_id stage.2 = .ok (ret, ())
        | _ => (eval H program).1 = prefixReads := by
  intro prep
  let cuts := verifyPrepared_canonical_cut (R := R) dc lc pool accounts inputs slot v
  let select := fun a => Classical.choose (cuts a)
  let tail := fun a => (select a).reads dc lc
  have poolBound H : (eval H (oracleProgram prep)).1.length ≤ 2 := by
    rw [oracleProgram_eval, List.length_map]
    exact prepareTrace32Reads_count _ _ _ _ _ _ _ _
  have head : Realizes (oracleProgram prep) 2 (fun H => outcome (sharedDigest H) prep) :=
    fun H => ⟨congrArg Prod.snd (oracleProgram_eval prep H), poolBound H⟩
  have tailRun a : Realizes (tail a) 1585 (verifyPrepared dc lc pool accounts inputs slot v a) := by
    intro H
    obtain ⟨value, bound, _⟩ := (select a).reads_exact dc lc H
    exact ⟨value.trans ((Classical.choose_spec (cuts a)).1 H), bound⟩
  refine ⟨select, realizes_bind head tailRun, ?_⟩
  intro H
  dsimp only
  refine ⟨poolBound H, ?_⟩
  have preparation := (head H).1
  rw [readBind_eval]
  rcases hp : eval H (oracleProgram prep) with ⟨before, status⟩
  rw [hp] at preparation
  change status = outcome (sharedDigest H) prep at preparation
  rw [← preparation]
  rcases AspisE2E.PoolCostF.result_trichotomy status with ⟨prepared, rfl⟩ | ⟨err, rfl⟩ | rfl
  · change (before ++ (eval H (tail prepared)).1 = before ++ (eval H (tail prepared)).1) ∧ _
    refine ⟨rfl, ?_⟩
    have reads := ((select prepared).reads_exact dc lc H).2.2
    have occurred := (Classical.choose_spec (cuts prepared)).2.1
    cases hc : select prepared with
    | stop r =>
      rw [hc] at reads
      exact reads
    | call ix infos next =>
      intro answer out h
      change (eval H (tail prepared)).2 = _ at h
      obtain ⟨ret, owned, clock, _, indexed, snapshot, reply⟩ :=
        occurred ix infos next H answer out hc ((tailRun prepared H).1.symm.trans h)
      rw [hc] at reads
      refine ⟨ret, owned, clock, indexed, snapshot, ?_, reply⟩
      change (before ++ (eval H (tail prepared)).1).drop before.length = _
      rw [List.drop_left]
      dsimp only [tail]
      rw [hc, reads]
      have stageReads := (canonicalReplyReads_exact dc lc ix infos H).2.2
      rw [snapshot] at stageReads
      exact stageReads
  · rfl
  · rfl

#print axioms verifyPrepared_canonical_cut
#print axioms prepareVerify_canonical_history

end AspisE2E.PortH.Night.Sha
