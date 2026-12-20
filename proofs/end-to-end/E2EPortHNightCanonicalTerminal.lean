import E2EPortHNightCanonicalPrepare
import E2EPortHNightTerminalSplit

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

private abbrev PrepResult (R : Type) :=
  (core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
    nullifier.PlannedPairForestNullifierMarkerV1 × Option pair_forest.TerminalWithdrawalPlanV1 ×
    Option pair_forest.TerminalWithdrawalPlanV1 × Option Usize)
    solana_program_error.ProgramError × R) × List (Entry32 R)

private abbrev VerifyResult (R : Type) :=
  (core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError × R × Unit) ×
    List (Entry32 R)

private theorem terminal_post {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    ∃ post : PrepResult R → VerifyResult R → Result (TerminalAnswer R), ∀ H,
      c.run dc lc H = (do
        let prepared ← outcome (sharedDigest H)
          (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial)
        let verified ← verifyPrepared dc lc c.pool c.accounts inputs c.slot c.host prepared H
        post prepared verified) := by
  simp only [TerminalCall.run, terminalWithDigest, loaded, bind_ok]
  refine ⟨?_, ?_⟩
  swap
  · intro H
    apply congrArg (Aeneas.Std.bind _)
    funext prep
    apply congrArg (Aeneas.Std.bind _)
    funext verified
    have srd : (oracleSpec dc lc H).srd = (fun v _ => .ok v) := rfl
    rw [srd]

private theorem readBind_post_history {A B : Type} (p : ReadProgram A) (post : A → Result B)
    (H : Oracle) :
    (eval H (readBind p (fun r => .done (post r)))).1 = (eval H p).1 := by
  rw [readBind_eval]
  rcases eval H p with ⟨before, r⟩
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨r, rfl⟩ | ⟨err, rfl⟩ | rfl
  · exact List.append_nil before
  · rfl
  · rfl

/-- The exact returned projection of a selected cut. The call's raw
entry is preserved at the preparation boundary, even after Pool errors. -/
def ReturnedCutLog {R A : Type} (H : Oracle) (dc : DataCells) (lc : LamportCells)
    (initial before out : List (Entry32 R)) (cut : VerifierCut A) : Prop :=
  match cut with
  | .stop _ => verifierRecords (out.drop initial.length) = []
  | .call ix infos _ =>
    ∃ ret owned clock,
      out[before.length]? = some (.verifier (.invoke_for_return_data () () ix infos ret)) ∧
      verifierRecords (out.drop initial.length) = [.invoke_for_return_data () () ix infos ret] ∧
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
      observedReply ix.program_id (eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)).2 =
        .ok (ret, ())

private theorem drop_prepared_call {R : Type} {initial before out : List (Entry32 R)}
    (call : VerifierRecord Unit) (head : NoVerifierAppend initial before)
    (tail : NoVerifierAppend (before ++ [.verifier call]) out) :
    verifierRecords (out.drop initial.length) = [call] := by
  obtain ⟨pre, rfl, hp⟩ := head
  obtain ⟨post, rfl, ht⟩ := tail
  simp only [List.append_assoc, List.drop_left]
  unfold verifierRecords at hp ht ⊢
  rw [List.filterMap_append, hp, List.filterMap_append, ht]
  rfl

/-- Run the same reached verifier program before settlement. The native
settlement, write and return suffix retains the preparation and canonical
verifier requests even when the translated suffix returns an outer error. -/
theorem terminal_loaded_canonical_history {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    let prep := prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial
    ∃ select : PrepResult R → VerifierCut (VerifyResult R),
      ∃ terminal : ReadProgram (TerminalAnswer R),
        Realizes terminal 1587 (c.run dc lc) ∧
        (∀ H,
          (eval H terminal).1 =
          (eval H (readBind (oracleProgram prep) (fun a => (select a).reads dc lc))).1 ∧
          (∀ a ix infos next owned clock,
            outcome (sharedDigest H) prep = .ok a →
            select a = .call ix infos next →
            paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) →
            (eval H terminal).1.drop (c.preparation H inputs).length =
              (eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)).1)) ∧
        ∀ H result out, (eval H terminal).2 = .ok (result, out) →
          ∃ a : PrepResult R, outcome (sharedDigest H) prep = .ok a ∧
            ReturnedCutLog H dc lc c.initial a.2 out (select a) := by
  intro prep
  obtain ⟨post, composed⟩ := terminal_post c dc lc inputs loaded
  let cuts := verifyPrepared_canonical_cut (R := R) dc lc c.pool c.accounts inputs c.slot c.host
  let select := fun a => Classical.choose (cuts a)
  let k := fun a => (select a).reads dc lc
  let tail := fun a => readBind (k a) (fun r => .done (post a r))
  have verify a : Realizes (k a) 1585 (verifyPrepared dc lc c.pool c.accounts inputs c.slot c.host a) := by
    intro H
    obtain ⟨value, bound, _⟩ := (select a).reads_exact dc lc H
    exact ⟨value.trans ((Classical.choose_spec (cuts a)).1 H), bound⟩
  have finish a : Realizes (tail a) (1585 + 0) (fun H => do
      let r ← verifyPrepared dc lc c.pool c.accounts inputs c.slot c.host a H
      post a r) :=
    realizes_bind (verify a) (fun _ _ => ⟨rfl, Nat.zero_le _⟩)
  have head : Realizes (oracleProgram prep) 2 (fun H => outcome (sharedDigest H) prep) := by
    intro H
    rw [oracleProgram_eval, List.length_map]
    exact ⟨rfl, prepareTrace32Reads_count _ _ _ _ _ _ _ _⟩
  have run : Realizes (readBind (oracleProgram prep) tail) (2 + (1585 + 0)) _ :=
    realizes_bind head finish
  have resultEq (H : Oracle) :
      (eval H (readBind (oracleProgram prep) tail)).2 = c.run dc lc H :=
    (run H).1.trans (composed H).symm
  refine ⟨select, readBind (oracleProgram prep) tail,
    fun H => ⟨resultEq H, (run H).2⟩, (fun H => ?_), ?_⟩
  · have before := (head H).1
    have preHistory : (eval H (oracleProgram prep)).1 = c.preparation H inputs :=
      congrArg Prod.fst (oracleProgram_eval prep H)
    rw [readBind_eval, readBind_eval]
    rcases hp : eval H (oracleProgram prep) with ⟨prefixReads, status⟩
    rw [hp] at before preHistory
    change status = outcome (sharedDigest H) prep at before
    rcases AspisE2E.PoolCostF.result_trichotomy status with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
    · have history := readBind_post_history (k a) (post a) H
      refine ⟨congrArg (prefixReads ++ ·) history, ?_⟩
      intro prepared ix infos next owned clock hReady hCall snapshot
      have eq := Result.ok_injective (before.trans hReady)
      subst prepared
      change (prefixReads ++ (eval H (tail a)).1).drop (c.preparation H inputs).length = _
      rw [← preHistory, List.drop_left, history]
      change (eval H ((select a).reads dc lc)).1 = _
      rw [hCall]
      have suffix := ((VerifierCut.call ix infos next).reads_exact dc lc H).2.2
      rw [suffix]
      have exactStage := (canonicalReplyReads_exact dc lc ix infos H).2.2
      rw [snapshot] at exactStage
      exact exactStage
    · exact ⟨rfl, fun _ _ _ _ _ _ h _ _ =>
        False.elim (QueryForm.fail_ne_ok _ _ (before.trans h))⟩
    · exact ⟨rfl, fun _ _ _ _ _ _ h _ _ =>
        False.elim (QueryForm.div_ne_ok _ (before.trans h))⟩

  · intro H result out returned
    obtain ⟨a, verified, ready, checked, pre, post⟩ :=
      terminalWithDigest_loaded_returns dc lc H c.inst c.pool c.accounts c.data inputs
        c.slot c.rent c.runtime c.host c.initial out result loaded ((resultEq H).symm.trans returned)
    refine ⟨a, ready, ?_⟩
    have cutSpec := (Classical.choose_spec (cuts a)).2
    rcases verified with ⟨answer, log⟩
    cases atCut : select a with
    | stop r =>
      have eq := cutSpec.2 r H answer log atCut checked
      rw [eq] at post
      obtain ⟨suffix, rfl, clean⟩ := pre.trans post
      exact by
        rw [ReturnedCutLog, List.drop_left]
        exact clean
    | call ix infos next =>
      obtain ⟨ret, owned, clock, eq, _, snapshot, reply⟩ :=
        cutSpec.1 ix infos next H answer log atCut checked
      rw [eq] at post
      exact ⟨ret, owned, clock, (verifier_at_append _ pre post).1,
        drop_prepared_call _ pre post, snapshot, reply⟩

#print axioms terminal_loaded_canonical_history

end AspisE2E.PortH.Night.Sha
