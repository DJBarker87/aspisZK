# Round 119 — constant verifier bound

Client pin aee17fea8c4c1a015fe04de70cef1a283be2519e. First fetched and merged origin/future-version (exit0, already up to date at 8e4c7acf165). Read root AGENTS.md completely, worktree instructions, Round55 thirteen-item list, and Round118 lead ruling in RR-LEAN-ROUND21.md. New files only except the explicitly requested master append.

The ONE deliverable compiles. Obligation9 is DONE at its conditional authored operational-model scope, per the Round118 ruling. Obligation4 stays DONE at its Round90 accepted scope. Sharpening to +1 is DEFERRED. Out of scope: obligations10–13; joins(2)/(3); the endpoint; Rust conformance. No emitted-source or Rust claim is made.

## What the proofs establish

AspisRR119VerifierCount.lean:15 verifier_subset bounds gated verifier occurrences by ALL verifier-origin reads. :24 verifier_reads identifies that count with originWork .verifier. :37 game_verifier_zero proves that no pre-verification game read is verifier-origin. :61 operational_verifier_bound proves both inequalities, for every oracle, including rejected and collision runs. :78 operational_count combines this with Round117 paid accounting to give gateCount ≤ Q_H+Q_S+1111. No gate/event/count premise or independent-chain premise is added.

The 1111 source is AspisCampaignAcceptedGlobalCollision.lean:58 onward (global kappa(Q+1111*k)); the actual lemma used is AspisR33.verifier_issued, also used by AspisRR33WorkLedger.experiment_work at :87. It bounds the SAME model HitMass.verifier's issued read log: 136 transcript + 975 terminal reads. We count issued reads, including cache hits, rather than only first reads.

AspisRR119AcceptedBound.lean:15 accepted_residual_bound substitutes this pointwise bound into Round117.accepted_residual_sum by lazyMean monotonicity and the constant-mean identity. It proves Pr[accepted reused AND off MissingLabelSHA2, Collision, DuplicateHonestLeaf, OutsideAt2, ReuseAt] ≤ (Q_H+Q_S+1111)*C(264*K,22)/C(262144,22) on exactly Round117.acceptedResidual. Event, carrier and gate are unchanged.

## Hypotheses and scope

The deterministic count has no security/probability hypotheses: arbitrary oracle, sample, code, adversary and decoder. operational_count retains the intended actual hashCalls ≤ Q_H budget and exact samplerReads = Q_S accounting. The top theorem retains Round117's ChronologicalProviderFixed, ConditionalTableLawFixed, SourceOpeningBudget, universal HonestRunsClassified, universal total first-read budget Q (for the unchanged charged Collision event), and universal selected-owner Round71.k ≤ K. The two universal paid/sampler budgets are the named operational accounting preconditions, needed to replace the expectation for every replay oracle. They do not assume the verifier bound or the desired probability conclusion. No unconditional K=1 claim. Client conformance and discharge of these operational/source premises remain open.

## Validation

Fresh focused X20 compilation of the count, then its dependent bound; no package-wide/manifest regression or Rust/Aeneas/SBF work. Existing unchanged Round116/117 dependency objects reused by reference. Each launch checked HOLD, used one FV_CAP_G=8 slot with MemoryHigh=6GiB, MemoryMax=8GiB, MemorySwapMax=0, lean -j1 -M7000 -DElab.async=false. Exact commands, source revisions/hashes, X20 LEAN_PATH, admission, exits, wall, peak RSS, swaps, and all axiom output are in RR-LEAN-ROUND119-RECEIPTS.json.

count-1 exit1, wall3.73s, RSS4425720KiB: final arithmetic had not unfolded local let T; corrected by dsimp only [T] at *. This was elaboration failure, not a counterexample or resource failure. count-2 exit0, wall3.77s, RSS4438116KiB; bound-1 exit0, wall4.62s, RSS4441332KiB. Swaps0 for all attempts. All six final axiom audits: [propext, Classical.choice, Quot.sound]; no external axioms. No unchanged replay.

## Full statements and proofs

The following is the exact compiled source, with all quantifiers, definitions and #print axioms commands; file:line references above refer to the Lean files under lean/refine/.

### AspisRR119VerifierCount

```lean
import AspisRR117Count
import AspisRR33WorkLedger

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round119
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Gate occurrences are a subset of the issued verifier reads, including cache hits. -/
theorem verifier_subset (xs : List Round72.QueryCut) :
    Round117.verifierCount xs ≤ (xs.filter (fun f => f.origin = .verifier)).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons f xs ih =>
    by_cases g : Round116.Gate (Round105.prefixOfCut f) <;>
      by_cases o : f.origin = .verifier <;>
        simp_all [Round117.verifierCount,List.filter] <;> omega

theorem verifier_reads {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    ((Round72.cuts H T log calls).filter (fun f => f.origin = .verifier)).length =
      originWork .verifier H T := by
  induction T generalizing log calls with
  | done o => rfl
  | ask origin a next ih =>
    simp only [Round72.cuts,originWork,mark,AspisRR.MarkedMass.work]
    by_cases eq : origin = .verifier <;>
      simp [List.filter,eq,choose,ih,Nat.add_comm,originWork] at *
  | visit x h c next ih => exact ih log (calls ++ [⟨x,h,c,(run H next).1⟩])

/-- No verifier-origin read is issued by the pre-verification game. -/
theorem game_verifier_zero {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    originWork .verifier H (VisitTrace.game sample code nc pc adv j xs hs q h) = 0 := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash a k ih =>
    simpa only [VisitTrace.game,originWork,mark,choose,reduceCtorEq,decide_false,
      AspisRR.MarkedMass.work,Bool.false_eq_true,ite_false,Nat.zero_add]
      using ih (H a) j xs hs (q+1) ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · simp only [VisitTrace.game,if_pos rel,invoke,originWork_seq,originWork_lift,
        reduceCtorEq,ite_false,Nat.zero_add,originWork_visit]
      apply ih
    · simp only [VisitTrace.game,if_neg rel]; apply ih
  | prove_h i k ih =>
    simp only [VisitTrace.game,invoke,originWork_seq,originWork_lift,
      reduceCtorEq,ite_false,Nat.zero_add,originWork_visit]
    apply ih

/-- The existing 1111 issued-read bound also bounds the unchanged prefix gate. -/
theorem operational_verifier_bound {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    Round117.verifierCount (Round72.cuts H T [] []) ≤
      ((Round72.cuts H T [] []).filter (fun f => f.origin = .verifier)).length ∧
    ((Round72.cuts H T [] []).filter (fun f => f.origin = .verifier)).length ≤ 1111 := by
  intro T
  refine ⟨verifier_subset _,?_⟩
  rw [verifier_reads]
  simp only [T,VisitTrace.experiment,originWork_seq,originWork_lift,
    ite_true,originWork_done,Nat.add_zero]
  rw [game_verifier_zero,Nat.zero_add]
  exact AspisR33.verifier_issued D _ H _ _

theorem operational_count {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (Q_H Q_S : Nat) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    Round117.gateCount (Round72.cuts H T [] []) ≤ Q_H + Q_S + 1111 := by
  intro T hb sb
  have paid := Round117.operational_paid_accounting H sample code nc pc adv D Q_H Q_S hb sb
  have bound := operational_verifier_bound H sample code nc pc adv D
  dsimp only [T] at *
  omega

#print axioms verifier_subset
#print axioms verifier_reads
#print axioms game_verifier_zero
#print axioms operational_verifier_bound
#print axioms operational_count
end AspisRR.Round119
end
```

SHA256 9b02fd65664f11f24458546e60aa117c1d80fb8cf5be7d2fbc467e7e8c558000

### AspisRR119AcceptedBound

```lean
import AspisRR117AcceptedSum
import AspisRR119VerifierCount

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round119
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

theorem accepted_residual_bound (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if Round117.acceptedResidual D iv Q T coins r.2 then (1 : ℚ) else 0) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) := by
  intro T honest budget hashBudget samplerTotal ownerBound
  have sumBound := Round117.accepted_residual_sum x0 iv n c Q K sample runs code
    provider law sourceBudget nc pc adv D coins honest budget ownerBound
  apply le_trans sumBound
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc
    _ ≤ lazyMean (Round104.materialize T) emptyTable
        (fun _ => ((Q_H + Q_S + 1111 : Nat) : ℚ)) := by
      apply OracleProgramLawExt.lazyMean_le_of_eval
      intro H
      rw [Round104.materialize_eval]
      exact_mod_cast operational_count (Round56.oracle (run H T)) sample code nc pc adv D
        Q_H Q_S (hashBudget _) (samplerTotal _)
    _ = _ := FS.lazyMean_const _ _ _

set_option pp.proofs false in
#print accepted_residual_bound
#print axioms accepted_residual_bound
end AspisRR.Round119
end
```

SHA256 1f97312cf545640aee7d031b458afeb015d9965be0b8cf785f686cf68f56678d

Status: target not yet established.

Round119 landing review: review_landing.py HEAD origin/future-version exit0, wall0.369s, reviewed 6c244c00dff against 4c35902fc0f. 2/2 exact-source clean X20 compiles; no successful committed-source sorryAx, unsound constructs, raised limits, missing hashes, co-author lines or out-of-lane changes. Only authorized master append is non-additive. Full receipt: RR-LEAN-ROUND119-LANDING.json. Latest future-version merged before review; incoming StateRaw/Pool fidelity/vault records do not change this proof dependency closure or X20 environment. Review was repeated solely to retain its previously missing output artifact after labeling the merge commit; no unchanged compile replay. Subsequent changes are records only. Obligation4 DONE at accepted scope, obligation9 DONE at conditional operational-model scope; +1 deferred. Obligations10–13, joins and endpoint remain open/out of scope. Status: target not yet established.
