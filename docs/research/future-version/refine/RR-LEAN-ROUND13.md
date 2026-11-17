# RR-LEAN Round 13 — per-domain KS prerequisites (partial)

Status: target not yet established. The mixed A/S model failure bound and its
Rust transport are NOT proved. The Q_H >= Q_P*c condition is retained.
No landed file, Rust, emitted Lean, Aeneas library, existing KS endpoint, or
existing RR numerical row was changed. Three new AspisRRKSDomain* modules only.

## Baseline and environment

Merged origin/future-version first: merge e29fa2481eae09a5490aa3b3913dfedfa0df5661,
parents f76b994ce3b58f6f4dad4f9a44fff2957e72a986 and
b8fe1a41083cfb4f51c378a6eab689104f0ca009. Origin advanced during the run;
review_landing checks the trial merge against the ref current at review time.
The OLD environment was used: rr overlay, corrected bind objects, env objects,
x6 objects, OLD pinned AspisX1 emission, Aeneas and Mathlib. No privacy object
path was injected. check_env.sh checked all four pinned source hashes before
compilation. RR-LEAN-ROUND13-ENV.json records this check and the shared path.
Each compile receipt prints its complete LEAN_PATH, source hash and command.
Every launch checked HOLD and used fv_slot.sh with an 8 GiB maximum, 6 GiB high,
MemorySwapMax=0; lean -j1 -M7000 -DElab.async=false. One RR scope at a time.
No package-wide, full-manifest, arithmetic, Rust, or Aeneas replay was run.
Unchanged imported objects were reused by reference; lane footprint is 7.9 MiB.

## Exact charge sites and intended split

* AspisRowCharge.lean:450 `charge` and :457
  `adaptive_decoded_classifier_le_charge` bound a decoded start by its row cap.
  They do not distinguish A from S and do not know the final statement.
* AspisRowStarts.lean:73 `capMax`, :124 `wt_le_capMax` replace that row cap
  by one maximum. AspisRowStarts40.lean:46 `charge40_le_capMax` extends this
  to all 40 rows; :241 `verifier_weight40` retains the verifier allowance.
* AspisWeightedFirstRead.lean:278 `decoderFirstWeight_le_count_mul` applies
  this maximum per fresh decoded query. AspisChargedWeight40.lean:27
  `charged_weight40` uses starts_le_queries and the ENTIRE P trace length.
* AspisChargedHitMass40.lean:24 `restricted_union_bound_weighted40` feeds
  this into the causal weighted first-read bound. This is the probability
  step that must be replaced, rather than merely substituting Q_H for Q.
* R1 predecessor BinHonestQueryBudget.lean:113 `recorded_starts` charges
  all P queries plus 34 verifier starts. Its sampler/verifier lemmas refine
  to AspisRowStarts33/40; it has no S-origin or final-domain interface.

Put Q_S = Q_P*c, counting ALL simulator reads, including rejected work and
materialization. The proposed RHS is

    kappa(Q_H + Q_S + 1111)
      + Q_H*capMax + verifierCharge40 + 2^(-126) + 2^(-454).

All A queries pay capMax. An S-origin contribution relevant to the final
adaptive statement must be covered by the total-log collision event, not
charged unconditionally in Q_H*capMax. verifierCharge40 and 1111 are unchanged.
`split_charge_le` proves arithmetic for an explicitly gated ledger only;
it is NOT a theorem identifying that ledger with the existing prefix-hit mass.

## Established claims and hypotheses

All claims below are model or deterministic ledger theorems. None is a
source refinement or the mixed A/S security theorem. Full statements and
supporting definitions are reproduced below; line references are to the
new files in lean/refine.

* selected_collision_sub_event: consistent bounded-log states selected
  AFTER the final output, with distinct read origins and equal outputs,
  imply the existing BinCombinedMerkleCollision event. Hypotheses are only
  trace consistency, total first-read budget, and the concrete collision
  witness. The witness is an event antecedent, not an assumed security bound.
* selected_collision_mass: for arbitrary post-run selectors, that event's
  mass is at most kappa(Q_H+Q_S+1111). Its sole hypothesis is the named total
  first-read budget; eval consistency is proved by FS.eval_consistent.
* selected_input_sub_event: an S input-state prefix equal to a selected
  final-transcript read output, where that origin was not read before S's
  query, implies the same collision event. Hypotheses: consistency, budget,
  and the exact byte/chronology event witness.
* selected_conflict_mass: the union of distinct-origin output merging AND
  input-state chronology violations costs ONE kappa term, not two. Sole
  hypothesis: total first-read budget. Selectors are arbitrary functions of
  the completed run, including its final statement; no domain is fixed early.
* split_charge_le: unconditional arithmetic for the explicit gated ledger.
  No hypotheses. Parameters C,T,U,adv,sim are unconstrained; this theorem
  does not assert actual S hits are gated by C.
* domainRHS_empty: exact RHS equality at Q_S=0, with no hypotheses. Any
  bound with this RHS therefore implies the original RHS by rewriting.
* failure_bound_empty_S: actual original failureMass plus query-scan bound
  at domainRHS Q 0. Sole hypothesis: every oracle evaluation of P makes at
  most Q queries, the same hq as the original model theorem. This reuses
  failure_bound40P_model; it does not prove the mixed case.

The private trace_weight_le_length helper is unconditional, using the
existing cap maximum and starts_le_queries. There are no new contract,
security, domain-separation, hit-localization or simulator hypotheses.
All final printed axiom sets are [propext, Classical.choice, Quot.sound].
No emitted external axiom is used by these model statements.

## Remaining proof and event interface

The missing theorem must localize a hit relevant to the FINAL transcript:
on a collision-free combined run, it starts either at an A-origin read or
at a verifier-origin read, not an S-origin read for a different queried
statement. The existing prefixHit event unions over decoded starts in ALL
of P; it includes unrelated S-domain classifier hits. It cannot simply be
replaced by the gated ledger. WeightedReadsBound charges causally before
an answer; testing membership in a final domain there would be noncausal.
A new origin-restricted hit union bound must replay through the COMPLETE
shared log, preserving cached reads, chronology, and rejected suffixes.

State equality by itself is not the bounded event: two reads may reuse one
input, or an input may normally contain an earlier state's output. The new
lemmas require distinct origins for output collisions, or the exact
chronology violation for input-state conflicts. No counterexample to the
intended RR security bound is claimed; the missing localization step is
not smuggled in as a hypothesis or structure field.

The existing failureMass/rustFailureMass endpoints have no NewStatement
condition, whereas RR.WinRR and Win_h do. An asynchronous clarification was
requested about whether the variant's failure observable includes RR's
fresh-statement condition. No dependent choice or theorem was made while
that question remained pending. The empty-S sanity proof keeps the exact
original observable. Merely labelling arbitrary Program reads as S does
not supply the missing honest/simulator grammar: RR's entry/sample remain
parameters and the simulator interface is not a constructed implementation.

## Rust transport plan (not performed)

1. Prove the mixed model localization and origin-restricted hit bound first,
   on the agreed failure event, retaining the entire oracle log and the
   adaptive final statement. Specialize Q_S=Q_P*c only after total budget
   accounting is established. Use selected_conflict_mass for the collision
   subevent; combine with the existing global collision event without
   double counting its kappa allowance.
2. Follow AspisCollisionFailureBound's off-collision failure union and the
   LengthDomain/Extension finite-domain transport. Preserve the same actual
   prefix, query-scan term, and oracle-dependent EntryContext family. An
   RR fresh-statement restriction, if intended, must be transported as an
   event, rather than dropped from the Rust endpoint.
3. Add new AspisRRKSDomain* OCA and six-endpoint theorems following
   AspisStage2TransportOCA.rust_failure_bound_oca and
   AspisStage2TransportOCASix.rust_failure_bound_oca_six_ctx / _six. Reuse
   their public/semantic endpoint families and five library contracts.
   Leave those landed theorems untouched. Do not assume endpoint equality
   suffices to transport the adaptive oracle experiment.
4. Instantiate the whole RR ideal-family provider and budgets (including
   programmed materialization). Only AFTER that model and Rust transport
   may the RR per-query row lose Q_H >= Q_P*c. This round removes no condition.

## Focused validation

RR-LEAN-ROUND13-RECEIPTS.json includes EVERY failed and successful attempt,
with source revision/hash, exact target/command/path, exit, wall, GNU time
peak RSS, swap, cgroup memory and limits, admission and printed axioms.
Failed attempts were local syntax/name/Decidable elaboration errors; no OOM
or resource-limit increase. Failed-source sorryAx prints are retained as
failure evidence; no final source has such an axiom. Successes follow.

| Module | Attempt | Exit | Wall | Peak RSS (KiB) | Swap |
|---|---|---:|---|---:|---:|
| AspisRRKSDomainCollision | RR13-collision-4 | 0 | 0:01.84 | 1920684 | 0 |
| AspisRRKSDomainBound | RR13-bound-2 | 0 | 0:03.98 | 4399368 | 0 |
| AspisRRKSDomainInput | RR13-input-2 | 0 | 0:02.73 | 1908936 | 0 |

## Full statements and definitions

### AspisRRKSDomainCollision

```lean
import BinCombinedMerkleCollision

/-! State collisions selected from the COMPLETED log. The selectors may use
all of the output, including the final adaptive statement. Distinct state
origins are required: repeated reads of one input are not hash collisions.
This is a collision subevent theorem, not the S-origin decoder-hit lemma. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.AllAddressCollision

variable {O : Type}

/-- Both states have read origins in the complete log. `sim` and `final`
are post-run selectors; neither fixes the final domain before queries. -/
def selectedStateCollision
    (sim final : View Bytes State O → List (Bytes × State))
    (r : View Bytes State O) : Prop :=
  ∃ a ∈ sim r, ∃ b ∈ final r,
    a ∈ r.1 ∧ b ∈ r.1 ∧ a.1 ≠ b.1 ∧ a.2 = b.2

/-- Any such post-selected collision is already in the existing total-log
collision event. No union bound over the selected final statement is used. -/
theorem selected_collision_sub_event
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (Q : Nat) (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (hit : selectedStateCollision sim final r) :
    BinCombinedMerkleCollision.Coll iv Q r := by
  by_contra outside
  rcases hit with ⟨a, _, b, _, ha, hb, different, equal⟩
  have ra : a.1 ∈ r.1.map Prod.fst := List.mem_map.mpr ⟨a, ha, rfl⟩
  have rb : b.1 ∈ r.1.map Prod.fst := List.mem_map.mpr ⟨b, hb, rfl⟩
  have distinct := AllAddressCollisionTrace.outputs_injective iv
    BinRawByteCollisionTargets.pred H r.1 Q consistent budget outside a.1 b.1 ra rb different
  exact distinct ((consistent a ha).symm.trans (equal.trans (consistent b hb)))

/-- Explicit /2^256 term, valid even when both selectors depend on the
final output. Only the total first-read budget is a hypothesis. -/
theorem selected_collision_mass
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (P : Program Bytes State O) (Q_H Q_S : Nat)
    (budget : ∀ H : Bytes → State,
      firstReads emptyTable (eval H P).1 ≤ Q_H + Q_S + 1111) :
    lazyMean P emptyTable (fun r => indicator (selectedStateCollision sim final r)) ≤
      BinCombinedMerkleCollision.kappa (Q_H + Q_S + 1111) := by
  apply le_trans _ (BinCombinedMerkleCollision.mass iv _ P budget)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  classical
  by_cases hit : selectedStateCollision sim final (eval H P)
  · have bad := selected_collision_sub_event sim final iv _ H (eval H P)
      (FS.eval_consistent H P) (budget H) hit
    simp only [indicator, if_pos hit, if_pos bad]
    exact le_refl _
  · simp only [indicator, if_neg hit]
    split <;> norm_num

#check @selected_collision_sub_event
#print axioms selected_collision_sub_event
#check @selected_collision_mass
#print axioms selected_collision_mass
end AspisRR.KSDomain
end
```

### AspisRRKSDomainBound

```lean
import AspisRRKSDomainCollision
import AspisFailureBoundModel

/-! Charge arithmetic and the empty-S sanity case for the proposed per-domain
bound. These do not establish that the existing prefix-hit event is covered
by the gated ledger: that requires a new S-origin hit-localization proof. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
attribute [local instance] Classical.propDecidable
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40

/-- Proposed RHS only. Q_S = Q_P*c belongs solely to the total-log collision
term. The verifier, extractor abort and query-scan constants are unchanged. -/
def domainRHS (Q_H Q_S : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (Q_H + Q_S + 1111) +
    ((Q_H : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454

/-- Charges of an explicit pair of trace ledgers. The S ledger is enabled
only on C. This definition is NOT the ordinary decoderFirstWeight of their
combined execution; their equivalence is neither assumed nor claimed. -/
def splitCharge (C : Prop) (T U : Table Bytes State)
    (adv sim : List (Bytes × State)) : ℚ := by
  classical
  exact decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T adv +
    if C then decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 U sim else 0

private theorem trace_weight_le_length (T : Table Bytes State)
    (tr : List (Bytes × State)) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T tr ≤
      (tr.length : ℚ) * capMax := by
  exact (decoderFirstWeight_le_count_mul _ charge40 capMax charge40_le_capMax T tr).trans
    (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (DecoderQueryAccounting.starts_le_queries
        AspisRows40.FinalStarts.decFinal T tr)) capMax_nonneg)

/-- Unconditional deterministic split for the explicit ledger. All A reads
cost capMax; S reads cost capMax only on C. No causal final-domain choice. -/
theorem split_charge_le (C : Prop) (T U : Table Bytes State)
    (adv sim : List (Bytes × State)) :
    splitCharge C T U adv sim ≤
      (adv.length : ℚ) * capMax +
        (if C then (sim.length : ℚ) * capMax else 0) := by
  classical
  unfold splitCharge
  apply add_le_add (trace_weight_le_length T adv)
  split_ifs
  · exact trace_weight_le_length U sim
  · exact le_refl _

/-- S-empty proposed RHS is exactly the original bound40P RHS. Hence any
inequality with domainRHS Q 0 implies the original inequality by rewriting. -/
theorem domainRHS_empty (Q : Nat) :
    domainRHS Q 0 = BinCombinedMerkleCollision.kappa (Q+1111) +
      ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454 := by
  simp only [domainRHS, Nat.add_zero]

/-- Actual model theorem in the all-adversarial case, with the original
failure event and the original sole query-count hypothesis. The mixed A/S
case remains open. -/
theorem failure_bound_empty_S (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
      QueryScanModelFailure.failureProbability (2^18) ≤ domainRHS Q 0 := by
  rw [domainRHS_empty]
  exact AspisFailureBoundModel.failure_bound40P_model D P Q hq

#check @split_charge_le
#print axioms split_charge_le
#check @domainRHS_empty
#print axioms domainRHS_empty
#check @failure_bound_empty_S
#print axioms failure_bound_empty_S
end AspisRR.KSDomain
end
```

### AspisRRKSDomainInput

```lean
import AspisRRKSDomainCollision

/-! The input-state arm of the completed-log collision argument. A state
matching a later read origin is a bounded chronology violation; a state
matching an earlier origin is ordinary duplex chaining, and is not asserted
to be a collision. No domain is selected before the final output. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1
variable {O : Type}

/-- An S-query's leading input state matches a final-transcript state
origin that was NOT read before that query. Both entries are in the log. -/
def selectedInputConflict (sim final : View Bytes State O → List (Bytes × State))
    (r : View Bytes State O) : Prop :=
  ∃ b ∈ sim r, ∃ a ∈ final r,
    b ∈ r.1 ∧ a ∈ r.1 ∧ b.1.take 32 = bytes a.2 ∧ ¬ Before r.1 a.1 b.1

theorem selected_input_sub_event
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (Q : Nat) (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (hit : selectedInputConflict sim final r) :
    BinCombinedMerkleCollision.Coll iv Q r := by
  by_contra outside
  rcases hit with ⟨b, _, a, _, hb, ha, hprefix, unordered⟩
  have ra : Read r.1 a.1 := List.mem_map.mpr ⟨a, ha, rfl⟩
  have rb : Read r.1 b.1 := List.mem_map.mpr ⟨b, hb, rfl⟩
  rw [consistent a ha] at hprefix
  exact unordered (BinRawByteCollisionTargets.duplex_state_before_frame iv H r.1 Q
    consistent budget outside a.1 b.1 ra rb hprefix)

/-- BOTH distinct-output merging and input-state chronology violations are
covered by ONE kappa term over the full log, even for post-run selectors. -/
theorem selected_conflict_mass
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (P : Program Bytes State O) (Q_H Q_S : Nat)
    (budget : ∀ H : Bytes → State,
      firstReads emptyTable (eval H P).1 ≤ Q_H + Q_S + 1111) :
    lazyMean P emptyTable (fun r => indicator
      (selectedStateCollision sim final r ∨ selectedInputConflict sim final r)) ≤
      BinCombinedMerkleCollision.kappa (Q_H + Q_S + 1111) := by
  apply le_trans _ (BinCombinedMerkleCollision.mass iv _ P budget)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  classical
  by_cases hit : selectedStateCollision sim final (eval H P) ∨
      selectedInputConflict sim final (eval H P)
  · have bad : BinCombinedMerkleCollision.Coll iv (Q_H + Q_S + 1111) (eval H P) := by
      rcases hit with hit | hit
      · exact selected_collision_sub_event sim final iv _ H (eval H P)
          (FS.eval_consistent H P) (budget H) hit
      · exact selected_input_sub_event sim final iv _ H (eval H P)
          (FS.eval_consistent H P) (budget H) hit
    simp only [indicator, if_pos hit, if_pos bad]
    exact le_refl _
  · simp only [indicator, if_neg hit]
    split <;> norm_num

#check @selected_input_sub_event
#print axioms selected_input_sub_event
#check @selected_conflict_mass
#print axioms selected_conflict_mass
end AspisRR.KSDomain
end
```

Round 13

## Lead review of round 13 (zk-11, 17 November 2026)

Accepted as partial progress. Proved:
- the adaptive, completed-log state-collision bound, with one explicit kappa(Q_H + Q_S + 1111) term;
- the gated charge-ledger arithmetic;
- the S-empty sanity theorem, giving exactly the original RHS.
The existing KS theorems are untouched. review_landing.py at 4040920e139: 3/3 clean; logical axioms only.
Lead dispositions for round 14:
1. The failure event. RR's event (accepted, x* new, the extractor applied in the ideal world) contains the KS failure event intersected with NewStatement. So use monotonicity: Pr[KSFail ∧ NewStatement] ≤ Pr[KSFail]. State the variant for the KS failure event exactly as the original endpoints use it, and derive the RR conjunct by monotonicity. No new event type is needed in the KS variant.
2. The mixed A/S theorem: localise S-origin decoder-start charges to the final transcript off the collision event. Charge an S query capMax only if its input state equals a state on the final accepted transcript, and bound the union of those events by the proved kappa term. Prove the main theorem from the per-query charge split.
3. Then plan the Rust transport (same endpoint families) and the removal of the Q_H ≥ Q_P·c condition.
Status: target not yet established. Redirect resistance of observed proofs: not established.

### Correction to disposition 1 (zk-11, 17 November 2026, after the one-tx lead's check)
Disposition 1 ("keep the original failure event exactly; derive RR by monotonicity") is WRONG as stated. In the world
containing S's programmed answers, plain KSFail is not small. Replay counterexample: A outputs S's (x_j, π_j)
unchanged; it verifies, and the extractor on the combined log fails, so Pr[KSFail] ≈ 1. Superseded by option (a): the
mixed theorem bounds KSFail ∧ (no commitment root of the forged proof is S-produced), the round-7 root split. Reused S
roots go to the charged reuse envelope. RR's event implies (KSFail ∧ fresh roots) ∨ (S-root reuse), and monotonicity
applies only to that restricted event. The replay case is to be compiled as a lemma.
