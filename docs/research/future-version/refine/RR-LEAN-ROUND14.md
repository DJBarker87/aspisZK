# RR-LEAN Round 14 — failure-event monotonicity and overlap diagnostic (partial)

Status: target not yet established. Disposition 1 is proved. Disposition 2's
mixed A/S KS failure bound is NOT proved; disposition 3 remains a transport
plan. Q_H >= Q_P*c is retained. Existing rust_failure_bound_oca(_six), numerical
rows, Rust, emitted Lean, model definitions and all landed files are untouched.
Only two new AspisRRKSDomain* modules and new round records are added.

## Baseline and environment

Merged origin/future-version first, producing 2616d0bd931750ec3ae4ff9290d77c8e26bde846
(target 98850399960bff4e7ed99c147ff861b0f06be2ee). All focused builds used the
OLD verifier environment: rr overlay, corrected bind objects, env, x6,
cand-ad4956469732 verifier emission, Aeneas and Mathlib. No privacy object path.
check_env.sh passed all four pinned source hashes before compilation; the
repeat environment/footprint check is in RR-LEAN-ROUND14-ENV.json. Each receipt
prints the exact complete LEAN_PATH, source hash, target and command. Reused
unchanged round-13 and imported objects by reference. No new pinned emission
refinement is claimed, and no field-abstraction change was needed.

Every launch checked HOLD immediately before starting fv_slot.sh. Each used
FV_CAP_G=8, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0, and
lean -j1 -M7000 -DElab.async=false. Admission checks and all six disjoint scope
intervals are retained. At most one RR scope ran at a time. No cap was raised,
no OOM occurred, and no package-wide/manifest/Rust/Aeneas replay ran.

## Disposition 1: exact failure event, then monotonicity

AspisRRKSDomainEvent.lean:20 rr_failure_sub_ks drops only NewStatement from
WinRR. It retains the same extractorView, complete log, acceptance Boolean,
and private coins. :28 rr_failure_coin_mass_le integrates that inclusion over
the original extractor's private coins. :37 rr_failure_mass_le establishes

    weakMass P <= lazyMean P emptyTable (fun r => failureMass (extractorView r)).

It is unconditional for every Program returning Outcome × Bool. This proves
the requested event inclusion, not a bound for the right side under a new
A/S query metric, nor a transport from a particular ideal-family provider.

:47 fresh_failure_mass_le gives the same inequality on the ORIGINAL KS
endpoint carrier for any post-run predicate fresh, with no new event type.
:63 fresh_failure_bound_empty_S combines it with the round-13 S-empty theorem.
Its sole hypothesis is exactly the original budget
`forall H, (eval H P).1.length <= Q`. The fresh predicate is arbitrary data,
not an assumed fact. The RHS is domainRHS Q 0, exactly the original RHS by
round-13 domainRHS_empty. No premise asserts acceptance, localization,
simulator security or the desired probability bound.

## Disposition 2: the event distinction that blocks the proposed direct step

Round-13 selectedInputConflict requires both input-state equality and
`not Before log a.input b.input`. That is a chronology violation. The literal
input-state equality event in the round-14 disposition omits that condition.
It is not an event bounded by the round-13 kappa theorem for arbitrary
completed-log selectors. The new module records this precisely rather than
silently identifying the two events.

AspisRRKSDomainOverlap.lean:21 selectedInputOverlap is the literal overlap
with both entries in the log. On the existing three-read publicInit/rowZero/
squeeze transcript program, the selectors are `drop 2` and `take 2`, evaluated
AFTER execution. Let u=H(publicInit pub root), v=H(rowZero u),
w=H(squeeze(bytes v)). The log is [(publicInit pub root,u), (rowZero u,v),
(squeeze(bytes v),w)]. The third input starts with bytes(v), which is the
second output. No domain decision is inserted before the final output.

* :29 prefetch_input_overlap proves this overlap for EVERY H.
* :49 prefetch_total_budget proves the exact first-read budget at Q_H=0,
  Q_S=3: at most 3 <= 0+3+1111. All queries remain in the log.
* :57 prefetch_overlap_mass proves the overlap union's lazy mass is 1.
* :76 input_overlap_not_bounded_by_kappa proves this mass is NOT at most
  kappa(1114)=6*1114^2/256^32.
* :86 overlap_outside_collision proves, for EVERY iv, pub and root, that
  SOME consistent eval H run has overlap and is OUTSIDE the existing Coll
  event, at that same budget. Consistency follows from eval_consistent.

These are unconditional model diagnostics; NONE assumes an injective oracle,
a new hash contract, a simulator scope fact, or a target failure bound.
The arithmetic normalization is only one 256-bit closed rational comparison,
not a generated recurrence. The trace reductions involve three reads.

Scope of this finding: it refutes unrestricted input-overlap-to-Coll
containment and unrestricted overlap mass <= kappa. It does NOT establish
an accepted forgery, a KS failure, a concrete S6'-conforming simulator, or a
counterexample to the intended mixed theorem for that restricted simulator.
The example uses a transcript prefix, not a proof of full accepted-transcript
reachability. In particular it cannot serve as a refutation of the requested
accepted-run localization by itself.

The missing obligation is still to derive, from the actual S address grammar
and a different final statement, that a RELEVANT S-origin decoder-start match
cannot be this ordinary reuse. That derivation must retain cached reads,
rejected suffixes, programmed materialization and adaptive final selection.
AspisRRTightScope's S6' is a permitted-footprint condition; its generic build
and drawn functions alone do not prove the needed concrete separation.
The provider and grammar instance remain absent. We have not assumed this
missing implication, relabelled all queries A, inserted NewStatement into the
KS failure event, or replaced the original failure observable by a gated
ledger. The direct unrestricted-overlap step is stopped as false; the
restricted accepted-run mixed theorem remains open, not declared false.

## Disposition 3: exact Rust transport plan, pending the mixed theorem

The next model result must bound the SAME failureMass (or its union with the
existing global collision event), with the per-query split derived from S's
actual grammar. Target RHS remains

    kappa(Q_H + Q_S + 1111) + Q_H*capMax + verifierCharge40
      + 2^(-126) + 2^(-454).

Combine the S localization collision subevent with global Coll by containment,
not a second kappa summand. Keep 1111 and verifierCharge40 unchanged. Only then
specialize Q_S=Q_P*c with ALL simulator work budgeted. Monotonicity above
derives the NewStatement conjunct AFTER the KS theorem, without changing the
KS event.

For Rust, follow AspisCollisionFailureBound.union_at and
failure_union_collision_bound40P_model, then the finite-domain
LengthDomain/Extension transport used by Collision.failure_bound_offCollision.
It must carry the actual prefix and complete log; endpoint acceptance equality
alone is not an adaptive experiment transport. New AspisRRKSDomain* files must
reuse AspisStage2TransportOCA.rust_refines_offCollision_oca and the identical
families PublicEndpoint, SemEndpoint, FirstFoldEndpointOCA,
SecondFoldEndpointOCA, WeightsEndpoint, FinalSumcheckEndpoint, MerkleEndpoint.
Preserve arbitrary oracle-dependent `ctx : (Bytes -> State) -> EntryContext`,
the LengthDomain.lengthLimit P finite oracle mean and the same query-scan term.

The six-endpoint specialization follows AspisStage2TransportOCASix's
rust_failure_bound_oca_six_ctx, then its fixed-context _six specialization:
public_endpoint, hfirst_oca_proved, hsecond_oca_proved, hweights_proved,
hfinal and Messages.hmerkle, retaining hsem and exactly the five library
contracts sliceArrayNe, arrayMap, chunksExactU8, unwrapOrElse,
tryReserveExact. No new Rust theorem is claimed in this round. Its remaining
hypotheses must be audited after composition, including the concrete
simulator/oracle-law join. Only after model plus Rust transport and RR
provider/budget instantiation may the RR per-query row remove Q_H >= Q_P*c.

## Validation, failures and axioms

RR-LEAN-ROUND14-RECEIPTS.json contains EVERY launch, including failures, source
revision/hash, exact command/path, exit, GNU wall time, peak RSS, swaps,
cgroup memory/limits/admission and complete printed statements/axioms.
RR-LEAN-ROUND14-FINAL.json maps final source hashes to clean successful attempts.

Event attempts 1 and 2 timed out in elaboration of a simple transitivity join;
2 also rejected changing a reducible abbrev to local irreducible. Replacement:
respect transparency in backward defeq, retain only extract as locally
irreducible, and name the intermediate bound. No limits were raised.
Overlap attempt 1 had one unclosed definitional equality and an incorrect
namespace on firstReads_le_length. Replacement: close the small equality
explicitly and use AspisR1.VerifierCallBudget. Successful overlap attempt 2 was
followed by source addition of overlap_outside_collision, justifying attempt 3.
Failed-source sorryAx prints are failure evidence only; no committed Lean
source contains an admission and no final printed axiom set contains sorryAx.

| Target | Attempt | Exit | Wall | Peak RSS (KiB) | Swaps |
|---|---|---:|---|---:|---:|
| AspisRRKSDomainEvent | RR14-event-1 | 1 | 0:32.15 | 4383224 | 0 |
| AspisRRKSDomainEvent | RR14-event-2 | 1 | 0:29.60 | 4383180 | 0 |
| AspisRRKSDomainOverlap | RR14-overlap-1 | 1 | 0:05.22 | 4376960 | 0 |
| AspisRRKSDomainEvent | RR14-event-3 | 0 | 0:04.29 | 4390968 | 0 |
| AspisRRKSDomainOverlap | RR14-overlap-2 | 0 | 0:04.45 | 4389024 | 0 |
| AspisRRKSDomainOverlap | RR14-overlap-3 | 0 | 0:04.49 | 4385532 | 0 |

All ten final top theorems have #print axioms. The two elementary trace/budget
lemmas use [propext, Quot.sound]; the rest use only
[propext, Classical.choice, Quot.sound]. No emitted external axiom is reached
by these model theorems. No external trust-row contract is added or used.

The full statements and all definitions are reproduced below, with file:line
references above. Proof bodies are included to expose every dependency and
hypothesis; these are model theorems, not local emitted-source helper
refinements, composed Rust security results, or frozen-artifact releases.

## AspisRRKSDomainEvent.lean — complete source

```lean
import AspisRRGame
import AspisRRKSDomainBound

/-! The fresh-statement conjunct only restricts the original KS failure
observable. No simulator or mixed-query bound is assumed here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract

/-- Pointwise inclusion, with the SAME extractor and complete log. -/
theorem rr_failure_sub_ks (r : Run) (coins : GSConcreteByteDecoderBank.RawCoins) :
    WinRR r coins →
      (extractorView r).2.2 = true ∧
        RawRecordedPublicSpendExtractorBin.extract (extractorView r) coins = none := by
  rintro ⟨accepted, _, failed⟩
  exact ⟨accepted, failed⟩

/-- The private-coin mean preserves the original KS failure observable. -/
theorem rr_failure_coin_mass_le (r : Run) :
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator (WinRR r coins)) ≤
      failureMass (extractorView r) := by
  unfold failureMass
  apply mean_mono
  intro coins
  exact indicator_mono (rr_failure_sub_ks r coins)

/-- No event transport or query hypothesis is needed for this monotonicity. -/
theorem rr_failure_mass_le (P : Program Bytes State (Outcome × Bool)) :
    weakMass P ≤ lazyMean P emptyTable (fun r => failureMass (extractorView r)) := by
  unfold weakMass
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  exact rr_failure_coin_mass_le (eval H P)

/-- The same monotonicity for an arbitrary post-run fresh-statement predicate
on the ORIGINAL endpoint carrier. In particular it cannot strengthen a KS
bound into a claim that arbitrary simulator queries are harmless. -/
theorem fresh_failure_mass_le (P : Prover) (D : LiteralByteProtocol.Decoder)
    (fresh : RawCutProverCompiler.RunView → Prop) :
    lazyMean (AspisFailureBound.exp D P) emptyTable (fun r =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator
        (r.2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract r coins = none ∧ fresh r))) ≤
      lazyMean (AspisFailureBound.exp D P) emptyTable failureMass := by
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  unfold failureMass
  apply mean_mono
  intro coins
  apply indicator_mono
  exact fun h => ⟨h.1, h.2.1⟩

/-- S-empty sanity, now also with an arbitrary adaptive final conjunct.
The only hypothesis is the original adversary query budget. -/
theorem fresh_failure_bound_empty_S (D : LiteralByteProtocol.Decoder) (P : Prover)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (fresh : RawCutProverCompiler.RunView → Prop) :
    lazyMean (AspisFailureBound.exp D P) emptyTable (fun r =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator
        (r.2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract r coins = none ∧ fresh r))) +
      QueryScanModelFailure.failureProbability (2^18) ≤ domainRHS Q 0 := by
  have bound := failure_bound_empty_S D P Q hq
  exact le_trans (add_le_add (fresh_failure_mass_le P D fresh)
    (le_refl (QueryScanModelFailure.failureProbability (2^18)))) bound

#check @rr_failure_sub_ks
#print axioms rr_failure_sub_ks
#check @rr_failure_coin_mass_le
#print axioms rr_failure_coin_mass_le
#check @rr_failure_mass_le
#print axioms rr_failure_mass_le
#check @fresh_failure_mass_le
#print axioms fresh_failure_mass_le
#check @fresh_failure_bound_empty_S
#print axioms fresh_failure_bound_empty_S
end AspisRR.KSDomain
end
```

## AspisRRKSDomainOverlap.lean — complete source

```lean
import AspisRRKSDomainInput
import AspisRRScopePrefetch
import R1VerifierCallBudget

/-! A diagnostic for the exact event required by the proposed charge split.
Removing the chronology condition from selectedInputConflict makes a different
event: ordinary duplex chaining satisfies it with probability one. This is
not a counterexample to a KS bound for a concretely restricted simulator. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisRR.ScopePrefetch
attribute [local instance] Classical.propDecidable

/-- Literal input-state overlap, WITHOUT the chronology violation required
by selectedInputConflict. Both origins still occur in the complete log. -/
def selectedInputOverlap {O : Type}
    (sim final : View Bytes State O → List (Bytes × State))
    (r : View Bytes State O) : Prop :=
  ∃ b ∈ sim r, ∃ a ∈ final r,
    b ∈ r.1 ∧ a ∈ r.1 ∧ b.1.take 32 = bytes a.2

/-- The last read of the three-read transcript consumes the second answer.
The selectors are evaluated only on the completed run. -/
theorem prefetch_input_overlap (H : Bytes → State) (pub : Bytes) (root : State) :
    selectedInputOverlap (fun r => r.1.drop 2) (fun r => r.1.take 2)
      (eval H (prefetch pub root)) := by
  let u := H (RawTranscriptFrameBytes.publicInit pub root)
  let v := H (RawTranscriptFrameBytes.rowZero u)
  let w := H (squeeze (bytes v))
  rw [prefetch_trace]
  refine ⟨(squeeze (bytes v),w), ?_, (RawTranscriptFrameBytes.rowZero u,v), ?_, ?_, ?_, ?_⟩
  · simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false]
    rfl
  · simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inl rfl)
  · simp [squeeze, bytes_length]

/-- All three reads are counted; no suffix, cached query or materialization
is omitted. This is far below the proposed Q_H+Q_S+1111 budget. -/
theorem prefetch_total_budget (pub : Bytes) (root : State) (H : Bytes → State) :
    firstReads emptyTable (eval H (prefetch pub root)).1 ≤ 0 + 3 + 1111 := by
  have h := VerifierCallBudget.firstReads_le_length emptyTable
    (eval H (prefetch pub root)).1
  rw [prefetch_trace] at h
  exact h.trans (by norm_num)

/-- The literal overlap union has mass one, not a birthday-sized mass. -/
theorem prefetch_overlap_mass (pub : Bytes) (root : State) :
    lazyMean (prefetch pub root) emptyTable (fun r => indicator
      (selectedInputOverlap (fun r => r.1.drop 2) (fun r => r.1.take 2) r)) = 1 := by
  apply le_antisymm
  · apply le_trans (AllAddressFiatShamir.lazyMean_mono_of_eval
      (prefetch pub root) _ (fun _ => 1) ?_) (by rw [lazyMean_const])
    intro H
    simp only [indicator, if_pos (prefetch_input_overlap H pub root)]
    exact le_refl _
  · apply le_trans (b := lazyMean (prefetch pub root) emptyTable (fun _ => 1))
    · rw [lazyMean_const]
    · apply AllAddressFiatShamir.lazyMean_mono_of_eval
      intro H
      simp only [indicator, if_pos (prefetch_input_overlap H pub root)]
      exact le_refl _

/-- Thus the unqualified input-overlap union cannot be bounded by the
round-13 kappa term, even under its full-log budget. A source-derived scope
and cross-statement separation argument is necessary before that step. -/
theorem input_overlap_not_bounded_by_kappa (pub : Bytes) (root : State) :
    ¬ lazyMean (prefetch pub root) emptyTable (fun r => indicator
      (selectedInputOverlap (fun r => r.1.drop 2) (fun r => r.1.take 2) r)) ≤
        BinCombinedMerkleCollision.kappa (0 + 3 + 1111) := by
  rw [prefetch_overlap_mass]
  norm_num [BinCombinedMerkleCollision.kappa]

/-- A consistent, budgeted oracle run exhibits ordinary overlap OUTSIDE
Coll. This refutes unrestricted overlap-to-Coll containment itself, without
assuming any random-oracle injectivity or simulator conformance contract. -/
theorem overlap_outside_collision (iv : State) (pub : Bytes) (root : State) :
    ∃ H : Bytes → State,
      selectedInputOverlap (fun r => r.1.drop 2) (fun r => r.1.take 2)
        (eval H (prefetch pub root)) ∧
      ¬ BinCombinedMerkleCollision.Coll iv (0 + 3 + 1111)
        (eval H (prefetch pub root)) := by
  by_contra missing
  apply input_overlap_not_bounded_by_kappa pub root
  apply le_trans _ (BinCombinedMerkleCollision.mass iv _ (prefetch pub root)
    (prefetch_total_budget pub root))
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  have coll : BinCombinedMerkleCollision.Coll iv (0 + 3 + 1111)
      (eval H (prefetch pub root)) := by
    by_contra outside
    exact missing ⟨H, prefetch_input_overlap H pub root, outside⟩
  simp only [indicator, if_pos (prefetch_input_overlap H pub root), if_pos coll]
  exact le_refl _

#check @overlap_outside_collision
#print axioms overlap_outside_collision
#check @prefetch_input_overlap
#print axioms prefetch_input_overlap
#check @prefetch_total_budget
#print axioms prefetch_total_budget
#check @prefetch_overlap_mass
#print axioms prefetch_overlap_mass
#check @input_overlap_not_bounded_by_kappa
#print axioms input_overlap_not_bounded_by_kappa
end AspisRR.KSDomain
end
```

## Handoff

Established: exact RR-to-KS failure-event inclusion through both probability
averages; original-carrier fresh-conjunct monotonicity and S-empty sanity;
unrestricted input-overlap diagnostic, including mass one and a budgeted
consistent run outside Coll. No extra security premises were introduced.
Validated focused changed modules with OLD bind-first objects and audited
every new theorem's axioms; reused unchanged dependencies and round-13 proof
evidence. No full replay was run. The mixed bound, its Rust transport and the
100-bit RR row without Q_H >= Q_P*c are not established. Next deliverable:
source-derived S grammar/separation for relevant final decoder starts,
followed by the per-query split and same-event mixed failure bound.
Status: target not yet established.
