# RR-LEAN Round 14 — failure-event monotonicity and overlap diagnostic (partial)

Status: target not yet established. Event inclusion and the corrected root split
are proved; neither event estimate is. Disposition 2's
mixed A/S KS failure bound is NOT proved; disposition 3 remains a transport
plan. Q_H >= Q_P*c is retained. Existing rust_failure_bound_oca(_six), numerical
rows, Rust, emitted Lean, model definitions and all landed files are untouched.
Only three new AspisRRKSDomain* modules and new round records are added.

## Baseline and environment

Merged origin/future-version first (merge aa852a3ca78; target
98850399960bff4e7ed99c147ff861b0f06be2ee). At evidence capture HEAD was
2616d0bd931750ec3ae4ff9290d77c8e26bde846, the lead correction commit.
That commit is inherited lead work, including its edit to RR-LEAN-ROUND13.md;
this lane did not author or modify that landed record. Its correction was
noticed during landing review and incorporated below. All focused builds used the
OLD verifier environment: rr overlay, corrected bind objects, env, x6,
cand-ad4956469732 verifier emission, Aeneas and Mathlib. No privacy object path.
check_env.sh passed all four pinned source hashes before compilation; the
repeat environment/footprint check is in RR-LEAN-ROUND14-ENV.json. Each receipt
prints the exact complete LEAN_PATH, source hash, target and command. Reused
unchanged round-13 and imported objects by reference. No new pinned emission
refinement is claimed, and no field-abstraction change was needed.

Every launch checked HOLD immediately before starting fv_slot.sh. Each used
FV_CAP_G=8, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0, and
lean -j1 -M7000 -DElab.async=false. Admission checks and all nine disjoint scope
intervals are retained. At most one RR scope ran at a time. No cap was raised,
no OOM occurred, and no package-wide/manifest/Rust/Aeneas replay ran.

## Disposition 1: valid monotonicity and the superseding root correction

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

### Superseding correction and corrected event theorem

The correction at the end of RR-LEAN-ROUND13.md says plain KSFail is not small
in the programmed S world; unchanged replay must go to the S-root reuse arm.
The original brief's requested plain-KS variant is therefore superseded.
The valid monotonicity above is retained as an event fact and S-empty sanity;
it does NOT justify applying a uniform KS bound to a programmed oracle world.

AspisRRKSDomainRootEvent.lean uses the EXISTING round-7 definitions FreshKS,
Reused and ReusedAccept. No replacement event type or security hypothesis.
:23 rr_failure_root_split proves WinRR implies FreshKS produced or
ReusedAccept produced. :31 rr_failure_root_coin_mass and :47
rr_failure_root_mass integrate the split over private coins and the same lazy
log. These are unconditional for every produced-root observer and P. They
bound neither RHS arm; actual produced-root provenance remains open.

:57 replayRun is a syntactic run retaining arbitrary supplied log and reply;
its queried list contains reply.statement. :61 replay_not_new proves unchanged
replay fails NewStatement, for every log/reply/acceptance Boolean. :67
replay_root_reused proves that if reply parses as p, and the produced observer
contains p's root 0, then replay is in Reused. :76 replay_not_freshKS excludes
it from FreshKS independently of extractor behavior. The sole nontrivial
antecedent on these last two lemmas is the explicit successful parse, needed
to identify the three stored roots, not a claimed acceptance/security fact.
The observer is explicit singleton root DATA; its equality to an actual S
call's produced roots must still be instantiated. The other replay/score
lemmas have no hypotheses.

Limit: these replay lemmas prove the event routing and freshness exclusion.
They do NOT construct an S-accepted response, prove an extractor failure on a
concrete programmed log, or prove Pr[plain KSFail] approximately 1. Thus the
lead's full replay-failure construction remains open; it has not been encoded
as an acceptance/extractor-failure hypothesis. The corrected fresh-root mixed
bound, not plain KSFail in the programmed world, is now the next target.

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

Under the lead correction, the next model result must bound failureMass
RESTRICTED to no S-produced commitment root (or that event union the existing
global collision event), with the per-query split derived from S's actual
grammar. A separate reuse envelope handles every proof with any S-produced
root; plain failureMass in a programmed distribution is not the target. Target RHS remains

    kappa(Q_H + Q_S + 1111) + Q_H*capMax + verifierCharge40
      + 2^(-126) + 2^(-454).

Combine the S localization collision subevent with global Coll by containment,
not a second kappa summand. Keep 1111 and verifierCharge40 unchanged. Only then
specialize Q_S=Q_P*c with ALL simulator work budgeted. Use rr_failure_root_mass to route RR to the fresh-root KS arm plus reuse.
Monotonicity can subsequently add NewStatement to the fresh-root arm; it
cannot remove the root restriction from the mixed bound.

For Rust, follow AspisCollisionFailureBound.union_at and
failure_union_collision_bound40P_model, then the finite-domain
LengthDomain/Extension transport used by Collision.failure_bound_offCollision.
It must carry the actual prefix and complete log; endpoint acceptance equality
alone is not an adaptive experiment transport. New AspisRRKSDomain* files must
reuse AspisStage2TransportOCA.rust_refines_offCollision_oca and the identical
families PublicEndpoint, SemEndpoint, FirstFoldEndpointOCA,
SecondFoldEndpointOCA, WeightsEndpoint, FinalSumcheckEndpoint, MerkleEndpoint.
The new Rust observable must ALSO preserve the fresh-root restriction and
prove its transport; it cannot be renamed as original rustFailureMass.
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
Root attempts 1 and 2 used the wrong namespace for the Parsed carrier;
attempt 3 uses OraclePortCompactDraft.Parsed and passes.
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
| AspisRRKSDomainRootEvent | RR14-root-1 | 1 | 0:03.17 | 4391076 | 0 |
| AspisRRKSDomainRootEvent | RR14-root-2 | 1 | 0:03.98 | 4387616 | 0 |
| AspisRRKSDomainRootEvent | RR14-root-3 | 0 | 0:06.73 | 4401476 | 0 |

All sixteen final top theorems have #print axioms. The two elementary trace/budget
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

## AspisRRKSDomainRootEvent.lean — complete source

```lean
import AspisRRKSDomainEvent
import AspisRRRootSplit

/-! Corrected event interface: the fresh-root KS arm and the S-root reuse arm.
The produced-root observer remains data requiring source provenance. Replay
exclusion below is an event lemma, not an extractor-failure construction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RootSplit
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract

/-- Corrected RR split. Fresh roots restrict the KS arm; any reused root
moves the run into the separate reuse arm. Neither arm is assumed small. -/
theorem rr_failure_root_split (produced : Run → List State)
    (r : Run) (coins : HonestIdeal.Coins) (win : WinRR r coins) :
    FreshKS produced r coins ∨ ReusedAccept produced r coins := by
  by_cases reused : Reused produced r
  · exact Or.inr ⟨win.1, win.2.1, reused⟩
  · exact Or.inl ⟨⟨win.1, win.2.2⟩, reused⟩

/-- Integration of the corrected split over the SAME private coins. -/
theorem rr_failure_root_coin_mass (produced : Run → List State) (r : Run) :
    mean (fun coins : HonestIdeal.Coins => indicator (WinRR r coins)) ≤
      HonestIdeal.coinScore (FreshKS produced) r +
        HonestIdeal.coinScore (ReusedAccept produced) r := by
  unfold HonestIdeal.coinScore HonestIdeal.indicator
  rw [← HonestIdeal.mean_add]
  apply mean_mono
  intro coins
  have split := rr_failure_root_split produced r coins
  by_cases win : WinRR r coins <;>
    by_cases fresh : FreshKS produced r coins <;>
    by_cases reused : ReusedAccept produced r coins <;>
    simp_all [indicator]

/-- The actual ideal masses to bound after the correction. No uniform-oracle
KS bound for a programmed distribution is presumed by this split. -/
theorem rr_failure_root_mass (produced : Run → List State)
    (P : Program Bytes State (Outcome × Bool)) :
    weakMass P ≤
      lazyMean P emptyTable (HonestIdeal.coinScore (FreshKS produced)) +
        lazyMean P emptyTable (HonestIdeal.coinScore (ReusedAccept produced)) := by
  unfold weakMass
  exact HonestIdeal.lazy_le_add P emptyTable _ _ _ (rr_failure_root_coin_mass produced)

/-- A syntactic replay of an observed response, keeping the entire supplied
log. No claim about acceptance, sampling law or extraction is encoded here. -/
def replayRun (log : List (Bytes × State)) (reply : Input) (accepted : Bool) : Run :=
  (log, (⟨reply, [reply.statement], [], 0, 1⟩, accepted))

/-- Unchanged replay of a queried statement never satisfies RR freshness. -/
theorem replay_not_new (log : List (Bytes × State)) (reply : Input) (accepted : Bool) :
    ¬ NewStatement (replayRun log reply accepted) := by
  simp [NewStatement, replayRun]

/-- Exact root-replay check on the parsed domain. The observer contains a
root of the SAME parsed proof; identifying this data with S is still open. -/
theorem replay_root_reused (log : List (Bytes × State)) (reply : Input)
    (accepted : Bool) (p : OraclePortCompactDraft.Parsed)
    (parsed : AspisOneTx.parseSummed reply.stored = some p) :
    Reused (fun _ => [OraclePortBatchDraft.committedRoot p 0])
      (replayRun log reply accepted) := by
  refine ⟨p, parsed, 0, by omega, ?_⟩
  exact List.mem_singleton.mpr rfl

/-- Replay belongs to no fresh-root KS arm regardless of extractor behavior. -/
theorem replay_not_freshKS (log : List (Bytes × State)) (reply : Input)
    (accepted : Bool) (p : OraclePortCompactDraft.Parsed)
    (parsed : AspisOneTx.parseSummed reply.stored = some p) (coins : HonestIdeal.Coins) :
    ¬ FreshKS (fun _ => [OraclePortBatchDraft.committedRoot p 0])
      (replayRun log reply accepted) coins := by
  intro fresh
  exact fresh.2 (replay_root_reused log reply accepted p parsed)

#check @rr_failure_root_split
#print axioms rr_failure_root_split
#check @rr_failure_root_coin_mass
#print axioms rr_failure_root_coin_mass
#check @rr_failure_root_mass
#print axioms rr_failure_root_mass
#check @replay_not_new
#print axioms replay_not_new
#check @replay_root_reused
#print axioms replay_root_reused
#check @replay_not_freshKS
#print axioms replay_not_freshKS
end AspisRR.KSDomain
end
```

## Landing review

review_landing.py ran against origin/future-version at efcdf1e9238; exit 0,
3/3 committed new Lean sources have hash-matched clean bind-first compiles.
No unsound constructs, raised limits, missing hashes or successful sorryAx
entries. RR-LEAN-ROUND14-LANDING.json retains the exact command and output.
The sole non-add change reported is the inherited lead correction in
RR-LEAN-ROUND13.md from 2616d0bd931; this round's own authored changes are
new modules and round-14 records only. The following evidence-only commit
adds the landing receipt and this paragraph without changing Lean sources.

## Handoff

Established: exact RR-to-KS failure-event inclusion through both probability
averages; original-carrier fresh-conjunct monotonicity and S-empty sanity;
corrected root split integrated over both averages, syntactic replay root
routing/freshness exclusion, and unrestricted input-overlap diagnostic,
including mass one and a budgeted consistent run outside Coll. No extra security premises were introduced.
Validated focused changed modules with OLD bind-first objects and audited
every new theorem's axioms; reused unchanged dependencies and round-13 proof
evidence. No full replay was run. The mixed bound, its Rust transport and the
100-bit RR row without Q_H >= Q_P*c are not established. Next deliverable:
source-derived S grammar/separation for relevant final decoder starts in
the fresh-root arm, followed by the per-query split and root-restricted mixed
failure bound. Concrete programmed replay extraction failure remains open.
Status: target not yet established.

## Lead review of round 14 (zk-11, 17 November 2026)

Accepted. Proved: failure-event monotonicity on the corrected restricted event (KSFail ∧ fresh roots) ∨ (S-root reuse), per option (a), with no bound on plain KSFail; the fresh-root/reuse split; replay-freshness exclusion, the compiled replay case; and that unrestricted input overlap cannot be bounded by kappa. That last result is a useful negative: an S query's input can coincide with x*'s final-transcript state unless S's reads are confined, so the localisation must come from S6' (own prefix plus own labels and roots), not from the collision term alone. review_landing.py at 2c5b7c90be6: 3/3 clean.
Next (round 15): derive simulator separation from S6' (an S-query input equals a final-transcript state of x* only on the charged duplex state-collision/alias event, using corrected L1), then prove the per-query capMax split and the mixed fresh-root KS bound. The condition Q_H ≥ Q_P·c stays until then.
Status: target not yet established. Redirect resistance of observed proofs: not established.


## Round 15 — concrete first-row separation fragment (partial)

Status: target not yet established. The full simulator separation, actual
per-query capMax split, mixed fresh-root KS bound and reuse composition have
NOT been established. This round adds a concrete corrected-L1 fragment and
its total-log probability bound. It does not claim task 1 in full or tasks
2/3. The condition Q_H >= Q_P*c stays. Neither rust_failure_bound_oca(_six)
nor any numerical row, Rust source, emitted Lean, existing Lean module or
model definition was changed.

### Baseline and environment

Merged origin/future-version first: 0a133da82c55d8477cfe0467b92581810aec72b9 (target 06d695b69597d2e82492eaf282aa66f6d68ec093).
The focused compiles used that source revision plus the exact source hashes
in RR-LEAN-ROUND15-RECEIPTS.json and RR-LEAN-ROUND15-FINAL.json. All used the
OLD verifier environment, rr overlay followed by corrected bind objects,
env, x6, pinned verifier and Aeneas/Mathlib; no privacy objects. The complete
LEAN_PATH is printed in EVERY receipt. check_env.sh passed all four pinned
source hashes; RR-LEAN-ROUND15-ENV.json retains the check and hash comparison
of existing rr overlay sources to this worktree (no mismatches). Unchanged
imports/objects and round-13/14 evidence were reused by reference. Lane
footprint after builds: 8.3 MiB. No cold build or object-tree copy.

Each launch tested p0/HOLD immediately before fv_slot.sh; it was absent.
All four attempts ran sequentially in separate scopes with FV_CAP_G=8,
MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0 and
lean -j1 -M7000 -DElab.async=false. Receipts retain commands, admission,
limits, scope intervals, cgroup peaks, GNU time and printed statements/axioms.
No cap increase, OOM, long-running aggregation or full manifest replay.

### Exact model claims and hypotheses

The complete final statements and definitions follow below. File paths here
are relative to lean/refine/. These are mathematical/model lemmas; none is
an emitted-source refinement or composed security endpoint.

* AspisRRKSDomainPrefix.lean:17 `rowZero_injective`: concrete rowZero framing
  is injective in its State argument. No hypotheses.
* :24 `publicInit_root_injective`: equality of two publicInit byte addresses
  implies equality of their roots, for arbitrary public bytes. Its only
  antecedent is address equality, the local framing question it proves.
  It first derives equality of the public bytes with the existing framing
  lemma. In particular this works when both statements are equal: fresh-root
  KS is NOT silently restricted by NewStatement.
* :35 `equal_output_origin`: in a consistent complete log with firstReads <= Q,
  outside Coll iv Q, any two recorded entries with equal outputs have equal
  input addresses. Hypotheses are literal oracle consistency, total budget,
  the off-Coll case, the two entries' membership and their output equality.
  These are local collision/framing antecedents, not simulator security or
  accepted-run localization premises. The later mass theorem supplies
  consistency from eval_consistent and budgets from its sole named premise.
* :51 `publicPrefixMerge` is an explicit event, NOT a replacement for KSFail
  or S-query overlap. It selects arbitrary public bytes, roots and states
  AFTER the run, requires different public bytes OR different roots, and
  requires both publicInit origins and both rowZero origins in the full log,
  with a common rowZero output. Repeated and cached reads are allowed.
* :60 `public_prefix_merge_sub_collision`: this event implies the EXISTING
  Coll iv Q event, under only consistency and total first-read budget.
  Proof: injectivity off Coll backtracks rowZero outputs to their input
  states, then backtracks publicInit outputs to public bytes and roots.
  The four-read provenance is part of the explicit event, not an assumption
  that all S queries or accepted transcripts have this shape.
* AspisRRKSDomainPrefixMass.lean:18 `prefix_conflict_mass`: for EVERY Program
  P and post-run sim/final selectors, the union of publicPrefixMerge,
  selectedStateCollision and selectedInputConflict has lazy mass at most
  `6 * (Q_H + Q_S + 1111)^2 / 256^32`. Its SOLE hypothesis is
  `forall H, firstReads emptyTable (eval H P).1 <= Q_H + Q_S + 1111`, the
  named complete-log budget. The two selectors are data, not a pre-query
  choice of x*. Every subevent is contained in the same Coll event before
  applying its mass bound, so there is ONE kappa, no extra union summand.

Limit of this progress: it handles first-row STATE MERGING through the
publicInit/rowZero origins. It does not establish that an arbitrary S-query
input equal to an arbitrary final accepted-transcript state has these
origins, or violates chronology. It does not cover the later semantic rows,
opening reseeds, tree/leaf address roles, computed public metadata, or
programmed-entry laws. Root membership in a concrete S-produced observer is
not established. Nothing here applies uniform lazy-oracle law to the actual
programmed S distribution without a coupling proof.

### Why the requested full composition is still open

The existing AspisRRTightScope.S6' quantifies over pubPrefix, build and drawn.
Its definition asserts only membership in their footprint; the fixed source
grammar, call-local provenance and chronological realization are not encoded
by that assertion. `tightened_separation` additionally requires absence of
BadState for that footprint. Neither S6' nor the first-row lemma supplies the
full alias probability estimate or an S-origin decoder-start localization.
We did not turn either of these missing facts into a new hypothesis/structure
field, or equate the round-13 splitCharge ledger with the actual decoder
weight. That would assume the requested task rather than prove it.

Read the available privacy note
`/Users/dominic/aspis-streamb-infra/SIM-CONFORMANCE.md`, section S5/S6,
lines 480-522 and mismatch rows 650-660. It explicitly keeps the fixed
provenance-checked grammar and complete causal interpreter pending under
ReadAssociation/PublicEnvironmentScope; arbitrary builders are not that
instance. ChronologicalProvider, ConditionalTableLaw, FullPrefixFootprint,
FreshTranscript, source schedule and saved-label/extractor-cut transport
remain pending. This is consistent with its model S2+ opening invariants;
those invariants alone do not supply these joins. No pending privacy claim
was used as a theorem. The user was asked for any newer landed instance;
none was available during this run. This is a missing implementation/model
attachment, NOT a proof that the intended restricted security theorem is
false. The round-14 unrestricted-overlap counterexample is not promoted to
an accepted-run or S6'-conforming counterexample.

Consequently no actual adversary/S capMax split or restricted
(KSFail AND fresh roots) bound was obtained. The round-14 root split and
round-7 reuse envelope remain available but cannot yet yield the requested
mixed game estimate. No Rust transport is claimed; it must preserve the
fresh-root observable and the original endpoint families/ctx/length-domain
mean. The verifier constants 1111 and verifierCharge40 stay unchanged.
For future assembly retain m=88 ORIGINAL indices throughout: it upper-bounds
the pulled-back opened set. The S2+ at-most-66 leaf points do not replace the
folded pullback's at-most-88 original indices. No assembly or new numeric
coverage calculation was performed here.

Next concrete deliverable: attach the fixed S read grammar and its reached
origins (including prefix metadata, cache hits, rejected suffixes and
materialized programming) to the complete log; backtrack every relevant
final decoder-start overlap to shared S roots or the existing Coll event.
Then prove the actual decoder charge decomposition, the oracle-law join and
the restricted mixed KS estimate before transporting it and composing reuse.

### Focused validation and axioms

| Target | Attempt | Exit | Wall | Peak RSS (KiB) | Swaps |
|---|---|---:|---|---:|---:|
| AspisRRKSDomainPrefix | RR15-prefix-1 | 0 | 0:04.23 | 4378896 | 0 |
| AspisRRKSDomainPrefix | RR15-prefix-2 | 0 | 0:04.44 | 4382556 | 0 |
| AspisRRKSDomainPrefixMass | RR15-prefix-mass-1 | 1 | 0:04.46 | 4368980 | 0 |
| AspisRRKSDomainPrefixMass | RR15-prefix-mass-2 | 0 | 0:04.96 | 4374524 | 0 |

Prefix-1 validated the different-public-bytes case. Prefix-2 followed the
source extension to different roots, including equal statements. Mass-1
failed because `prefix` is a Lean keyword in its case binder; replacement
uses hitPrefix. Mass-2 also exposes kappa's exact rational denominator in
the theorem statement. No unchanged full regression was repeated.

All FIVE final theorem statements have #print axioms in the focused compile:
the two framing lemmas use [propext, Quot.sound]; the remaining three use
[propext, Classical.choice, Quot.sound]. No emitted external axiom is reached,
no external contract is added. The failed syntax attempt's sorryAx print is
retained only as failure evidence. Neither committed Lean source nor any
final successful printed axiom set has an admission. No new trust premise.

### Complete final source statements and definitions

#### AspisRRKSDomainPrefix.lean

```lean
import AspisRRKSDomainInput
import AspisRRTightScope

/-! A concrete corrected-L1 fragment for publicInit followed by rowZero.
All origins are in the completed log. This is not the full simulator grammar
or accepted-transcript localization theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.AllAddressCollision
open AspisR1.RawTranscriptFrameBytes

theorem rowZero_injective : Function.Injective rowZero := by
  intro s t he
  apply AspisRR.ReadScope.bytes_injective
  exact List.append_cancel_right (List.append_cancel_right he)

/-- Root separation also applies when the final public statement is the same
as the served one. Fresh-root KS must not assume NewStatement. -/
theorem publicInit_root_injective (own target : Bytes) (ownRoot targetRoot : State)
    (equal : publicInit own ownRoot = publicInit target targetRoot) :
    ownRoot = targetRoot := by
  have pubs := AspisRR.ReadScope.publicInit_public_injective
    own target ownRoot targetRoot equal
  subst target
  apply AspisRR.ReadScope.bytes_injective
  exact List.append_cancel_left equal

/-- Equal recorded outputs have the same input off the existing Coll event.
Cached reads are retained and allowed; only distinct inputs are excluded. -/
theorem equal_output_origin {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (a b : Bytes × State) (ha : a ∈ r.1) (hb : b ∈ r.1)
    (equal : a.2 = b.2) : a.1 = b.1 := by
  by_contra different
  have distinct := AllAddressCollisionTrace.outputs_injective iv
    BinRawByteCollisionTargets.pred H r.1 Q consistent budget outside a.1 b.1
    (List.mem_map.mpr ⟨a, ha, rfl⟩) (List.mem_map.mpr ⟨b, hb, rfl⟩) different
  exact distinct ((consistent a ha).symm.trans (equal.trans (consistent b hb)))

/-- This event permits arbitrary post-run choice of both public byte strings,
roots and states. It does not select the final domain before the queries.
Only the actual two-read framing and complete-log membership are required. -/
def publicPrefixMerge {O : Type} (r : View Bytes State O) : Prop :=
  ∃ (own target : Bytes) (ownRoot targetRoot u v s : State),
    (own ≠ target ∨ ownRoot ≠ targetRoot) ∧
    (publicInit own ownRoot, u) ∈ r.1 ∧
    (publicInit target targetRoot, v) ∈ r.1 ∧
    (rowZero u, s) ∈ r.1 ∧ (rowZero v, s) ∈ r.1

/-- Backtracking a first-row state merge through the concrete frames reduces
it to the SAME total-log collision event. No second collision term is added. -/
theorem public_prefix_merge_sub_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (hit : publicPrefixMerge r) : BinCombinedMerkleCollision.Coll iv Q r := by
  by_contra outside
  rcases hit with ⟨own, target, ownRoot, targetRoot, u, v, s,
    different, ho, ht, hu, hv⟩
  have rows := equal_output_origin iv Q H r consistent budget outside
    (rowZero u, s) (rowZero v, s) hu hv rfl
  have states : u = v := rowZero_injective rows
  have starts := equal_output_origin iv Q H r consistent budget outside
    (publicInit own ownRoot, u) (publicInit target targetRoot, v) ho ht states
  rcases different with different | different
  · exact different (AspisRR.ReadScope.publicInit_public_injective
      own target ownRoot targetRoot starts)
  · exact different (publicInit_root_injective own target ownRoot targetRoot starts)

#check @rowZero_injective
#print axioms rowZero_injective
#check @publicInit_root_injective
#print axioms publicInit_root_injective
#check @equal_output_origin
#print axioms equal_output_origin
#check @public_prefix_merge_sub_collision
#print axioms public_prefix_merge_sub_collision
end AspisRR.KSDomain
end
```

#### AspisRRKSDomainPrefixMass.lean

```lean
import AspisRRKSDomainPrefix

/-! One total-log collision charge for the concrete first-row prefix lemma
and the already established completed-log collision subevents. This does not
bound arbitrary S-footprint aliasing or the mixed KS failure observable. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1

/-- All three subevents use ONE kappa over the complete execution, including
all S work and the unchanged 1111 verifier allowance. The selections in sim,
final and publicPrefixMerge may depend on the completed adaptive output. -/
theorem prefix_conflict_mass {O : Type}
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (P : Program Bytes State O) (Q_H Q_S : Nat)
    (budget : ∀ H : Bytes → State,
      firstReads emptyTable (eval H P).1 ≤ Q_H + Q_S + 1111) :
    lazyMean P emptyTable (fun r => indicator
      (publicPrefixMerge r ∨ selectedStateCollision sim final r ∨
        selectedInputConflict sim final r)) ≤
      6 * ((Q_H + Q_S + 1111 : Nat) : ℚ)^2 / (256^32 : ℚ) := by
  apply le_trans _ (BinCombinedMerkleCollision.mass iv _ P budget)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  classical
  apply indicator_mono
  intro hit
  rcases hit with hitPrefix | collision | input
  · exact public_prefix_merge_sub_collision iv _ H (eval H P)
      (FS.eval_consistent H P) (budget H) hitPrefix
  · exact selected_collision_sub_event sim final iv _ H (eval H P)
      (FS.eval_consistent H P) (budget H) collision
  · exact selected_input_sub_event sim final iv _ H (eval H P)
      (FS.eval_consistent H P) (budget H) input

#check @prefix_conflict_mass
#print axioms prefix_conflict_mass
end AspisRR.KSDomain
end
```


### Round 15 landing review and handoff

review_landing.py against origin/future-version at c807fa65b95 passed (exit 0):
2/2 new Lean files have hash-matched clean bind-first compiles, no unsound
constructs, raised limits, missing source hashes or successful admission
prints. The only non-add change is the requested Round 15 append to this
record. RR-LEAN-ROUND15-LANDING.json retains the exact command/output; the
second review invocation captured the missing evidence artifact and did not
rerun Lean or a regression. This evidence-only commit changes no Lean source.

Established: concrete rowZero/root framing injectivity, off-Coll output-origin
uniqueness, and post-selected two-read first-row prefix merging implies the
existing total-log Coll. Its union with the existing state collision and
input chronology-violation events has mass at most
6*(Q_H+Q_S+1111)^2/2^256, with one kappa. Only the complete-log budget is a
premise of the mass theorem; consistency is discharged by eval_consistent.
No new simulator-security or oracle-law assumption was introduced.
Validation: focused predecessor and dependent compiles, every final theorem's
axioms, pinned environment/hash check, source-matched cached imports and
landing review. No full manifest, Rust or Aeneas replay.
Remaining: concrete S6' grammar/provenance/causal provider and programmed
oracle-law join; general accepted-transcript separation, actual capMax split,
restricted mixed fresh-root KS bound, reuse composition and Rust transport.
Next: source/model origin attachment and backtracking for every relevant
S-origin decoder start. Q_H >= Q_P*c remains; use the m=88 original-index
pullback consistently in future assembly.
Status: target not yet established.

## Lead review of round 15 (zk-11, 17 November 2026)

Accepted as partial progress. Proved: a partial corrected-L1 result. First-row transcript merging from different public bytes or roots implies the existing collision event, and its union with the earlier collision subevents is bounded by one explicit 6(Q_H+Q_S+1111)²/2^256. review_landing.py at f6f9713a616: 2/2 clean. Open: the full simulator separation (every relevant S decoder start attached to its origin in the complete log), the capMax split and the mixed fresh-root KS bound. These need the concrete S6' grammar/provider and the programmed-oracle law, both pending on the privacy side (conformance note, pending rows). Q_H ≥ Q_P·c remains required.
Next (round 16): complete-log origin attachment for every relevant S decoder start, under S6' as a named hypothesis, then the capMax split.
Status: target not yet established. Redirect resistance of observed proofs: not established.


## Round 16 — complete-log address attachment; state-origin provider remains open

Merged origin/future-version first, fast-forward 44e44ced7ea to
9b06dfc8d7f1fdfe32c50f5687ed0bb695d58058. OLD environment of record, with
corrected bind objects before environment/model/emission objects, unchanged
from accepted round 15. No Rust, emitted Lean, existing theorem or model was
changed. This round is partial: **address-scope attachment is not input-state
origin attachment**. None of tasks 1–3 or their Rust transport is claimed closed.

### Exact claims and hypotheses

New model-only module: lean/refine/AspisRRKSDomainOrigin.lean. Its complete
source statements and definitions are reproduced below with all binders.

- `call_address_origin`, line 16: every entry of a positive supported S call
  belongs to that call's public-prefix list or its own build/draw footprint.
  Hypotheses: the brief's named S6'; support membership and positive weight
  (the domain explicitly quantified by S6'); entry membership (the selected
  read). These are applications of the existing scope contract, not its
  concrete source/provider instance. No condition on the adaptive final x*.
- `complete_log_decoder_origin`, line 31: at any exact position in a supported
  call, a start recognized by the actual decFinal at the chronological table
  is retained at the same position in before ++ call.log ++ after and has
  the preceding two-arm address classification. Hypotheses: same S6', support
  and positivity; exact call-log decomposition (selects a position); decoder
  success (selects a relevant start). T is arbitrary and the decoder uses
  foldl put T (before ++ pre), retaining cached queries and all prefix work.
  Decoder success is retained, not derived. This is a list attachment result:
  neither a concrete run/provider decomposition nor equality of h.table with
  a reached execution table is proved or assumed. No acceptance premise.
- `programmed_address_origin`, line 60: every S2-programmed pair occurs in
  this call's original log and the complete concatenation, with the same
  address classification. Hypotheses: S6', the existing S2 spec contract,
  positive supported call, programmed-list membership. S2 is named by the
  brief's existing simulator contracts; it is used only for log inclusion,
  never as a uniform distribution or independence assertion.

No hypothesis asserts separation, collision containment, a KS estimate, an
origin-producing hash read, or the desired capMax split. No contract, axiom,
structure/class carrying a security conclusion, or simulator instance added.

### Validation run and reused evidence

One smallest-module compile and its three #print axioms commands ran:
`RR16-origin-1`, target AspisRRKSDomainOrigin, exit 0, wall 0:04.84,
peak RSS 4396572 KiB, swaps 0. MemoryHigh 6 GiB, MemoryMax 8 GiB,
MemorySwapMax 0, HOLD absent at launch; slot admission and cgroup receipts
retained. All three printed axiom sets are exactly
[propext, Classical.choice, Quot.sound]; no emitted external appears.
Source SHA256: 42e32c337d13f3bf375d34a9dff1dbc10cc38b375932bc7cc42683298cac0b7c.
Source revision at compile: 9b06dfc8d7f1fdfe32c50f5687ed0bb695d58058
plus the source identified by that SHA256. Exact command, LEAN_PATH, wrapper,
exit, resource data and complete theorem/axiom output are in
RR-LEAN-ROUND16-RECEIPTS.json. RR-LEAN-ROUND16-ENV.json records the pinned
four-source check, source-matched reusable lane overlay and lane footprint.
No failed compile, unchanged regression, package build, Rust/Aeneas replay or
complete manifest replay was run. This is not a formal release result.

### Remaining blocker and next concrete deliverable

S6' at AspisRRTightScope.lean:34 says only that av.1 belongs to
pubPrefix x draws.pubData ++ build x draws. It does not state the byte
constructors generating build, attach drawn labels/roots to their producing
reads, or identify an earlier producer for the leading 32-byte state of a
decoder start. The module's existing comment explicitly leaves that concrete
source grammar/provenance open. Searches of the merged Lean sources found
only the parameterized S6', not a concrete simulator/provider instance.
The two scope arms established here cannot be promoted to hash-output origin
uniqueness or off-Coll separation. Round 15's equal_output_origin needs TWO
recorded hash outputs; S6' membership supplies neither upstream origin.
Its two-read prefix result cannot silently cover all later decoder starts.

Next deliverable is the concrete call-local frame grammar and chronological
provider attaching EVERY relevant decoder start to its publicInit/row chain
or its own root/label production in the completed log. It must include cached
and rejected work and the exact final-transcript selection after x* exists.
Then backtracking off the existing total-log Coll can justify the S charge
restriction. The programmed-oracle law remains independently required before
transporting a uniform lazyMean estimate to the mixed simulator experiment.
Adding a premise directly asserting that separation or KS estimate would not
close either obligation under the proof rules.

Accordingly no actual per-query capMax split, mixed (KSFail AND fresh roots)
bound, reuse-envelope composition or Rust endpoint transport is established.
The original rust_failure_bound_oca(_six), verifier 1111/verifierCharge40 and
Q_H >= Q_P*c requirement remain unchanged. Round 15's one collision charge
6*(Q_H+Q_S+1111)^2/2^256 is reused only in its proved scope; no extra collision
term or preselected final domain is introduced. The future assembly retains
m=88 original indices: this conservatively upper-bounds the at most 66 opened
points per call from S2+. No assembly or numerical tightening occurred here.

### Complete source statements

```lean
import AspisRRTightScope
import AspisRRKSDomainBound

/-! Call-local address provenance for every concrete decoder start, retaining
its exact position in the complete log. This does not identify the hash read
that produced a leading input state: S6' alone specifies address membership. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open AspisRR.ReadScope
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment

/-- Every S entry, including cached reads and rejected work, belongs to one
of THIS call's two scope arms. No final statement has been selected here. -/
theorem call_address_origin (S : Simulator)
    (pubPrefix : Public → CallPublic → List Bytes)
    (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (av : Bytes × State) (entry : av ∈ ow.1.log) :
    av.1 ∈ pubPrefix x (drawn x h ow.1).pubData ∨
      av.1 ∈ build x (drawn x h ow.1) := by
  exact List.mem_append.mp (hs x h ow supported positive av entry)

/-- Bind the actual decoder's chronological table to an exact log position.
The table includes all preceding A/S/materialization entries. Neither an
empty-table decoder nor an isolated-call decoder is substituted for it. -/
theorem complete_log_decoder_origin (S : Simulator)
    (pubPrefix : Public → CallPublic → List Bytes)
    (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (before pre post after : List (Bytes × State)) (av : Bytes × State)
    (position : ow.1.log = pre ++ av :: post)
    (T : Table Bytes State)
    (decoded : AspisRows40.FinalStarts.decFinal av.1
      ((before ++ pre).foldl (fun tab q => put tab q.1 q.2) T) ≠ none) :
    (before ++ ow.1.log ++ after = (before ++ pre) ++ av :: (post ++ after)) ∧
    av ∈ before ++ ow.1.log ++ after ∧
    AspisRows40.FinalStarts.decFinal av.1
      ((before ++ pre).foldl (fun tab q => put tab q.1 q.2) T) ≠ none ∧
    (av.1 ∈ pubPrefix x (drawn x h ow.1).pubData ∨
      av.1 ∈ build x (drawn x h ow.1)) := by
  have entry : av ∈ ow.1.log := by
    rw [position]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨?_, ?_, decoded,
    call_address_origin S pubPrefix build drawn hs x h ow supported positive av entry⟩
  · simp only [position, List.append_assoc, List.cons_append]
  · exact List.mem_append_left _ (List.mem_append_right _ entry)

/-- Programming introduces no unlogged decoder origins under the existing
S2 contract: its original occurrence remains in the call and complete log.
No uniform law for programmed answers is inferred from this statement. -/
theorem programmed_address_origin (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (pubPrefix : Public → CallPublic → List Bytes)
    (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn) (hs2 : S2 S spec)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (before after : List (Bytes × State)) (av : Bytes × State)
    (programmed : av ∈ ow.1.programmed) :
    av ∈ ow.1.log ∧ av ∈ before ++ ow.1.log ++ after ∧
    (av.1 ∈ pubPrefix x (drawn x h ow.1).pubData ∨
      av.1 ∈ build x (drawn x h ow.1)) := by
  have entry := (((hs2 x h).2 ow supported positive).2 av programmed).1
  exact ⟨entry, List.mem_append_left _ (List.mem_append_right _ entry),
    call_address_origin S pubPrefix build drawn hs x h ow supported positive av entry⟩

#check @call_address_origin
#print axioms call_address_origin
#check @complete_log_decoder_origin
#print axioms complete_log_decoder_origin
#check @programmed_address_origin
#print axioms programmed_address_origin
end AspisRR.KSDomain
end
```

Status: target not yet established.

### Round 16 landing review

review_landing.py HEAD origin/future-version at 9f9597d8cec passed, exit 0:
one of one new Lean files has a hash-matched clean exit-0 compile, corrected
bind objects first, no admissions or raised limits, and only the three
accepted axioms. Exact output is in RR-LEAN-ROUND16-LANDING.json. The only
non-add change is this requested record append. This evidence-only follow-up
changes no Lean source and does not rerun compilation or regression.
Status: target not yet established.

## Lead review of round 16 (zk-11, 17 November 2026)

Accepted as partial progress. Proved: S6' address-scope attachment for decoder starts at exact complete-log positions, and S2 programmed-entry attachment. review_landing.py at 42774be634b: 1/1 clean. The S6' text (AspisRRTightScope.lean:13-38) has been sent verbatim to the privacy lead, so their conformance proof discharges exactly this Prop.
Assessment. The remaining RR steps (state-producing origins, full separation, the capMax split, the mixed fresh-root bound, reuse composition, Rust transport) are now blocked mainly on privacy-side items: the concrete grammar/provider and the programmed-oracle (conditional table) law. Round 17 states those remaining privacy-side obligations as exact Lean Props (ChronologicalProvider, ConditionalTableLaw and any other the chain consumes), each in one small module, so the two sides agree on one text. It also proves everything that follows from them, conditionally.
Status: target not yet established. Redirect resistance of observed proofs: not established.


## Round 17 — exact provider/law Props and conditional path separation (partial)

Status: target not yet established. **Task 2 is not complete.** This round
states six exact Prop interfaces and proves deterministic common-shape path
backtracking, its fresh-root consequence, exact provider read attachment,
whole-record posterior transport and operational reply-law transport. It also
proves decoder separation conditional on the additional, explicitly OPEN
RR-side `DecoderPaths` Prop. It does not prove the actual mixed-domain capMax
split, mixed fresh-root KS estimate, reuse composition, or the requested
per-query RR_honest bound. Q_H >= Q_P*c remains in the existing result. None
of the new interfaces is claimed instantiated by the concrete simulator.

### Baseline, fidelity and environment

Merged origin/future-version first: fast-forward c2d377e0922 to
e10591509b8f8ee153f0190bb3b16053f8cc2cad. Read /Users/dominic/ZK/AGENTS.md
completely and the worktree rules, plus accepted rounds 15 and 16. Only new
Lean modules under lean/refine and this requested append/round evidence are
changed. Rust, emitted Lean, landed model definitions and existing RR/KS
statements are unchanged. These are model/interface results, not emitted-code
refinements or claims connected to the pinned release's security target.

OLD environment: rr overlay followed by the corrected bind objects, env, x6,
pinned verifier emission, Aeneas and Mathlib; no privacy or Pool objects.
RR-LEAN-ROUND17-ENV.json records the four pinned-source hash checks, exact
bind-first path, source-matched reused lane files (53/53), and the final lane
footprint (8852 KiB). Imported objects are reused by reference. No abstract
field modules changed or required recompilation.

### Exact privacy interfaces and an additional RR obligation

Each Prop is a `def`, not an axiom, structure of security conclusions, or
instance proof. The complete modules below are the verbatim proposed texts
for the privacy lead; file hashes identify the exact compilation inputs.
They require review/instantiation, not a claim that the absent simulator
already satisfies them. In particular ChronologicalProvider requires that
materialization is genuinely present in the exact logged ordinary code; an
implementation with a different log needs a proved full-log transport. It
must not silently insert or erase entries to meet this interface.

* ChronologicalProvider states deterministic full-record log/table/budget
  conformance for one finite-tape causal implementation. It identifies
  producing reads, but by itself does not prove the provenance of an input's
  leading state, a call law, or any frame separation.
* ConditionalTableLaw is equality of arbitrary rational tests on the entire
  CallRecord at each supplied prior history/table. It is not a marginal
  uniformity claim and does not redraw saved labels after conditioning.
* OperationalRealization requires the operational simulator to use that SAME
  implementation with bind and reply projection, retaining its complete log.
  The joint distribution of campaign seeds is still an instantiation duty.
* SourcePaths attaches an annotated source site's leading state to actual
  producing reads in chronological order, a served-public encoding, and a
  root drawn by that call. Its optional path observer is DATA. It does not
  assert coverage of all decFinal starts; choosing an always-none observer
  does not solve DecoderPaths for a relevant successful decoder start.
* DecoderPaths is an additional RR-side syntactic obligation: every relevant
  successful decoder start must have a final-root producing path with the
  SAME frame suffixes as the annotated source path. It is NOT assigned to
  privacy as a new simulator-security assumption. Its concrete proof and
  the actual final-root/relevant-site observers remain open. An empty roots
  list or false relevant predicate cannot establish coverage of the actual
  classifier's event. No satisfiability/coverage instance is claimed.
* PublicHybridLaw exposes exactly the EXISTING PublicHybridDensity contract,
  by definitional alias, including A^(8 Q_P). Naming it is organization, not
  discharge. PoleSetBound, PoleAfterCommit, S1, the honest compiler identities
  and erasure/alias analysis are not proved to imply it here.

### What the new theorems establish

All statements and binders are reproduced in the complete source below;
RR-LEAN-ROUND17-FINAL.json gives each declaration's exact file:line.

* OriginPath.root_eq_of_state_eq: for two producing paths in the SAME complete
  consistent budgeted log, with a common suffix sequence and equal terminal
  states, absence of the existing total-log Coll forces equal initial roots.
  The proof backtracks symbolically through arbitrarily many frame suffixes,
  using equal_output_origin and publicInit_root_injective. Cached/repeated
  reads are allowed; no concrete recurrence is normalized.
* OriginPath.fresh_path_separation: if the source root is produced and the
  target root is not, those recorded common-shape paths have unequal terminal
  states off Coll. Public bytes may coincide. No NewStatement premise or
  choice of final domain before execution is introduced.
* Obligations.provider_read_origin: ChronologicalProvider makes every record
  entry a genuine read with the completed oracle's answer. This is a local
  read-origin theorem, not source-state grammar coverage.
* Obligations.conditional_posterior: ConditionalTableLaw transports an arbitrary
  whole-record score divided by an arbitrary Boolean cut mass. Zero-mass cuts
  use Lean's total division; probability conditioning requires positive mass.
* Obligations.operational_reply_law: ConditionalTableLaw plus OperationalRealization
  identifies the public reply law with the operational program at the SAME
  incoming table. The statement is a reply projection; no equality of
  extractor experiments is inferred from it.
* Obligations.conditional_decoder_separation: SourcePaths and DecoderPaths,
  complete-log inclusion/consistency, the first-read budget, absence of Coll,
  and freshness of all supplied target roots imply decFinal = none at every
  selected relevant call position. Complete-log inclusion and consistency are
  ordinary execution data, support/positive mass select the contract's domain,
  and freshness selects the fresh-root arm. The chronological decoder table is
  finalTable h.table (call.log.take i), not an empty or reset table.

The premises of these lemmas are exactly those explicit data/preconditions
and named obligations. The proof of separation does NOT assume separation,
a KS estimate, acceptance, NewStatement, or a capMax inequality. SourcePaths
and DecoderPaths remain unproved; the theorem must not be advertised as their
concrete source instance. No publicInit/final-root codec attachment is hidden
in publicBytes/target/roots: those are parameters requiring the stated concrete
instantiation.

### Dependency table and discharge ownership

| Named premise | Consumer | Discharger / state |
| --- | --- | --- |
| ChronologicalProvider | provider_read_origin | privacy/source implementation; OPEN |
| ConditionalTableLaw | conditional_posterior; operational_reply_law | privacy programmed-oracle/ghost law; OPEN |
| OperationalRealization | operational_reply_law | privacy operational/source join; OPEN |
| SourcePaths | conditional_decoder_separation | privacy concrete frame grammar and state-producing origins; OPEN |
| DecoderPaths | conditional_decoder_separation | RR decoder/source attachment, actual final roots and relevant-site coverage; OPEN |
| PublicHybridLaw = PublicHybridDensity | existing honest_public_campaign_transport / RR_honest_round7_split | privacy plus compiler/erasure/alias join; OPEN |
| S6' | existing call_address_origin / complete_log_decoder_origin | privacy conformance; retained, not discharged or used as state provenance |
| S2Plus | existing S2Plus_combined_readback / S2Plus_installs | privacy completion conformance; retained |
| PoleSetBound | future PublicHybridLaw derivation | privacy/algebra pole analysis; no new consumer proof |
| PoleAfterCommit | future PublicHybridLaw derivation | privacy source-order analysis; no new consumer proof |
| HonestCompilerIdentities | future PublicHybridLaw derivation | compiler/privacy source-to-model join; retained informal name |
| complete first-read budget | root_eq_of_state_eq / conditional_decoder_separation | source accounting, with all materialization/rejected work; OPEN concrete instance |
| consistency / full-log inclusion | same separation lemmas | execution realization; provider_read_origin handles local read answers only |
| fresh target roots / produced source root | fresh_path_separation / conditional_decoder_separation | root-split branch and concrete produced-root observer |

A search of the merged Lean source found HonestCompilerIdentities only in the
comment in AspisRRRootSplit.lean:78, not as a Lean declaration. This round does
not invent an instance or claim to consume a nonexistent definition. Its exact
compiler identity text still needs the owning lane's declaration.

### Why the conditional probability chain remains unfinished

The existing weighted first-read bound uses a causal decoder and a charge
fixed before each oracle answer. decFinal recognizes S's own transcript starts
as well as a final fresh-root domain. Separating the starts RELEVANT to a
post-selected final root does not set ALL S decoderFirstWeight entries to zero.
An unrestricted replacement of that ledger by a post-run gated ledger would
be a new probability argument, not a consequence of split_charge_le or of
SourcePaths. This round does not make that replacement. The causal
classifier/decoder transport preserving the final fresh-root event is still
an RR proof task; no Prop simply asserting the desired capMax or KS bound
has been added to conceal it.

Similarly the exact source event's inclusion in the existing finite reuse
coverage/preimage envelope is still open. S2Plus does not establish conditional
uniformity of a saved label after publishing its root, and a marginal Q22
sampler assertion would not close that gap. The m=88 original-index pullback,
the Q_H+1 final-candidate allowance, the global label/preimage charge and ONE
kappa over all Q_H+Q_P*c+1111 reads remain the required assembly. No envelope
or security figure is claimed for the actual experiment in this round.

Therefore the old root split and public transport are reused only as proved,
with their actual masses/premises visible. Neither the mixed fresh-root KS
bound nor reuse composition nor final per-query RR_honest is proved here.
The original Rust KS transport, 1111, verifierCharge40 and numerical rows are
unchanged. No Q_H >= Q_P*c removal, source-to-model refinement, or release
security claim is made. Next deliverables: instantiate source paths and prove
DecoderPaths for the actual final classifier, then prove the causal mixed
weighted-hit transport and the reuse event/law inclusion before composition.

### Validation and failed attempts

RR-LEAN-ROUND17-RECEIPTS.json contains every launch: exact command, full
LEAN_PATH, source revision plus source hash, exit, wall time, peak RSS, swaps,
cgroup cap/admission and complete #check/#print axioms output. Each launch
checked HOLD immediately before FV_CAP_G=8 fv_slot.sh. At most one RR scope
ran at a time; all caps were MemoryHigh=6 GiB, MemoryMax=8 GiB, swap=0. No
limits were raised, no memory failure occurred, and no package-wide, frozen
manifest, Rust, Aeneas or unchanged regression ran.

Two local proof failures are retained: RR17-path-1 missed the AspisR1 namespace
for Coll; RR17-consequences-1 used reserved token prefix as a local name.
They were source-corrected before dependent compiles. Their error-generated
sorryAx diagnostic outputs are NOT clean proofs or landed source constructs.
Every committed source has a hash-matched exit-0 compile; all SIX final new
theorem axiom sets are exactly [propext, Classical.choice, Quot.sound], with no
emitted external. New Prop-only modules contain definitions, no axioms.

| Target | Successful attempt | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- |
| AspisRRObligationChronologicalProvider | RR17-provider-1 | 0:03.51 | 4379344 | 0 |
| AspisRRObligationConditionalTableLaw | RR17-law-1 | 0:02.99 | 4379348 | 0 |
| AspisRRObligationOperationalRealization | RR17-operational-1 | 0:03.84 | 4377016 | 0 |
| AspisRRObligationSourcePaths | RR17-source-paths-1 | 0:04.35 | 4376968 | 0 |
| AspisRRObligationDecoderPaths | RR17-decoder-paths-1 | 0:03.90 | 4377036 | 0 |
| AspisRRObligationPublicHybridLaw | RR17-public-law-1 | 0:03.16 | 4378292 | 0 |
| AspisRROriginPath | RR17-path-2 | 0:03.97 | 4386264 | 0 |
| AspisRRProviderConsequences | RR17-consequences-2 | 0:05.34 | 4383172 | 0 |

### Verbatim modules, hashes and declaration locations

#### AspisRRObligationChronologicalProvider.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationChronologicalProvider.lean`. SHA256 of complete UTF-8 file:
`f89e426587c3bbb641526d23e6bd57521ef6b3b0fc3a665faaf8b960d6760d0d`.

Declarations: `ChronologicalProvider` :19.

```lean
import AspisRRS2Plus
import AspisRRLazyContext

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8PairedCommitment

/-- Privacy must supply one causal, finite-tape call implementation whose
ordinary reads include EVERY materialization and rejected/cached read. For
all incoming histories and oracle completions, the returned CallRecord must
contain exactly those reads and their reached table. Thus every recorded
state has its producing read; no hidden oracle-dependent external tape is
allowed. This is deterministic conformance, not the probability-law join.
The same code must be used in ConditionalTableLaw and OperationalRealization.
The per-call c budget includes the entire ordinary read list. -/
def ChronologicalProvider (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) : Prop :=
  0 < n ∧ ∀ t x h H,
    let r := eval (complete h.table H) (code t x h)
    r.2.log = r.1 ∧
    r.2.table = AspisRR.LazyContext.finalTable h.table r.1 ∧
    r.1.length ≤ c
end AspisRR.Obligations
end
```

#### AspisRRObligationConditionalTableLaw.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationConditionalTableLaw.lean`. SHA256 of complete UTF-8 file:
`750de4f471fd9751e794f3f2341c9e8909cd5d662a5509655e8f22f215dc3991`.

Declarations: `ConditionalTableLaw` :16.

```lean
import AspisRRObligationChronologicalProvider

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling

/-- Privacy must prove equality of the WHOLE joint call law at every supplied
prior table, including saved labels carried by the record, bottom, conflicts,
programming, and rejected work. Tests are arbitrary rational functions of the
complete record; they may select a cut before any adaptive continuation.
Previously exposed coordinates are not redrawn. n and code are the SAME
finite-tape causal provider as in ChronologicalProvider. This obligation does
not assert independence after conditioning, or any KS/security estimate. -/
def ConditionalTableLaw (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) : Prop :=
  ∀ x h (f : CallRecord → ℚ),
    ((S x h).map (fun ow => ow.2 * f ow.1)).sum =
      mean (fun t : Fin n => lazyMean (code t x h) h.table (fun r => f r.2))
end AspisRR.Obligations
end
```

#### AspisRRObligationOperationalRealization.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationOperationalRealization.lean`. SHA256 of complete UTF-8 file:
`d8c80e41dd11b640c3d9e50f216f53fc2d1cc367a2d10e811ebd300592385f78`.

Declarations: `OperationalRealization` :13.

```lean
import AspisRRObligationConditionalTableLaw

set_option autoImplicit false
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Privacy must identify the operational simulator used by the RR hybrids
with the reply projection of the SAME full-record code in the provider and
conditional table law. bind retains every ordinary read in order, including
materialization and rejected work. Equality of replies alone is insufficient.
The campaign tape still needs its stated independent uniform call seeds. -/
def OperationalRealization (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (sim : Fin n → Public → History → Program Bytes State Reply) : Prop :=
  ∀ t x h, sim t x h = bind (code t x h) (fun r => .done r.reply)
end AspisRR.Obligations
```

#### AspisRRObligationSourcePaths.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationSourcePaths.lean`. SHA256 of complete UTF-8 file:
`45edfe0732ff60b9bf37f586779ae46ac8471de7c4ddf50f6cfe7f657a3484ab`.

Declarations: `SourcePaths` :19.

```lean
import AspisRROriginPath
import AspisRRTightScope

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.ReadScope AspisRR.OriginPath

/-- Privacy must attach each annotated transcript-state source site to its
actual publicInit/root and chronological frame-producing reads. path is DATA
from the concrete source grammar: (root, reverse chronological suffixes).
It must not be synthesized from the final adversarial statement. Every path
read precedes the annotated read; labels/roots are this call's draws. This
Prop does not claim that all decFinal starts are annotated: decoder/source
coverage and equal-shape attachment of a final transcript remain RR proof
obligations. publicBytes must be the actual served-public byte encoding. -/
def SourcePaths (S : Simulator) (publicBytes : Public → Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (path : Public → History → CallRecord → Nat → Option (State × List Bytes)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ H,
    (∀ av ∈ h.log ++ ow.1.log, av.2 = H av.1) →
    ∀ i av root suffixes,
      ow.1.log[i]? = some av → path x h ow.1 i = some (root,suffixes) →
      root ∈ (drawn x h ow.1).roots ∧
      Recorded H (h.log ++ ow.1.log.take i) (publicBytes x) root suffixes ∧
      av.1.take 32 = bytes (state H (publicBytes x) root suffixes)
end AspisRR.Obligations
end
```

#### AspisRRObligationDecoderPaths.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationDecoderPaths.lean`. SHA256 of complete UTF-8 file:
`3d28d9aa8eb6776be766360a2ec577cf32b838029fae2293d06efc04806d4a80`.

Declarations: `DecoderPaths` :18.

```lean
import AspisRRObligationSourcePaths

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
open AspisRR.OriginPath

/-- RR-side decoder/source attachment, NOT a privacy security assumption.
For each relevant selected S start, decFinal's success at the chronological
table must attach to an actual final-root path with the same byte suffixes
as the source site's annotation. roots must be exactly the three committed
roots of the final parsed proof; target must be its encoded public statement.
relevant must cover precisely the starts consumed by the final classifier.
This Prop states producing-read syntax, not separation or a probability bound.
It is an additional OPEN RR proof obligation; SourcePaths does not imply it. -/
def DecoderPaths (H : Bytes → State) (log : List (Bytes × State))
    (h : History) (call : CallRecord) (target : Bytes) (roots : List State)
    (path : Nat → Option (State × List Bytes)) (relevant : Nat → Prop) : Prop :=
  ∀ i av, relevant i → call.log[i]? = some av →
    AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (call.log.take i)) ≠ none →
    ∃ sourceRoot targetRoot suffixes,
      path i = some (sourceRoot,suffixes) ∧ targetRoot ∈ roots ∧
      Recorded H log target targetRoot suffixes ∧
      av.1.take 32 = bytes (state H target targetRoot suffixes)
end AspisRR.Obligations
end
```

#### AspisRRObligationPublicHybridLaw.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationPublicHybridLaw.lean`. SHA256 of complete UTF-8 file:
`d59bfddc117420d441891faca7650e74cb01d626e9aa1ff499b2f35495e123f0`.

Declarations: `PublicHybridLaw` :17.

```lean
import AspisRRHonestChain

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Operational

/-- Privacy's public hybrid join, with exactly the existing PublicHybridDensity
quantifiers and pole exponent. This is an interface alias, not a discharge.
The privacy proof must derive it from the per-history simulator comparison,
PoleSetBound, PoleAfterCommit, honest compiler identities, and public erasure/
alias analysis, including bottom and rejected histories. Neither those named
premises nor ConditionalTableLaw alone imply this inequality. -/
def PublicHybridLaw {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]
    (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (δ : ℚ) (εSim εErase εAlias : Nat → ℚ) : Prop :=
  PublicHybridDensity cap sample entry sim nc pc D d adv δ εSim εErase εAlias
end AspisRR.Obligations
end
```

#### AspisRROriginPath.lean

File: `docs/research/future-version/lean/refine/AspisRROriginPath.lean`. SHA256 of complete UTF-8 file:
`11f94a074ffac3d5f3ae2c0e305f978b3f891fb9c27ea254bd5ec1f47ae02661`.

Declarations: `state` :14, `reads` :18, `Recorded` :26, `root_eq_of_state_eq` :33, `fresh_path_separation` :66.

```lean
import AspisRRKSDomainPrefix

/-! Symbolic state-producing paths. Suffixes are in reverse chronological
order. This records actual hash reads, rather than address membership. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.OriginPath
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.RawTranscriptFrameBytes

def state (H : Bytes → State) (pub : Bytes) (root : State) : List Bytes → State
  | [] => H (publicInit pub root)
  | suffix :: rest => H (bytes (state H pub root rest) ++ suffix)

def reads (H : Bytes → State) (pub : Bytes) (root : State) :
    List Bytes → List (Bytes × State)
  | [] => [(publicInit pub root, H (publicInit pub root))]
  | suffix :: rest => reads H pub root rest ++
      [(bytes (state H pub root rest) ++ suffix, state H pub root (suffix :: rest))]

/-- All producing reads occur in order, before the selected decoder start.
Sublist retains duplicate/cached reads and permits intervening rejected work. -/
def Recorded (H : Bytes → State) (log : List (Bytes × State))
    (pub : Bytes) (root : State) (suffixes : List Bytes) : Prop :=
  (reads H pub root suffixes).Sublist log

/-- Full symbolic backtracking through any common frame-suffix sequence.
This does not identify the sequence decoded by decFinal; that attachment is
separate from the privacy-side production of the source path. -/
theorem root_eq_of_state_eq {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (own target : Bytes) (ownRoot targetRoot : State) (suffixes : List Bytes)
    (ho : Recorded H r.1 own ownRoot suffixes)
    (ht : Recorded H r.1 target targetRoot suffixes)
    (equal : state H own ownRoot suffixes = state H target targetRoot suffixes) :
    ownRoot = targetRoot := by
  induction suffixes with
  | nil =>
    have origins := AspisRR.KSDomain.equal_output_origin iv Q H r consistent budget outside
      (publicInit own ownRoot, H (publicInit own ownRoot))
      (publicInit target targetRoot, H (publicInit target targetRoot))
      (ho.subset List.mem_cons_self) (ht.subset List.mem_cons_self) equal
    exact AspisRR.KSDomain.publicInit_root_injective own target ownRoot targetRoot origins
  | cons suffix rest ih =>
    have origins := AspisRR.KSDomain.equal_output_origin iv Q H r consistent budget outside
      (bytes (state H own ownRoot rest) ++ suffix, state H own ownRoot (suffix :: rest))
      (bytes (state H target targetRoot rest) ++ suffix, state H target targetRoot (suffix :: rest))
      (ho.subset (List.mem_append_right _ List.mem_cons_self))
      (ht.subset (List.mem_append_right _ List.mem_cons_self)) equal
    have states : state H own ownRoot rest = state H target targetRoot rest :=
      AspisRR.ReadScope.bytes_injective (List.append_cancel_right origins)
    apply ih
    · exact (List.sublist_append_left _ _).trans ho
    · exact (List.sublist_append_left _ _).trans ht
    · exact states

/-- A fresh root cannot share the end of a recorded common-shape source path.
No NewStatement premise, preselected final statement, or second collision
charge is used. The paths may be selected after the whole run. -/
theorem fresh_path_separation {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (produced : List State) (own target : Bytes) (ownRoot targetRoot : State)
    (suffixes : List Bytes) (producedRoot : ownRoot ∈ produced)
    (fresh : targetRoot ∉ produced)
    (ho : Recorded H r.1 own ownRoot suffixes)
    (ht : Recorded H r.1 target targetRoot suffixes) :
    state H own ownRoot suffixes ≠ state H target targetRoot suffixes := by
  intro equal
  exact fresh ((root_eq_of_state_eq iv Q H r consistent budget outside
    own target ownRoot targetRoot suffixes ho ht equal) ▸ producedRoot)

#check @root_eq_of_state_eq
#print axioms root_eq_of_state_eq
#check @fresh_path_separation
#print axioms fresh_path_separation
end AspisRR.OriginPath
end
```

#### AspisRRProviderConsequences.lean

File: `docs/research/future-version/lean/refine/AspisRRProviderConsequences.lean`. SHA256 of complete UTF-8 file:
`03857eaf3150837d870ecafa78338461e427cbc928f5780d55cfa2a353e4693d`.

Declarations: `conditional_posterior` :16, `operational_reply_law` :31, `provider_read_origin` :47, `conditional_decoder_separation` :62.

```lean
import AspisRRObligationOperationalRealization
import AspisRRObligationDecoderPaths

/-! Consequences of the exact privacy-side contracts. No final-domain hit
localization or mixed KS estimate is hidden in a contract here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling

/-- Arbitrary posterior test, including zero-mass cuts using total division.
There is no resampling or independence assertion after observing the cut. -/
theorem conditional_posterior (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (law : ConditionalTableLaw S n code) (x : Public) (h : History)
    (gate : CallRecord → Bool) (score : CallRecord → ℚ) :
    ((S x h).map (fun ow => ow.2 * (if gate ow.1 then score ow.1 else 0))).sum /
      ((S x h).map (fun ow => ow.2 * (if gate ow.1 then (1 : ℚ) else 0))).sum =
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then score r.2 else 0))) /
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then (1 : ℚ) else 0))) := by
  rw [law x h (fun r => if gate r then score r else 0),
    law x h (fun r => if gate r then (1 : ℚ) else 0)]

/-- The public operational reply has exactly the projected call law, under
the same incoming table. The operational program retains its internal reads. -/
theorem operational_reply_law (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (law : ConditionalTableLaw S n code)
    (realization : OperationalRealization n code sim)
    (x : Public) (h : History) (f : Reply → ℚ) :
    ((S x h).map (fun ow => ow.2 * f ow.1.reply)).sum =
      mean (fun t : Fin n => lazyMean (sim t x h) h.table (fun r => f r.2)) := by
  rw [law x h (fun r => f r.reply)]
  apply mean_congr
  intro t
  rw [realization t x h, AspisRR.LazyContext.bind_law]
  rfl

/-- A producing read is present in the exact operational record, and its
answer is the actual completed oracle's answer, including cached reads. -/
theorem provider_read_origin (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (provider : ChronologicalProvider n c code)
    (t : Fin n) (x : Public) (h : History) (H : Bytes → State)
    (av : Bytes × State)
    (entry : av ∈ (eval (complete h.table H) (code t x h)).2.log) :
    av ∈ (eval (complete h.table H) (code t x h)).1 ∧
      av.2 = complete h.table H av.1 := by
  have logged := (provider.2 t x h H).1
  rw [logged] at entry
  exact ⟨entry, FS.eval_consistent _ _ av entry⟩

/-- Conditional full-path separation at every relevant annotated S start.
The source and final-path attachments are separate obligations. All source
and target producing reads are in the SAME complete collision event. -/
theorem conditional_decoder_separation {O : Type} (iv : State) (Q : Nat)
    (S : Simulator) (publicBytes : Public → Bytes)
    (drawn : Public → History → CallRecord → AspisRR.ReadScope.Draws)
    (path : Public → History → CallRecord → Nat → Option (State × List Bytes))
    (source : SourcePaths S publicBytes drawn path)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ AspisR1.BinCombinedMerkleCollision.Coll iv Q r)
    (complete : (h.log ++ ow.1.log).Sublist r.1)
    (target : Bytes) (roots : List State) (relevant : Nat → Prop)
    (decoder : DecoderPaths H r.1 h ow.1 target roots (path x h ow.1) relevant)
    (fresh : ∀ root ∈ roots, root ∉ (drawn x h ow.1).roots)
    (i : Nat) (av : Bytes × State) (selected : relevant i)
    (position : ow.1.log[i]? = some av) :
    AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) = none := by
  by_contra decoded
  obtain ⟨sourceRoot, targetRoot, suffixes, annotation, targetMem, targetPath, targetState⟩ :=
    decoder i av selected position decoded
  obtain ⟨sourceMem, sourcePath, sourceState⟩ := source x h ow supported positive H
    (fun q hq => consistent q (complete.subset hq)) i av sourceRoot suffixes position annotation
  have recordedPrefix : (h.log ++ ow.1.log.take i).Sublist r.1 :=
    ((List.Sublist.refl h.log).append (List.take_sublist i ow.1.log)).trans complete
  have equal : AspisRR.OriginPath.state H (publicBytes x) sourceRoot suffixes =
      AspisRR.OriginPath.state H target targetRoot suffixes :=
    AspisRR.ReadScope.bytes_injective (sourceState.symm.trans targetState)
  have rootsEqual := AspisRR.OriginPath.root_eq_of_state_eq iv Q H r consistent budget
    outside (publicBytes x) target sourceRoot targetRoot suffixes
    (sourcePath.trans recordedPrefix) targetPath equal
  exact fresh targetRoot targetMem (rootsEqual ▸ sourceMem)

#check @conditional_posterior
#print axioms conditional_posterior
#check @operational_reply_law
#print axioms operational_reply_law
#check @provider_read_origin
#print axioms provider_read_origin
#check @conditional_decoder_separation
#print axioms conditional_decoder_separation
end AspisRR.Obligations
end
```

The PublicHybridLaw alias unfolds to the following UNCHANGED declaration in
AspisRRHonestChain.lean:20 (imported source SHA256 c353e22847d326d3c090a68266b3435fcf517201f5c5e4c9717aaea7970b9484):

```lean
def PublicHybridDensity (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (δ : ℚ) (εSim εErase εAlias : Nat → ℚ) : Prop :=
  ∀ j < cap, ∀ f : PublicRecord → ℚ, Bounded f →
    mean (fun t => lazyMean (H j sample entry sim (nc t) (pc t) D d adv)
      (fun _ => none) (fun r => f (publicRecord r))) ≤
    poleFactor δ ^ 8 *
      (mean (fun t => lazyMean (H (j+1) sample entry sim (nc t) (pc t) D d adv)
        (fun _ => none) (fun r => f (publicRecord r))) +
        εSim j + εErase j + εAlias j)
```

Status: target not yet established.

### Round 17 landing review and handoff

review_landing.py HEAD origin/future-version at f2b916a1280 passed, exit 0:
8/8 new Lean files have source-hash-matched clean bind-first compiles, no
unsound source constructs, raised limits or missing source hashes. The only
non-add change is this requested record append. RR-LEAN-ROUND17-LANDING.json
retains the exact command/output. The three error-generated sorryAx audit
lines belong only to retained failed attempts; no exit-0 committed source
shows sorryAx. All six final new theorem audits have only the three accepted
axioms. This evidence-only follow-up changes no Lean and reruns no build.

Established: exact Prop interfaces, general recorded-path backtracking,
fresh-path separation, provider read attachment, posterior/reply-law transport,
and selected decoder separation conditional on the new OPEN DecoderPaths
obligation. Not established: actual provider/codec/site instances, the causal
capMax/mixed fresh-root KS transport, reuse composition, final per-query
RR_honest bound, or Rust transport. Q_H >= Q_P*c remains. Next deliverable is
the actual final-classifier DecoderPaths proof and causal restricted-hit
transport, followed by the reuse law/event join. No source-refinement or
release claim is made.
Status: target not yet established.

## Lead review of round 17 (zk-11, 17 November 2026)

Accepted as partial progress. It adds six exact obligation Props in their own modules (AspisRRObligation*: ChronologicalProvider, ConditionalTableLaw, OperationalRealization, SourcePaths, DecoderPaths, PublicHybridLaw), recorded verbatim with hashes, and conditional path-separation proofs (provider_read_origin, conditional_posterior, operational_reply_law, conditional_decoder_separation). review_landing.py at f78e622de60: 8/8 clean.
NOT done: the vacuity repair added to the host note while this round ran. That covers fixing S6', S3, S2Plus, PoleSetBound, PoleAfterCommit and S4 over concrete source definitions, adding DrawsFresh and DrawsCausal, and the violator and joint-satisfier lemmas. The record itself says "No satisfiability/coverage instance is claimed" for the new Props. So these six new Props must ALSO pass the same check before they are sent to the privacy lead as obligations: each needs a violator lemma, and the set needs a joint satisfier (a toy, or a named conformance theorem). Until then they are drafts, not obligations.
The per-query RR_honest bound remains unproved, so Q_H ≥ Q_P·c stays.
Next (round 18): the vacuity repair and guard table for ALL simulator-side Props, old and new; then resume the capMax/mixed-KS transport.
Status: target not yet established. Redirect resistance of observed proofs: not established.


## Round 18 — partial vacuity repair and execution guards (incomplete)

Status: target not yet established. This round does **not** fulfill the full
round-18 brief. In particular the ALL-Props guard table has open rows, the
joint toy covers six properties only, and most source-dependent consumers
have not been rerouted. The remaining source definitions are unfinished work;
no theorem that those definitions are impossible is asserted.

### Inputs, scope and environment

Merged origin/future-version by fast-forward from 0f573ffb117 to
6801ef65447fb15b67ab28f12aa8145dd655b86d before editing or compiling. Read
/Users/dominic/ZK/AGENTS.md completely, the landed correction in
RR-LEAN-20261116.md and ONE-TRANSACTION-GAME 12.8, and the complete host
p0/rr/LEAD-NOTES.md. The latter is retained verbatim and hashed in
RR-LEAN-ROUND18-ENV.json. Its vacuity, violator and joint-satisfiability
rulings remain binding; the open rows below have NOT passed those rulings.

All new Lean is confined to new AspisRRObligation* modules. No landed Lean,
Rust, emission, Aeneas library, key or account was changed. Client source
citations were read with git show at ea976ef67b607cd4895de3663cc24d4e05965f87;
these are not attributed to the verifier emission pin. check_env.sh rechecked
all four pinned emission hashes successfully. Fifty-three unchanged RR source
files hash-match the host lane sources; their existing objects were reused
by reference. No cold dependency build or package/full-manifest replay ran.

The environment is the OLD verifier environment with the mandatory bind-first
correction: W/p0/rr/objs:$(cat W/p0/lead/lean_path_verifier_bind.txt), not the
pre-correction lean_path_verifier.txt. Full paths are in every compile receipt.
Each launch checked p0/HOLD, then used FV_CAP_G=8 fv_slot.sh in a single scope
with MemoryHigh=6 GiB, MemoryMax=8 GiB and MemorySwapMax=0. There was never
more than one lane compile scope running. Admission logs record the host
reservations and available memory. No large build, arithmetic elimination,
SBF rebuild or generated certificate was launched.

### What is established

* Fixed byte constructors: H(PB)'s input, precommit binding with version 1,
  this call's digest and public nonce, the two literal little-endian fingerprint
  words, salted leaves, binary nodes, semantic start/absorption, opening
  absorption, squeeze and advance. These are source-reading/model helpers,
  **not** an exhaustive footprint or a causal provenance theorem.
* A fixed coordinate opening schedule: C1 and C2 at u, folded at u/4. Its
  cardinality is at most 3|U|, hence 66 when |U| <= 22. The scanner-bound
  hypothesis is retained; this does not identify the reached source scanner,
  completion observer, address set or serialized proof bytes.
* S3Fixed fixes the raw challenge grammar to state32 || 01 and retains old
  S3's full causal uniform-ROM realization. It additionally states support
  non-programming explicitly. That conjunct is a NEW retained conformance
  requirement; this round does not prove it follows from the old signed-list
  event law, nor that the source simulator meets it. The no-programming
  consumer is only projection of that requirement, not a privacy proof.
  Its concrete challenge-programming violator fails. It retains its programmed
  pair in the log, preserves prior entries, installs only if absent, and flags
  cached conflicts; failure is proved by its deliberate challenge write.
* S1Fixed pins delta = 856*c/N, N=2^256, q=(2^31-1)^4,
  c=(N+q-1)/q. Proved 0 <= delta < 1 by small (256-bit) integer arithmetic.
  Real, reachability and epsilon remain explicit inputs, as in old S1. This
  numerical pin does not supply their source instances or the Rspend+/ModelRel
  domain join. The toy uses every history, epsilon zero and an explicit abort
  Real. It makes no statement about client Real.
* ChronologicalProviderFixed retains the original positive-tape causal-code
  contract. ConditionalTableLawFixed independently requires positive n and
  normalized nonnegative S laws. OperationalRealizationFixed independently
  requires positive n. Their three consumer theorems are rerouted below.
  The causal code is still explicit data awaiting its concrete source instance.
* ONE joint toy, abort_joint_six_fixed, satisfies S1Fixed (toy Real, all
  histories, epsilon zero), S3Fixed, S5, ChronologicalProviderFixed,
  ConditionalTableLawFixed and OperationalRealizationFixed. Its tape has one
  element; it preserves the incoming table and performs no reads/programming.
  It is not a joint satisfier for all requested round-18 Props.
* Formal diagnostics for old interfaces: any S can satisfy old S6' by building
  allowed labels from its completed log; SourcePaths accepts an always-None
  annotation; DecoderPaths accepts an always-False relevant predicate; free S4
  publication can be reply; S1 with empty reachability imposes no comparison;
  OperationalRealization can always be met by choosing sim to be code's
  projection; ConditionalTableLaw alone accepts an empty law with n=0.
  The last escape does NOT apply to the old joint pair with the SAME positive
  n supplied by ChronologicalProvider. The operational projection diagnostic
  does not invalidate the equality join when BOTH programs are source-fixed.

### Guard table — every requested simulator-side property

The namespace for new guards/toys is AspisRR.Fixed. "Open" means there is no
claimed guard or satisfier for the required fixed form, not a passed row.
SIM-CONFORMANCE.md references are local reading/model evidence, not landed
source conformance theorems. No absent theorem is assigned an invented name.

| Prop | Violator lemma | Satisfier | Current status / commit |
|---|---|---|---|
| S1Fixed | empty_simulator_fails_S1Fixed (valid-domain x,w supplied) | abort_satisfies_S1Fixed; abort_joint_six_fixed, toy Real only | New model guards; actual privacy S1 and nontrivial epsilon remain pending. Local conformance note G:88-90 row is pending; no matching theorem found. |
| S3Fixed | challenge_programmer_fails | abort_satisfies_S3Fixed; abort_joint_six_fixed | New model guards. Source complete causal realization pending. Local DefinitionLaw.stagewise_no_programming proves a smaller syntactic property, not this Prop. |
| S5 (already no free observers) | wrong_statement_fails_S5 (valid-domain x,w and a different reply statement supplied) | abort_satisfies_S5; abort_joint_six_fixed | New model guards; source simulator instance pending. |
| S2 (programming spec law) | Open for a source-fixed spec | Open for a source-fixed spec | The arbitrary spec projection is still contentless. Original no-overwrite/log/fresh-or-conflict clauses retain content. No uniform joint law supplied. |
| S6PrimeFixed / S6'Fixed | Open; required fixed Prop not declared | Open | Grammar constructors only. Fixed whole footprint, call metadata and draws observer not supplied. Old all-S counterexample is old_scope_all_simulators, NOT a guard for a repaired Prop. |
| DrawsFresh | Open; required Prop not declared | Open | Needs actual draw/received-answer provenance and explicit pre-call guessing charge; no zero charge or unit allowance substituted. Local FreshTranscript remains pending. |
| DrawsCausal | Open; required Prop not declared | Open | Needs same call randomness/answers and no earlier-query dependence; not inferred from a completed log. |
| S2PlusFixed | Open; required Prop not declared | Open | openingSchedule is fixed at coordinate level only. Exact completion/save/install observer and source schedule/address pullback still missing. StagewiseS2.stage_invariant and committed_label_installed at local 17fda3f3558 are smaller model evidence, not this instance. |
| PoleSetBoundFixed | Open; required Prop not declared | Open | Emitted/model witness-to-slot set attachment not supplied. Keep 856. Local refusal/conformance emitted PoleSetBound row is pending; no matching conformance theorem found. |
| PoleAfterCommitFixed | Open; required Prop not declared | Open | host_semantic.rs:322-327,484-487 and r1_wire.rs:300-314,335-337 are source ordering readings, not fixed chronological observers. No isPole=False substitute. |
| S4Fixed | Open; required Prop not declared | Open | Actual published-bytes observer/G-BROADCAST not supplied. CallRecord has reply/table/log/programmed/conflict, not an independent publication event. Choosing reply again would repeat the identified defect. |
| ChronologicalProviderFixed | missing_read_fails_provider_fixed | abort_joint_six_fixed | Original typed causal-code contract retained. Source provider still pending; old round-17 statement at 6801ef65447, new guards here. |
| ConditionalTableLawFixed | wrong_conflict_fails_law_fixed; empty_tape_fails_law_fixed | abort_joint_six_fixed | Positive tape and IsLaw added explicitly; source conditional joint law pending. |
| OperationalRealizationFixed | extra_read_fails_operational_fixed | abort_joint_six_fixed | Positive tape added explicitly; same source code/sim identity still pending. |
| SourcePathsFixed | Open; required Prop not declared | Open | old_source_paths_none demonstrates absent coverage. publicBytes, draws and source annotation/coverage need fixed source definitions. No choice of empty annotation is promoted to conformance. |
| DecoderPathsFixed | Open; required Prop not declared | Open | old_decoder_paths_irrelevant demonstrates missing selection attachment. Need final parsed proof roots, actual public bytes and exact classifier-selected indices. |
| PublicHybridLawFixed | Open; required Prop not declared | Open | Must pin delta and source hybrid family/error terms. Free error budgets expose weak bounds; they are not proofs of a useful error. The public law must still be derived from the source-fixed per-history comparison, not asserted through a renamed alias. |

### Consumer inventory and rerouting

New rerouted consumer theorems in AspisRRObligationExecutionFixed:

| Before | New theorem | Premise change |
|---|---|---|
| Obligations.provider_read_origin | Fixed.provider_read_origin_fixed | ChronologicalProviderFixed, definitionally the old contract |
| Obligations.conditional_posterior | Fixed.conditional_posterior_fixed | ConditionalTableLawFixed; SAME posterior formula; positive tape and IsLaw now required |
| Obligations.operational_reply_law | Fixed.operational_reply_law_fixed | SAME S, n, code and sim; ConditionalTableLawFixed plus OperationalRealizationFixed |

S3's new support consumer is Fixed.S3Fixed_no_challenge_programming. No old
source consumer used a fixed challenge predicate before this change. It does
not establish the source instance. There is no rerouting claim for any other
consumer. In particular these remain open:

* ReadScope.tightened_separation and tightened_programming_separation;
* KSDomain.call_address_origin, complete_log_decoder_origin and
  programmed_address_origin;
* S2Plus_implies_S2, S2Plus_installs and S2Plus_combined_readback;
* Obligations.conditional_decoder_separation (both source and decoder Props);
* HybridObligation and PublicHybridLaw's source hybrid interface (definitions,
  not discharged consumer theorems).

PoleSetBound and PoleAfterCommit have no direct AspisRR theorem consumers
that instantiate their Prop-valued definitions. PublicErasureCut.fresh_chi_pole_mass
uses an explicit supplied finite-set cardinal bound, not an emitted pole-set
instance. That generic counting theorem is unchanged and supplies no missing
source instance.

### Hypotheses and limits

The complete statements are reproduced verbatim below with file/line indices.
All quantified simulator/code/history/oracle/record data remain visible.
No new axiom, emission contract, PlatformWord64 premise, acceptance premise,
or structure carrying a desired theorem was introduced.

* openingSchedule_66 retains U.card <= 22: the successful source scanner
  bound named by this brief. It is conditional counting, not a scanner refinement.
* The S1 and S5 failure tests retain LiteralProtocol.relation x w, the named
  valid-input precondition, to exhibit a test inside the interface's own domain.
  S5 additionally takes the concrete wrong-statement output and its inequality.
  These are diagnostic inputs, not source conformance premises.
* The old S1-unreachable diagnostic takes 0 <= delta < 1. It specifically
  exhibits why an actual reachability instance remains necessary.
* The new consumer theorems retain the named execution/law Props; they prove
  only their stated conditional consequences. No premise is discharged by
  packaging it in a Fixed-named definition.
* S3Fixed's support safety conjunct is added and retained explicitly. No
  source-side closure, ordinary-ROM coupling for programmed leaves, freshness,
  erasure, mixed KS, capMax or security probability claim follows here.

### Validation receipts

Every compile used lean -j1 -M7000 -DElab.async=false, under fv_slot.sh, with
source SHA256, source revision, full LEAN_PATH and #print axioms in
RR-LEAN-ROUND18-RECEIPTS.json. All final printed axiom sets are subsets of
{propext, Classical.choice, Quot.sound}; no external emission axiom occurs.
RR18-grammar-1 failed on an ambiguous Byte name; the source was changed to
Fin 256 and RR18-grammar-2 succeeded. The failed receipt is preserved,
including its elaboration-generated sorryAx; it is not final evidence.
Later focused compiles reflect changed source, not unchanged regression runs.

| Final target | Attempt | Exit | Wall | Peak RSS KiB | Swap | SHA256 |
|---|---|---|---|---|---|---|
| AspisRRObligationS3Fixed | RR18-s3-2 | 0 | 0:03.81 | 4390716 | 0 | 7089bc0732fc12ef44436f5ccf28530d5ac92370340f4e0a1ff006ad3dc30bde |
| AspisRRObligationConcreteGrammar | RR18-grammar-2 | 0 | 0:03.38 | 4390376 | 0 | 8dd8463d312fd58b90da8c8baa0b21d229c039542fb25c19cf23d49c83d2528c |
| AspisRRObligationVacuityAudit | RR18-vacuity-2 | 0 | 0:03.54 | 4382996 | 0 | 9a8cf274f3f07c5811dc28853fd334b292fc7c82878565e57c9e3dbf7c2f81e1 |
| AspisRRObligationS1Fixed | RR18-s1-1 | 0 | 0:04.15 | 4397208 | 0 | 181bb8558e8a234305223b1310986e6e4782fea6f39c2fbd1fdc15c3e60ed90e |
| AspisRRObligationProviderGuards | RR18-provider-2 | 0 | 0:04.81 | 4388424 | 0 | a7ffd18e257c95fbea1f6667087fc6c17beb900d03424bacb267b612ae512fdf |
| AspisRRObligationExecutionFixed | RR18-execution-1 | 0 | 0:03.87 | 4382568 | 0 | 1b3279db8467e0686e3166e577c91b0e1ffdb96506695c873797564638e7a81c |

### Exact declarations, statements and source hashes

These are model/interface diagnostics and conditional consequences, except the
byte constructors/counting lemmas which are local source-reading/model helpers.
None is a complete pinned source-to-model simulator refinement. The verbatim
files below state every hypothesis and make every new Prop available for review.

#### AspisRRObligationS3Fixed.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationS3Fixed.lean`. SHA256: `7089bc0732fc12ef44436f5ccf28530d5ac92370340f4e0a1ff006ad3dc30bde`.

Declarations: `challengeAddress` L16, `S3Fixed` L23, `abortRecord` L29, `abortSimulator` L31, `challengeProgrammer` L35, `challenge_programmer_fails` L40, `abort_satisfies_S3Fixed` L47, `S3Fixed_no_challenge_programming` L59.

```lean
import AspisRRHybrids

/-! Fixed challenge grammar and two guards. This is a model-level repair of
S3 only. Whole-call source conformance and the other fixed Props are separate
obligations; this file does not claim their discharge. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling

/-- Pinned client ea976ef67b6, crates/aspis-r1-cost-probe/src/r1_wire.rs:
335-337 and transcript.rs:24-25,41-60. Every raw squeeze input is the
32-byte state followed by 01. This includes cached and repeated squeezes. -/
def challengeAddress (a : Bytes) : Prop :=
  ∃ s : State, a = bytes s ++ [1]

/-- No free challenge predicate. Retain the original causal uniform-ROM
realization clause and expose support safety explicitly, so downstream users
need no unproved conversion from event equality to positive-support facts.
The second conjunct is a conformance requirement, not its discharge. -/
def S3Fixed (S : Simulator) : Prop :=
  S3 S challengeAddress ∧
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ∀ av ∈ ow.1.programmed, ¬ challengeAddress av.1

/-- A pure abort with no reads/programming, retaining the prior table. -/
def abortRecord (h : History) : CallRecord := ⟨none, h.table, [], [], false⟩

def abortSimulator : Simulator := fun _ h => [(abortRecord h, 1)]

/-- A concrete bad simulator: it writes one challenge address deliberately.
No oracle read or other metadata is used to conceal that write. -/
def challengeProgrammer (s v : State) : Simulator := fun _ h =>
  let a := bytes s ++ [1]
  [(⟨none, (fun b => if b = a then (h.table a).or (some v) else h.table b),
      [(a, v)], [(a, v)], decide (h.table a ≠ none)⟩, 1)]

theorem challenge_programmer_fails (s v : State) (x : Public) (h : History) :
    ¬ S3Fixed (challengeProgrammer s v) := by
  intro hs
  have safety := hs.2 x h _ (List.mem_singleton_self _) (by norm_num)
    (bytes s ++ [1], v) (List.mem_singleton_self _)
  exact safety ⟨s, rfl⟩

theorem abort_satisfies_S3Fixed : S3Fixed abortSimulator := by
  constructor
  · refine ⟨1, by omega, fun _ _ h => .done (abortRecord h), ?_, ?_⟩
    · intro x h E
      simp [abortSimulator, probability, lazyMean, mean, eval]
    · intro t x h H
      simp [eval, abortRecord]
  · intro x h ow hm hp av ha
    have eq := List.mem_singleton.mp hm
    subst ow
    simp [abortRecord] at ha

theorem S3Fixed_no_challenge_programming (S : Simulator) (hs : S3Fixed S)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (av : Bytes × State) (programmed : av ∈ ow.1.programmed) :
    ¬ challengeAddress av.1 := hs.2 x h ow supported positive av programmed

#print axioms challenge_programmer_fails
#print axioms abort_satisfies_S3Fixed
#print axioms S3Fixed_no_challenge_programming
end AspisRR.Fixed
end
```

#### AspisRRObligationConcreteGrammar.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationConcreteGrammar.lean`. SHA256: `8dd8463d312fd58b90da8c8baa0b21d229c039542fb25c19cf23d49c83d2528c`.

Declarations: `contextBytes` L14, `statementDigestAddress` L20, `precommitAddress` L24, `publicPrefix` L32, `saltedLeafAddress` L37, `nodeAddress` L41, `semanticStartAddress` L44, `semanticAbsorbAddress` L48, `openingAbsorbAddress` L54, `challengeInput` L59, `advanceInput` L62, `openingSchedule` L67, `contextBytes_length` L71, `leaf_not_challenge` L75, `openingSchedule_card` L86, `openingSchedule_66` L99.

```lean
import AspisRRObligationS3Fixed
import AspisRROriginPath

/-! Source byte constructors, not a whole-call scope/exhaustiveness proof.
All implementation citations in this file use client pin ea976ef67b6.
Data arguments are bytes/words, never caller-supplied address builders.
Attaching these arguments to an execution is still required. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- state_only_hiding.rs:175-183, little-endian fixed u64 words. -/
def contextBytes (statementDigest nonce : State) : Bytes :=
  [1] ++ bytes statementDigest ++ bytes nonce ++
    [0xd1, 0x85, 0x42, 0x4f, 0xd5, 0xf3, 0xda, 0xf9] ++
    [0xdb, 0xa4, 0x44, 0xff, 0xed, 0xcd, 0x8b, 0x69]

/-- prover.rs:256. The digest input for H(PB) is PB itself. -/
def statementDigestAddress (x : Public) : Bytes := x.pubBytes

/-- prover.rs:257; state_only_hiding.rs:72,76-77,97,175-183.
The domain is ASCII UNPROVED:R1:P3:PRIVATE-ATTEMPT. -/
def precommitAddress (x : Public) (variant : Fin 256)
    (statementDigest nonce : State) : Bytes :=
  [85,78,80,82,79,86,69,68,58,82,49,58,80,51,58,80,82,73,86,65,84,69,45,65,84,84,69,77,80,84] ++
    x.pubBytes ++ [variant] ++ contextBytes statementDigest nonce

/-- The two pre-C1 publicly recomputable digest inputs, prover.rs:256-257.
Their values must be the reached digest and this call's public nonce; the
constructor alone does not prove that provenance. -/
def publicPrefix (x : Public) (variant : Fin 256)
    (statementDigest nonce : State) : List Bytes :=
  [statementDigestAddress x, precommitAddress x variant statementDigest nonce]

/-- state_only_private_merkle.rs:39-46; salt has exactly 32 bytes by type. -/
def saltedLeafAddress (tag : Fin 256) (payload : Bytes) (salt : State) : Bytes :=
  AspisR1.BinMerkle32Leaf.leafInput tag payload (bytes salt)

/-- multiproof.rs:21,45-50, binary parent from the two child labels. -/
def nodeAddress (left right : State) : Bytes := [0x12] ++ bytes left ++ bytes right

/-- r1_wire.rs:311-314; no separate semantic pre-absorption before C1. -/
def semanticStartAddress (x : Public) (root : State) : Bytes :=
  AspisR1.RawTranscriptFrameBytes.publicInit x.pubBytes root

/-- r1_wire.rs:159-168,335; the record has tag and LE32 payload length. -/
def semanticAbsorbAddress (state : State) (row : Nat) (tag : Fin 256)
    (payload : Bytes) : Bytes :=
  AspisR1.RawTranscriptFrameBytes.absorb state row
    ([tag] ++ AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload)

/-- transcript.rs:20-21; opening payload framing has no semantic record tag. -/
def openingAbsorbAddress (state : State) (row : Nat) (payload : Bytes) : Bytes :=
  AspisR1.RawTranscriptFrameBytes.absorb state row
    (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload)

/-- r1_wire.rs:336 and transcript.rs:24. -/
def challengeInput (state : State) : Bytes := bytes state ++ [1]

/-- r1_wire.rs:337 and transcript.rs:25. -/
def advanceInput (state : State) : Bytes := bytes state ++ [2]

/-- prover.rs:577-591: tree 0=C1 and tree 1=C2 open at u; tree 2=folded
opens at u/4. U is the scanner output, not an arbitrary opened-address observer.
This is the coordinate schedule; payload/salt/address association is separate. -/
def openingSchedule (U : Finset Nat) : Finset (Fin 3 × Nat) :=
  U.image (fun u => (0, u)) ∪ U.image (fun u => (1, u)) ∪
    U.image (fun u => (2, u / 4))

theorem contextBytes_length (digest nonce : State) :
    (contextBytes digest nonce).length = 81 := by
  simp [contextBytes, bytes_length]

theorem leaf_not_challenge (tag : Fin 256) (payload : Bytes) (salt : State) :
    ¬ challengeAddress (saltedLeafAddress tag payload salt) := by
  rintro ⟨s, equality⟩
  have lengths := congrArg List.length equality
  have leafLength := AspisR1.BinMerkle32Leaf.leaf_input_length tag payload
    (bytes salt) (bytes_length salt)
  change (AspisR1.BinMerkle32Leaf.leafInput tag payload (bytes salt)).length = _ at lengths
  rw [leafLength, List.length_append, bytes_length] at lengths
  simp only [List.length_singleton] at lengths
  omega

theorem openingSchedule_card (U : Finset Nat) :
    (openingSchedule U).card ≤ 3 * U.card := by
  have hu := Finset.card_union_le
    (U.image (fun u => ((0 : Fin 3), u)) ∪ U.image (fun u => ((1 : Fin 3), u)))
    (U.image (fun u => ((2 : Fin 3), u / 4)))
  have hv := Finset.card_union_le
    (U.image (fun u => ((0 : Fin 3), u))) (U.image (fun u => ((1 : Fin 3), u)))
  have h0 := Finset.card_image_le (s := U) (f := fun u => ((0 : Fin 3), u))
  have h1 := Finset.card_image_le (s := U) (f := fun u => ((1 : Fin 3), u))
  have h2 := Finset.card_image_le (s := U) (f := fun u => ((2 : Fin 3), u / 4))
  unfold openingSchedule
  omega

theorem openingSchedule_66 (U : Finset Nat) (scanner_bound : U.card ≤ 22) :
    (openingSchedule U).card ≤ 66 := by
  have bound := openingSchedule_card U
  omega

#print axioms contextBytes_length
#print axioms leaf_not_challenge
#print axioms openingSchedule_card
#print axioms openingSchedule_66
end AspisRR.Fixed
end
```

#### AspisRRObligationVacuityAudit.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationVacuityAudit.lean`. SHA256: `9a8cf274f3f07c5811dc28853fd334b292fc7c82878565e57c9e3dbf7c2f81e1`.

Declarations: `old_scope_all_simulators` L17, `old_source_paths_none` L25, `old_decoder_paths_irrelevant` L33, `old_publication_is_budget` L42, `old_density_unreachable` L53, `old_operational_projection` L60, `old_empty_tape_law` L70.

```lean
import AspisRRProviderConsequences
import AspisRRObligationPublicHybridLaw

/-! Round 18 diagnostic counterexamples. These are statements about the old
interfaces, not replacement source conformance obligations. No source observer
is manufactured from a completed log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round18Audit
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.ReadScope AspisRR.Obligations

/-- The advertised old S6' hypothesis can be supplied for EVERY simulator.
This is the precise log-laundering counterexample from the lead ruling. -/
theorem old_scope_all_simulators (S : Simulator) :
    S6' S (fun _ _ => []) (fun _ d => d.labels)
      (fun _ _ r => ⟨r.log.map Prod.fst, [], ⟨[], []⟩⟩) := by
  intro x h ow hm hp av hav
  exact List.mem_map.mpr ⟨av, hav, rfl⟩

/-- An absent annotation discharges SourcePaths for every simulator, public
encoding and draws observer, irrespective of the read origins. -/
theorem old_source_paths_none (S : Simulator) (publicBytes : Public → Bytes)
    (drawn : Public → History → CallRecord → Draws) :
    SourcePaths S publicBytes drawn (fun _ _ _ _ => none) := by
  intro x h ow hm hp H hc i av root suffixes hi annotation
  cases annotation

/-- An empty relevant-start predicate discharges DecoderPaths even when a
decoder succeeds. Coverage cannot be left to this free argument. -/
theorem old_decoder_paths_irrelevant (H : Bytes → State)
    (log : List (Bytes × State)) (h : History) (call : CallRecord)
    (target : Bytes) (roots : List State)
    (path : Nat → Option (State × List Bytes)) :
    DecoderPaths H log h call target roots path (fun _ => False) := by
  intro i av irrelevant
  exact irrelevant.elim

/-- S4's publication conjunct contributes nothing when its observer is free. -/
theorem old_publication_is_budget (S : Simulator) (c : Nat) :
    S4 S c (fun r => r.reply) ↔
      ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ow.1.log.length ≤ c := by
  constructor
  · intro hs x h ow hm hp
    exact (hs x h ow hm hp).1
  · intro hs x h ow hm hp
    exact ⟨hs x h ow hm hp, rfl⟩

/-- A reachable predicate containing no history makes old S1 impose no
comparison, even with the numerical delta fixed by its caller. -/
theorem old_density_unreachable (S : Simulator) (real : RealCall)
    (δ : ℚ) (ε : Nat → ℚ) (nonneg : 0 ≤ δ) (small : δ < 1) :
    S1 S real (fun _ => False) δ ε := by
  exact ⟨nonneg, small, fun h unreachable => unreachable.elim⟩

/-- OperationalRealization is an equality join. It can always be satisfied
by *choosing* sim afterwards; it does not identify the source implementation. -/
theorem old_operational_projection (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) :
    OperationalRealization n code
      (fun t x h => bind (code t x h) (fun r => .done r.reply)) := by
  intro t x h
  rfl

/-- ConditionalTableLaw has an additional empty-tape escape when used
without ChronologicalProvider's positive-tape conjunct. The joint consumer
must require the same positive n, rather than auditing these separately. -/
theorem old_empty_tape_law :
    ConditionalTableLaw (fun _ _ => []) 0 (fun t _ _ => Fin.elim0 t) := by
  intro x h f
  simp [mean]

#print axioms old_scope_all_simulators
#print axioms old_source_paths_none
#print axioms old_decoder_paths_irrelevant
#print axioms old_publication_is_budget
#print axioms old_density_unreachable
#print axioms old_operational_projection
#print axioms old_empty_tape_law
end AspisRR.Round18Audit
end
```

#### AspisRRObligationS1Fixed.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationS1Fixed.lean`. SHA256: `181bb8558e8a234305223b1310986e6e4782fea6f39c2fbd1fdc15c3e60ed90e`.

Declarations: `rawChallengeCount` L14, `fieldChallengeCount` L17, `reductionMultiplicity` L20, `deltaBar` L24, `S1Fixed` L26, `deltaBar_range` L31, `abortReal` L34, `abort_satisfies_S1Fixed` L36, `empty_simulator_fails_S1Fixed` L57.

```lean
import AspisRRObligationS3Fixed

/-! Round 18: the mandatory numerical pole allowance, not a privacy density
proof for the client. As in old S1, real and reachable require source
instances; old_density_unreachable records why that join cannot be omitted.
The guards below use ALL histories and epsilon zero, with one explicit toy
real law. They do not claim that toy Real is the client. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed

/-- Host RR LEAD-NOTES, coin-rejecting S ruling; SIM-CONFORMANCE.md:63-65.
256-bit raw digest atom denominator. -/
def rawChallengeCount : Nat := 2 ^ 256

/-- Same ruling: K is the degree-four M31 tower, not a uniform 256-bit field. -/
def fieldChallengeCount : Nat := (2 ^ 31 - 1) ^ 4

/-- ceil(N/q), integer arithmetic, before conversion to rational atom mass. -/
def reductionMultiplicity : Nat :=
  (rawChallengeCount + fieldChallengeCount - 1) / fieldChallengeCount

/-- One pole cut. Up to eight cuts remain up to eight factors per call. -/
def deltaBar : ℚ := 856 * (reductionMultiplicity : ℚ) / (rawChallengeCount : ℚ)

def S1Fixed (S : Simulator) (real : RealCall) (reachable : History → Prop)
    (εSim : Nat → ℚ) : Prop := S1 S real reachable deltaBar εSim

/-- Only 256-bit integer arithmetic is normalized here: no recurrence or
generated certificate is unfolded. -/
theorem deltaBar_range : 0 ≤ deltaBar ∧ deltaBar < 1 := by
  norm_num [deltaBar, reductionMultiplicity, rawChallengeCount, fieldChallengeCount]

def abortReal : RealCall := fun _ _ h => [(abortRecord h, 1)]

theorem abort_satisfies_S1Fixed :
    S1Fixed abortSimulator abortReal (fun _ => True) (fun _ => 0) := by
  refine ⟨deltaBar_range.1, deltaBar_range.2, ?_⟩
  intro h hh x w valid
  have factor : 1 ≤ poleFactor deltaBar := by
    have positive : 0 < 1 - deltaBar := by linarith [deltaBar_range.2]
    have inverse := mul_inv_cancel₀ (ne_of_gt positive)
    have nonnegative : 0 ≤ (1 - deltaBar)⁻¹ := le_of_lt (inv_pos.mpr positive)
    unfold poleFactor
    nlinarith [deltaBar_range.1]
  refine ⟨?_, ?_, ?_⟩
  · simp [abortReal, IsLaw]
  · simp [abortSimulator, IsLaw]
  · intro E
    by_cases he : E (abortRecord h)
    · simpa [abortReal, abortSimulator, probability, he] using factor
    · simp [abortReal, abortSimulator, probability, he]

/-- A zero-mass simulator fails the normalized density obligation even at
epsilon zero. x,w are a supplied valid-domain test case, not a hypothesis
asserting density. reachable is True, so no history can be excluded. -/
theorem empty_simulator_fails_S1Fixed (x : Public) (w : Witness)
    (valid : AspisR1.LiteralProtocol.relation x w) (h : History) :
    ¬ S1Fixed (fun _ _ => []) abortReal (fun _ => True) (fun _ => 0) := by
  intro density
  have normalized := (density.2.2 h trivial x w valid).2.1.2
  simp at normalized

#print axioms deltaBar_range
#print axioms abort_satisfies_S1Fixed
#print axioms empty_simulator_fails_S1Fixed
end AspisRR.Fixed
end
```

#### AspisRRObligationProviderGuards.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationProviderGuards.lean`. SHA256: `a7ffd18e257c95fbea1f6667087fc6c17beb900d03424bacb267b612ae512fdf`.

Declarations: `abortCode` L17, `abortOperation` L20, `abort_provider` L23, `abort_conditional_law` L28, `abort_operational` L32, `abort_joint_execution_guards` L36, `missingReadCode` L44, `missing_read_fails_provider` L47, `wrongConflictSimulator` L54, `wrong_conflict_fails_law` L57, `extraReadOperation` L65, `extra_read_fails_operational` L68, `abort_satisfies_S5` L75, `wrongStatementSimulator` L81, `wrong_statement_fails_S5` L84, `abort_joint_six_guards` L94.

```lean
import AspisRRObligationS3Fixed
import AspisRRObligationS1Fixed
import AspisRRProviderConsequences

/-! Guards for the three round-17 execution/law joins. These joins still take
code as data: no claim of a concrete source provider is made here. The toy is
one shared implementation/law, with nonempty tape, for all three joins and S3.
It is a consistency witness, not a privacy simulator. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Obligations

def abortCode : Fin 1 → Public → History → Program Bytes State CallRecord :=
  fun _ _ h => .done (abortRecord h)

def abortOperation : Fin 1 → Public → History → Program Bytes State Reply :=
  fun _ _ _ => .done none

theorem abort_provider : ChronologicalProvider 1 0 abortCode := by
  refine ⟨by omega, ?_⟩
  intro t x h H
  simp [abortCode, abortRecord, eval, AspisRR.LazyContext.finalTable]

theorem abort_conditional_law : ConditionalTableLaw abortSimulator 1 abortCode := by
  intro x h f
  simp [abortSimulator, abortCode, lazyMean, mean]

theorem abort_operational : OperationalRealization 1 abortCode abortOperation := by
  intro t x h
  rfl

theorem abort_joint_execution_guards :
    S3Fixed abortSimulator ∧ ChronologicalProvider 1 0 abortCode ∧
      ConditionalTableLaw abortSimulator 1 abortCode ∧
      OperationalRealization 1 abortCode abortOperation :=
  ⟨abort_satisfies_S3Fixed, abort_provider, abort_conditional_law, abort_operational⟩

/-- This implementation makes one genuine ordinary read but drops it from
the CallRecord. Failure is specifically the chronological recording clause. -/
def missingReadCode (a : Bytes) : Fin 1 → Public → History → Program Bytes State CallRecord :=
  fun _ _ h => .ask a (fun _ => .done (abortRecord h))

theorem missing_read_fails_provider (a : Bytes) (x : Public) (h : History)
    (H : Bytes → State) : ¬ ChronologicalProvider 1 1 (missingReadCode a) := by
  intro provider
  have logged := (provider.2 0 x h H).1
  simp [missingReadCode, eval, abortRecord] at logged

/-- Both laws have unit nonnegative mass; only the conflict bit differs. -/
def wrongConflictSimulator : Simulator := fun _ h =>
  [(⟨none, h.table, [], [], true⟩, 1)]

theorem wrong_conflict_fails_law (x : Public) (h : History) :
    ¬ ConditionalTableLaw wrongConflictSimulator 1 abortCode := by
  intro law
  have conflict := law x h (fun r => if r.conflict then 1 else 0)
  norm_num [wrongConflictSimulator, abortCode, abortRecord, lazyMean, mean] at conflict

/-- Same reply as abortOperation, but an extra read: reply equality would
miss the defect which OperationalRealization detects. -/
def extraReadOperation (a : Bytes) : Fin 1 → Public → History → Program Bytes State Reply :=
  fun _ _ _ => .ask a (fun _ => .done none)

theorem extra_read_fails_operational (a : Bytes) (x : Public) (h : History) :
    ¬ OperationalRealization 1 abortCode (extraReadOperation a) := by
  intro realization
  have mismatch := realization 0 x h
  cases mismatch

/-- S5 already has no free observer; abort is permitted by its statement. -/
theorem abort_satisfies_S5 : S5 abortSimulator := by
  intro x w valid h ow hm hp out reply
  have eq := List.mem_singleton.mp hm
  subst ow
  simp [abortRecord] at reply

def wrongStatementSimulator (out : AspisR1.OraclePortStoredExperimentC4.Input) : Simulator :=
  fun _ h => [(⟨some out, h.table, [], [], false⟩, 1)]

theorem wrong_statement_fails_S5 (x : Public) (w : Witness)
    (valid : AspisR1.LiteralProtocol.relation x w)
    (out : AspisR1.OraclePortStoredExperimentC4.Input) (different : out.statement ≠ x)
    (h : History) : ¬ S5 (wrongStatementSimulator out) := by
  intro property
  exact different (property x w valid h _ (List.mem_singleton_self _) (by norm_num) out rfl)

/-- One jointly consistent instance for the SIX properties actually guarded
here. This deliberately does not assert the missing fixed scope, completion,
pole-order, publication, path coverage or public-hybrid properties. -/
theorem abort_joint_six_guards :
    S1Fixed abortSimulator abortReal (fun _ => True) (fun _ => 0) ∧
    S3Fixed abortSimulator ∧ S5 abortSimulator ∧
    ChronologicalProvider 1 0 abortCode ∧
    ConditionalTableLaw abortSimulator 1 abortCode ∧
    OperationalRealization 1 abortCode abortOperation :=
  ⟨abort_satisfies_S1Fixed, abort_satisfies_S3Fixed, abort_satisfies_S5,
    abort_provider, abort_conditional_law, abort_operational⟩

#print axioms abort_provider
#print axioms abort_conditional_law
#print axioms abort_operational
#print axioms abort_joint_execution_guards
#print axioms missing_read_fails_provider
#print axioms wrong_conflict_fails_law
#print axioms extra_read_fails_operational
#print axioms abort_satisfies_S5
#print axioms wrong_statement_fails_S5
#print axioms abort_joint_six_guards
end AspisRR.Fixed
end
```

#### AspisRRObligationExecutionFixed.lean

File: `docs/research/future-version/lean/refine/AspisRRObligationExecutionFixed.lean`. SHA256: `1b3279db8467e0686e3166e577c91b0e1ffdb96506695c873797564638e7a81c`.

Declarations: `ChronologicalProviderFixed` L16, `ConditionalTableLawFixed` L20, `OperationalRealizationFixed` L24, `provider_read_origin_fixed` L29, `conditional_posterior_fixed` L39, `operational_reply_law_fixed` L51, `missing_read_fails_provider_fixed` L61, `wrong_conflict_fails_law_fixed` L65, `extra_read_fails_operational_fixed` L70, `empty_tape_fails_law_fixed` L75, `abort_joint_six_fixed` L81.

```lean
import AspisRRObligationProviderGuards

/-! The round-17 execution joins have causal Program DATA, not arbitrary
address/observer builders. Their concrete source instance remains pending.
Require a positive tape in each independently used join, and normalized
nonnegative call laws. This closes the Fin 0 diagnostic escape; it does not
identify an arbitrary supplied program with client code. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Obligations

def ChronologicalProviderFixed (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) : Prop :=
  ChronologicalProvider n c code

def ConditionalTableLawFixed (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) : Prop :=
  0 < n ∧ (∀ x h, IsLaw (S x h)) ∧ ConditionalTableLaw S n code

def OperationalRealizationFixed (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (sim : Fin n → Public → History → Program Bytes State Reply) : Prop :=
  0 < n ∧ OperationalRealization n code sim

theorem provider_read_origin_fixed (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (provider : ChronologicalProviderFixed n c code)
    (t : Fin n) (x : Public) (h : History) (H : Bytes → State)
    (av : Bytes × State)
    (entry : av ∈ (eval (complete h.table H) (code t x h)).2.log) :
    av ∈ (eval (complete h.table H) (code t x h)).1 ∧
      av.2 = complete h.table H av.1 :=
  provider_read_origin n c code provider t x h H av entry

theorem conditional_posterior_fixed (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (law : ConditionalTableLawFixed S n code) (x : Public) (h : History)
    (gate : CallRecord → Bool) (score : CallRecord → ℚ) :
    ((S x h).map (fun ow => ow.2 * (if gate ow.1 then score ow.1 else 0))).sum /
      ((S x h).map (fun ow => ow.2 * (if gate ow.1 then (1 : ℚ) else 0))).sum =
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then score r.2 else 0))) /
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then (1 : ℚ) else 0))) :=
  conditional_posterior S n code law.2.2 x h gate score

theorem operational_reply_law_fixed (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (law : ConditionalTableLawFixed S n code)
    (realization : OperationalRealizationFixed n code sim)
    (x : Public) (h : History) (f : Reply → ℚ) :
    ((S x h).map (fun ow => ow.2 * f ow.1.reply)).sum =
      mean (fun t : Fin n => lazyMean (sim t x h) h.table (fun r => f r.2)) :=
  operational_reply_law S n code sim law.2.2 realization.2 x h f

theorem missing_read_fails_provider_fixed (a : Bytes) (x : Public) (h : History)
    (H : Bytes → State) : ¬ ChronologicalProviderFixed 1 1 (missingReadCode a) :=
  missing_read_fails_provider a x h H

theorem wrong_conflict_fails_law_fixed (x : Public) (h : History) :
    ¬ ConditionalTableLawFixed wrongConflictSimulator 1 abortCode := by
  intro law
  exact wrong_conflict_fails_law x h law.2.2

theorem extra_read_fails_operational_fixed (a : Bytes) (x : Public) (h : History) :
    ¬ OperationalRealizationFixed 1 abortCode (extraReadOperation a) := by
  intro realization
  exact extra_read_fails_operational a x h realization.2

theorem empty_tape_fails_law_fixed (S : Simulator)
    (code : Fin 0 → Public → History → Program Bytes State CallRecord) :
    ¬ ConditionalTableLawFixed S 0 code := by
  intro law
  exact (Nat.lt_irrefl 0) law.1

theorem abort_joint_six_fixed :
    S1Fixed abortSimulator abortReal (fun _ => True) (fun _ => 0) ∧
    S3Fixed abortSimulator ∧ S5 abortSimulator ∧
    ChronologicalProviderFixed 1 0 abortCode ∧
    ConditionalTableLawFixed abortSimulator 1 abortCode ∧
    OperationalRealizationFixed 1 abortCode abortOperation := by
  refine ⟨abort_satisfies_S1Fixed, abort_satisfies_S3Fixed, abort_satisfies_S5,
    abort_provider, ⟨by omega, ?_, abort_conditional_law⟩, ⟨by omega, abort_operational⟩⟩
  intro x h
  simp [IsLaw, abortSimulator]

#print axioms provider_read_origin_fixed
#print axioms conditional_posterior_fixed
#print axioms operational_reply_law_fixed
#print axioms missing_read_fails_provider_fixed
#print axioms wrong_conflict_fails_law_fixed
#print axioms extra_read_fails_operational_fixed
#print axioms empty_tape_fails_law_fixed
#print axioms abort_joint_six_fixed
end AspisRR.Fixed
end
```

### Remaining deliverable

Implement the fixed call-local observations (including provenance and coverage),
not another caller-supplied callback interface. Then supply the missing violators
and one joint satisfier or exact, available privacy conformance theorem for EVERY
row. Finally reroute the remaining consumers and compile their focused bridges.
Only then resume capMax/mixed-KS. This round has not reached that gate.

Status: target not yet established.

## Lead review of round 18 (zk-11, 17 November 2026)

Accepted as partial. Proved: concrete byte constructors for the address grammar, opening-schedule counting, S1Fixed with δ pinned, S3Fixed, S5 guarded, and ChronologicalProviderFixed, ConditionalTableLawFixed and OperationalRealizationFixed, each with a violator lemma. One toy (abort) simulator jointly satisfies the six guarded Props; its S1 uses a toy Real law, so it shows consistency, not a useful ε. Three consumers are rerouted. review_landing.py at 3a507f7d695: 6/6 clean. The guard table (record line ~1850) is the authoritative remaining-work list.
Still OPEN, and correctly not faked (no isPole = False substitutes, no empty annotations): S6'Fixed, DrawsFresh, DrawsCausal, S2PlusFixed, PoleSetBoundFixed, PoleAfterCommitFixed, S4Fixed, SourcePathsFixed, DecoderPathsFixed and PublicHybridLawFixed. Most need a concrete SOURCE observer that only the privacy side's source refinement can supply: draws/received-answer provenance, the completion/save/install observer, the emitted pole set, the chronological pole/commit observers, the published-bytes observer (G-BROADCAST), and the hybrid family.
Next (round 19): declare each open Prop in its fixed form over NAMED observer parameters whose required properties are themselves stated as fixed Props, with the observer to be supplied by the privacy side. Give each a violator lemma that holds for every admissible observer. Then produce the request list for the privacy lead: observer name, its type, and what it must satisfy.
Status: target not yet established. Redirect resistance of observed proofs: not established.


## Round 19 — named observer interfaces and privacy-side requests

Status: target not yet established. This round declares all TEN requested
fixed Props and separate observer-admissibility Props. It proves conditional
model violator guards for every admissible observer, and guards against the
old trivialising observer choices themselves. It does NOT establish any of
these source-conformance instances for the client. In particular the `source`,
`emitted` and `parsed` parameters must be fixed independently by source
refinement before the observers are chosen. Choosing these parameters to be
the proposed observer would leave the original problem unresolved.

### Inputs and environment

Read /Users/dominic/ZK/AGENTS.md completely, the round-18 lead review and guard
table, and the complete host p0/rr/LEAD-NOTES.md, including its round-19 rule
that admissibility itself needs both a violator and a satisfier/obligation.
Merged origin/future-version 10f23bacb11a1b6fc02c254bcc2192d1da6c2883 first;
merge/source baseline e52a86baad6d247671d04041a840d08ec6be769c.
The OLD environment is retained, with the mandatory bind-first correction:
`W/p0/rr/objs:$(cat W/p0/lead/lean_path_verifier_bind.txt)`.
`bash W/p0/env/check_env.sh` passed all four pinned emission hashes. Source
readings below are at CLIENT pin ea976ef67b6, not attributed to verifier pin
3df10bfced17. No Rust, emission, Aeneas library, model file, key or account
was changed. Only four new Lean modules and lane records were added/updated.

Every compile checked p0/HOLD immediately before launch (absent), then used
`FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 env LEAN_PATH=... LEAN -j1 -M7000
-DElab.async=false -o W/p0/rr/objs/MODULE.olean W/p0/rr/src/MODULE.lean`.
LEAN is `/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean`.
Only one RR scope ran at once. Each receipt records admission/reservations,
MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0, complete LEAN_PATH, command,
exit, wall time, maximum RSS, swaps, and axioms output. Source revision plus
exact source hash identifies uncommitted source at each launch.

### Exact scope and remaining source obligations

`SourceCall` contains DATA only: public variant/digest/nonce, draw provenance
values, complete local coins and received answers, typed grammar operands,
completion/save/install trace, opened addresses, chronological pole/commit
indices, independently returned publication, exact source-site inventory and
path annotations. `OwnFrame` is a finite constructor grammar interpreted by
the round-18 byte constructors. Neither pubPrefix nor a build callback is a
free parameter of S6PrimeFixed. The footprint is H(PB), the precommit input,
and this call's typed private frames. There is no arbitrary-byte constructor.

Admissibility fixes observers to projections of this independently supplied
source instrumentation. These equality premises are NEW retained source
attachments. Their identity satisfiers show consistency of the interface only;
they do not prove that arbitrary SourceCall data came from execution. Privacy
must supply the instrumentation and its complete execution correspondence,
including rejected work, cached answers, and all local origins. It must not
build frames/draws from the completed CallRecord.log, or omit source sites.
No completeness/provenance claim is inferred from the name SourceCall.

DrawsFresh compares the exact whole-call hit probability against an EXPLICIT
pre-call guess set and charge. It does not assert zero guessing probability,
use a unit allowance, or derive freshness from causality. The guess-set
construction from the prior adversarial history and the useful symbolic bound
on charge are still privacy-side conformance, as are normalization and coupling
to the causal program. DrawsCausal compares calls with the same x, local coins,
received answers and public metadata while permitting different prior histories.
It asserts equality of the actual draw observations, not independence of the
already-observed answers. Private drawn/received values exclude the predictable
public metadata; this distinction needs its source attachment.

S2PlusFixed retains ALL old S2Plus clauses with q=22 and leaves/query=3.
No arbitrary spec is called uniform: its exact source-fixed joint law remains
open (the separate S2 row was not a requested round-19 closure). Completion
admissibility must come from the scanner's C1/C2 u and folded u/4 openings,
not arbitrary empty trace/opened observers. The current equality interface
requires that source observation; the scanner/address pullback proof is NOT
provided here. PoleSetBoundFixed makes lambda explicit and retains 856 for
every valid witness/history/lambda; no 273 replacement or chi-dependent set.
PoleAfterCommitFixed uses log indices from independent chronological events,
not freely chosen predicates on addresses. S4Fixed uses an independent
publication including bottom, never defines actual publication to be reply.

SourcePathsFixed fixes the served encoding to x.pubBytes. Its admissibility
requires EXACT annotation-domain coverage of the independently inventoried
source sites. DecoderPathsFixed fixes target/three roots/selected indices via
an independently parsed FinalObservation (capturing the fixed final proof).
The roots must be exactly the parsed final roots, not simulator roots; selected
indices are precisely those used by the final classifier. Exact parsing and
classifier coverage are still RR/source obligations; privacy supplies source
paths and the served publication association. An empty inventory is not a
claimed source instance.

PublicHybridLawFixed fixes deltaBar and exponent 8, quantifies over all bounded
public tests, and requires nonnegative additive terms. HybridAdmissible pins
the family to the existing operational H interpreter on the same seed/tape,
programs and shared table, with publicRecord projection. This is stronger than
an arbitrary vector of laws. Additive terms remain named source bounds, with
NO useful numerical value claimed. public_density_of_fixed obtains the old
consumer's exact PublicHybridDensity formula from this fixed OPEN law and the
interpreter equality. It does not derive the public law from per-history S1,
erasure, aliases or compiler identities. No density premise has been discharged.

### Guard table (supersedes the ten OPEN definition/guard rows of round 18)

All theorem names below are in AspisRR.Fixed. Every target violator quantifies
over every observer satisfying the displayed admissibility at the SAME source.
Except for the hybrid's rational test gap, the bad simulator is the explicit
unit law singletonSimulator r, or the given finite pole/source data. These are
conditional model tests on the data described in the full statements below,
not claims that the intended privacy simulator is a violator.

| Fixed Prop | Separate admissibility | Target violator | Satisfier / implementation status |
|---|---|---|---|
| S6PrimeFixed (S6'Fixed) | ScopeAdmissible | outside_read_fails_scope: a logged read outside the concrete source footprint | abort_joint_nine_fixed; actual source: privacy-side conformance |
| DrawsFresh | DrawsAdmissible | guessed_draw_fails_fresh: one deterministic hit exceeds any charge < 1 | satisfier: privacy-side conformance; no guessed zero/unit charge |
| DrawsCausal | DrawsAdmissible | history_draw_fails_causal: identical local inputs/answers/metadata, different source draws | satisfier: privacy-side conformance |
| S2PlusFixed | CompletionAdmissible | excess_openings_fail: 67 or more actual opened addresses | satisfier: privacy-side conformance; local StagewiseS2 is smaller model evidence |
| PoleSetBoundFixed | PoleSetAdmissible | excess_poles_fail: 857 or more slots on a valid x,w/history/lambda | satisfier: privacy-side conformance |
| PoleAfterCommitFixed | ChronologyAdmissible | first_pole_fails_order: pole read at log index zero | abort_joint_nine_fixed for ANY pole/commit observers; source chronology: privacy-side conformance |
| S4Fixed | PublicationAdmissible | wrong_publication_fails: actual publication differs from reply | abort_joint_nine_fixed with toy bottom publication; actual J3/G-BROADCAST: privacy-side conformance |
| SourcePathsFixed | DrawsAdmissible and SourcePathsAdmissible | wrong_source_root_fails: annotated source root absent from this call's draws | satisfier: privacy-side conformance |
| DecoderPathsFixed | DecoderAdmissible | missing_decoder_path_fails: selected successful decode has no source path | satisfier: privacy-side conformance plus RR classifier/parser attachment |
| PublicHybridLawFixed | HybridAdmissible | public_test_gap_fails: actual adjacent bounded public test violates the fixed rational envelope | satisfier: privacy-side conformance; operational H attachment alone is insufficient |

One joint toy now satisfies NINE target Props: the previous six, plus scope,
pole ordering and S4 with c=0 and an explicit bottom-publication observer.
It has no reads/programming, so scope and order hold for EVERY observer;
no empty-pole choice is substituted for a real source observer. The toy Real
is still abortReal, all histories, epsilon=0; it is not the client's Real law.
The seven other newly requested rows have the exact status “satisfier:
privacy-side conformance”. No absent source conformance theorem is invented.

Admissibility has its own guards, so the old escapes are not silently moved:

| Admissibility | Trivialising observer rejected | Model satisfier / remaining obligation |
|---|---|---|
| ScopeAdmissible | log_laundering_not_admissible, using a witnessed outside read | source_observers_admissible, sourceFootprint source; actual operands/completeness pending |
| DrawsAdmissible (both draw Props) | empty_draws_not_admissible when source has a received/drawn root | source_observers_admissible; actual origin instrumentation pending |
| CompletionAdmissible | erased_completion_not_admissible when actual completion is nonempty | source_observers_admissible; scanner/address/source trace join pending |
| PoleSetAdmissible | empty_poles_not_admissible when emitted set contains a slot | emitted_poles_admissible; emitted witness/lambda slot-set join pending |
| ChronologyAdmissible | erased_pole_reads_not_admissible when a pole read occurred | source_observers_admissible; actual commit/pole indices pending |
| PublicationAdmissible | reply_projection_not_admissible when actual entry publication differs | source_observers_admissible; J3/G-BROADCAST pending |
| SourcePathsAdmissible | absent_paths_not_admissible at an inventoried source site | source_paths_admissible retains the EXACT source inventory/domain equality as a named source-coverage obligation, not its proof |
| DecoderAdmissible | erased_selection_not_admissible at a parsed classifier-selected index | parsed_observer_admissible; actual parsed proof/classifier attachment pending |
| HybridAdmissible | zero_hybrid_not_admissible when an operational public test has nonzero mean | operational_hybrid_admissible for the actual interpreter expression; source program joins pending |

The conditional witnesses (nonempty completion, received root, selected index,
nonzero operational expectation, etc.) are not universal assertions that an
abort execution has such events. Erasing nonexistent events can correctly be
admissible. observer_disagreement additionally rejects ANY differing observer,
not only the empty examples. Identity satisfiers are model attachment witnesses,
not source conformance and not privacy satisfiers.

### Request list for the privacy lead (no message sent)

Please supply independently fixed definitions, source-refinement theorem names,
exact source hashes, objects and bind-first LEAN_PATH. All source locations in
this table use ea976ef67b6. `P` abbreviates
`crates/aspis-r1-cost-probe/src/`; `C` abbreviates `crates/aspis-core/src/`.
Full Lean types and Prop statements are reproduced verbatim below.

| Observer / source object | Lean type | Must meet | Exact source function/object to refine |
|---|---|---|---|
| source | SourceObserver = Public → History → CallRecord → SourceCall | Independent full-call instrumentation, not reconstructed from r.log; must include ALL rejected attempts, entropy, cached answers and reached values. This source attachment itself remains OPEN. | P/prover.rs:246 prove_masked_attempt_timed_with_digest; :282 prove_masked_with_attempt; :906 prove_masked_retrying_from_timed_with_digest; :939 retry_attempt (secret provider at :950 and publication/error branches :954-956). Include P/prover.rs:402 derive_private_salts and actual provider expansion in aspis-prover, not merely its output marginal. |
| drawn | DrawsObserver = Public → History → CallRecord → Draws | DrawsAdmissible source drawn; then DrawsFresh for the actual pre-call guess set and explicit charge; DrawsCausal for the SAME local coins/answers | Same P/prover entries, :294 reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest and :321 salt derivation; oracle answers through P/r1_wire.rs:311 SemanticTranscript::new and :327 sample_block_validated; C/state_only_private_merkle.rs:40 private_leaf_hash_with_digest. Separate predictable public nonce/H(PB) from private/received values. Supply actual draw origins, not labels copied from log. |
| scope | ScopeObserver = Public → History → CallRecord → List Bytes | ScopeAdmissible source scope, then S6PrimeFixed. Each OwnFrame operand must be a reached local value with the above provenance; prove exhaustive rejected/successful call footprint. | P/prover.rs:255-258 public bytes/digest/precommit; :421 prove_from_semantics; C/state_only_private_merkle.rs:40-46 leaves; P/r1_wire.rs:311-337 semantic start/absorb/squeeze/advance; P/transcript.rs:20-25 opening transcript; P/prover.rs:939 retry_attempt. Use the fixed byte constructors, not arbitrary builders. |
| trace, opened | CompletionObserver and OpenedObserver = Public → History → CallRecord → CompletionTrace / Finset Bytes | CompletionAdmissible source trace opened, then S2PlusFixed with 22*3=66; exact spec joint law; address pullback of openingSchedule (u,u,u/4); save labels before install | P/prover.rs:436-465 prove_from_semantics (committed roots/scanner/publish); :577 append_query_openings (C1/C2 u and folded u/4); :622 append_node_slots; P/host_commitment.rs:107 Commitment::new_salted plus root/opening_salt accessors. Actual simulator saved/install instrumentation must join these source values. StagewiseS2 alone is insufficient. |
| emitted, poles | PoleObserver K = Witness → History → K → Finset K | PoleSetAdmissible emitted poles, then PoleSetBoundFixed; emitted is the witness/lambda active slot set BEFORE chi. Keep 856 and specify the K field abstraction. | P/host_semantic.rs:510 no_pole, :532 rows_clear, :548 masked_row_clear, :558 row_clear, :583 lean_copy_row_values; source active-row masks and four producer/consumer slots. Bound at every valid witness and fixed lambda, not an empirically enumerated set. |
| pole, commit | ChronologyObserver = Public → History → CallRecord → Finset Nat | ChronologyAdmissible source pole commit, then PoleAfterCommitFixed. Must identify actual pole-challenge reads and earlier salted-C1 absorption indices in the SAME log/attempt. | P/host_semantic.rs:305 build_with_helper_mode (:322-327 C1 then lambda/chi), :453 build_with_material (:484-487 no_pole); P/r1_wire.rs:311 SemanticTranscript::new and :326-337 sample_block_validated. Preserve public prefix, both challenge advances, retries and failed work. |
| publication | PublicationObserver = Public → History → CallRecord → Reply | PublicationAdmissible source publication and S4Fixed with actual c_S. Independently equal the bytes/statement returned by entry, including bottom/errors, per J3/G-BROADCAST; no attempts/audit/private state exposed. | P/prover.rs:421 prove_from_semantics -> :493 publish_compact -> :507 returned bytes; :330-331 prove_masked_with_attempt returns proof/audit; :939 retry_attempt returns RetriedProof at :954 and errors at :955-956. Supply actual external projection of RetriedProof.proof, not the internal audit/attempt fields. |
| path | PathsObserver = Public → History → CallRecord → Nat → Option (State × List Bytes) | SourcePathsAdmissible source path with exact sourceSites/domain equality; SourcePathsFixed with SAME drawn. Public encoding fixed x.pubBytes. No absent annotation at a reached transcript-state source site. | P/r1_wire.rs:311 SemanticTranscript::new and :327 sample_block_validated; P/host_semantic.rs:63 semantic_scalar and :305 build_with_helper_mode; P/prover.rs:421 prove_from_semantics and P/transcript.rs:20-25. Derive path suffixes from producing reads, not from the final adversarial statement. |
| parsed, final | FinalObserver = CallRecord → FinalObservation (target : Bytes, roots : List State, selected : Finset Nat) | DecoderAdmissible parsed final and DecoderPathsFixed. Capture the fixed FINAL proof/context; exact final public bytes, three parsed roots and classifier-selected starts. RR owns selected-start attachment; privacy supplies source/served-output correspondence. | P/r1_wire.rs:424 Prefix::parse and :522 begin for semantic roots/public binding; P/prover.rs:493 publish_compact for produced compact bytes. Final decoder/classifier join to AspisRows40.FinalStarts.decFinal is an RR/source obligation, not supplied by publication equality alone. |
| family | HybridObserver = Nat → (PublicRecord → ℚ) → ℚ | HybridAdmissible sample entry sim nc pc D d adv family; PublicHybridLawFixed cap family epsilonSim epsilonErase epsilonAlias with useful source-fixed errors, no freely inflated allowance | Existing Lean Operational.H interpreter with publicRecord projection (operationalHybrid). There is NO Rust hybrid-family function to cite: source joins must identify entry with P/prover.rs:906/:939 retry entry above, publication with :493/:954, sim with the privacy construction, and sampler with the Rspend+/ModelRel honest caller. Supply per-history-to-public transport including compiler identities, erasure/alias and bottom/rejected histories. |

Also supply the actual pre-call `guesses : History → Finset Bytes`,
`charge : History → ℚ`, and additive hybrid error functions with their explicit
budgets and source-event meanings. The observer equalities alone prove none
of these quantitative bounds. Public prefix and transcript grammar reads are
not source conformance until their values, chronology, and whole-call coverage
are attached. No nonexistent emitted client declaration name is invented.

### Validation, hypotheses and handoff

Final focused compiles: Observers, RemainingFixed, ObserverGuards, HybridFixed,
in dependency order. No package build, frozen-manifest replay, capMax/mixed-KS
work, arithmetic elimination, SBF rebuild or unrelated runtime suite was run.
59 unchanged lane source hashes match host sources; cached objects were reused
by reference, with prior bind-first evidence from rounds 17/18. The two failed
source attempts are retained: RemainingFixed-1 needed explicit equality
rewrites through admissibility defs; HybridFixed-1 lacked namespace opens.
Neither was a counterexample or a resource failure. RemainingFixed-2 passed;
RemainingFixed-3 then checked the added joint toy. HybridFixed-2 passed with
only unused Nonempty Tape section-variable warnings. Every final theorem's
#print axioms output is either empty or exactly [propext, Classical.choice,
Quot.sound]; no emitted external axiom is used by these new model guards.

Every hypothesis is visible in the verbatim declarations below. Target guard
hypotheses are: independently fixed source/parsed/emitted DATA, the named
admissibility Prop from this brief, a concrete test input with the stated
bad observation (read, guessed hit, same local coins/answers, excess cardinal,
first pole, publication mismatch, source annotation/consistency, selected
successful decode with missing path, or strict public-test gap). Valid-domain
x,w is required only by the pole-set test; H/log consistency is required only
by the source-path test. Those are test preconditions named by the obligation,
not hypotheses asserting the target property. Admissibility guards retain the
specific independent source event they would erase; source_paths_admissible
explicitly RETAINS the source inventory coverage obligation. public_density_of_fixed
retains BOTH admissibility and the entire fixed public-law premise and is only
a model projection. The toy's source-independent universal scope/order
parameters add no premise; its real law remains the explicit toy abortReal.
No hypothesis discharge for actual Rust is claimed.

Remaining blocker: independently supplied and refined source, emitted pole set,
parsed final observer, useful guess/error bounds and source-fixed simulator law.
Next deliverable: privacy's definitions/theorems for the request list and RR's
final parser/classifier attachment, then focused source consumer joins. The
capMax/mixed-KS transport remains paused as requested.

### Verbatim fixed Props, observer types and guard statements

`docs/research/future-version/lean/refine/AspisRRObligationObservers.lean` — sha256 `1a809348b6b78f7030abc53b32a71f1b532a063821247281ba40edca8ca44f5b`. All declarations in this file are MODEL interfaces/guards, not source refinement. Line numbers are those of the committed source.

Declarations: `OwnFrame` L21, `frameAddress` L30, `PathAnnotation` L39, `SourceCall` L46, `SourceObserver` L62, `DrawsObserver` L63, `ScopeObserver` L64, `ChronologyObserver` L65, `PublicationObserver` L66, `PathsObserver` L67, `sourceFootprint` L69, `DrawsAdmissible` L74, `ScopeAdmissible` L77, `CompletionAdmissible` L80, `ChronologyAdmissible` L85, `PublicationAdmissible` L90, `SourcePathsAdmissible` L95, `FinalObservation` L101, `FinalObserver` L106, `DecoderAdmissible` L108, `PoleObserver` L113, `PoleSetAdmissible` L115, `observer_disagreement` L121, `observer_identity` L128.

```lean
import AspisRRObligationConcreteGrammar
import AspisRRObligationExecutionFixed
import AspisRRObligationDecoderPaths
import AspisRRS2Plus

/-! Round 19 observer interfaces. All structures below contain DATA only.
`source` is a separately fixed execution instrumentation function, still owed by
privacy. Equality to it is a retained source attachment premise, not a proof
that arbitrary data describes Rust. Never instantiate source from the observer
being checked. In particular no field stores any of the target Props. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.ReadScope

/-- Fixed grammar DATA, interpreted only by the round-18 byte constructors.
The source join must attach operands to reached local values, including
rejected attempts; this list is not a list of arbitrary byte addresses. -/
inductive OwnFrame where
  | leaf (tag : Fin 256) (payload : Bytes) (salt : State)
  | node (left right : State)
  | start (root : State)
  | semantic (state : State) (row : Nat) (tag : Fin 256) (payload : Bytes)
  | opening (state : State) (row : Nat) (payload : Bytes)
  | challenge (state : State)
  | advance (state : State)

def frameAddress (x : Public) : OwnFrame → Bytes
  | .leaf tag payload salt => saltedLeafAddress tag payload salt
  | .node l r => nodeAddress l r
  | .start root => semanticStartAddress x root
  | .semantic s row tag payload => semanticAbsorbAddress s row tag payload
  | .opening s row payload => openingAbsorbAddress s row payload
  | .challenge s => challengeInput s
  | .advance s => advanceInput s

abbrev PathAnnotation := Nat → Option (State × List Bytes)

/-- Independent source instrumentation, NOT reconstructed from CallRecord.log.
coins and answers are this call's entire private randomness / received oracle
answers, in order. poleReads and commitReads are chronological log indices.
publication is the entry's actual returned public response, including bottom.
sourceSites contains ALL reached transcript-state source sites. -/
structure SourceCall where
  variant : Fin 256
  digest : State
  nonce : State
  draws : Draws
  coins : Bytes
  answers : List (Bytes × State)
  frames : List OwnFrame
  completion : CompletionTrace
  opened : Finset Bytes
  poleReads : Finset Nat
  commitReads : Finset Nat
  publication : Reply
  sourceSites : Finset Nat
  paths : PathAnnotation

abbrev SourceObserver := Public → History → CallRecord → SourceCall
abbrev DrawsObserver := Public → History → CallRecord → Draws
abbrev ScopeObserver := Public → History → CallRecord → List Bytes
abbrev ChronologyObserver := Public → History → CallRecord → Finset Nat
abbrev PublicationObserver := Public → History → CallRecord → Reply
abbrev PathsObserver := Public → History → CallRecord → PathAnnotation

def sourceFootprint (source : SourceObserver) (x : Public) (h : History)
    (r : CallRecord) : List Bytes :=
  let s := source x h r
  publicPrefix x s.variant s.digest s.nonce ++ s.frames.map (frameAddress x)

def DrawsAdmissible (source : SourceObserver) (drawn : DrawsObserver) : Prop :=
  drawn = fun x h r => (source x h r).draws

def ScopeAdmissible (source : SourceObserver) (scope : ScopeObserver) : Prop :=
  scope = sourceFootprint source

def CompletionAdmissible (source : SourceObserver)
    (trace : CompletionObserver) (opened : OpenedObserver) : Prop :=
  trace = (fun x h r => (source x h r).completion) ∧
  opened = (fun x h r => (source x h r).opened)

def ChronologyAdmissible (source : SourceObserver)
    (pole commit : ChronologyObserver) : Prop :=
  pole = (fun x h r => (source x h r).poleReads) ∧
  commit = (fun x h r => (source x h r).commitReads)

def PublicationAdmissible (source : SourceObserver)
    (publication : PublicationObserver) : Prop :=
  publication = fun x h r => (source x h r).publication

/-- Exact annotation AND coverage; no always-None escape at a source site. -/
def SourcePathsAdmissible (source : SourceObserver) (path : PathsObserver) : Prop :=
  path = (fun x h r => (source x h r).paths) ∧
  ∀ x h r i, i ∈ (source x h r).sourceSites ↔ path x h r i ≠ none

/-- This is DATA from the final parsed proof and the actual classifier.
It is separate from the serving-call source annotation. -/
structure FinalObservation where
  target : Bytes
  roots : List State
  selected : Finset Nat

abbrev FinalObserver := CallRecord → FinalObservation

def DecoderAdmissible (parsed : FinalObserver) (final : FinalObserver) : Prop :=
  final = parsed

/-- Emitted witness/lambda slot set. Lambda is explicit: a set chosen after
seeing chi would have the wrong quantifiers. K is supplied by the field join. -/
abbrev PoleObserver (K : Type) := Witness → History → K → Finset K

def PoleSetAdmissible {K : Type} (emitted poles : PoleObserver K) : Prop :=
  poles = emitted

/-- Admissibility guards: any disagreement with the separately fixed source
fails. Specializing bad to [] / none / False classifiers / reply projections
rejects exactly the old escape whenever the source actually differs. -/
theorem observer_disagreement {A B : Type} (source bad : A → B)
    (a : A) (different : bad a ≠ source a) : bad ≠ source := by
  intro eq
  exact different (congrFun eq a)

/-- Identity is a satisfier for the equality attachment, NOT source refinement.
The path coverage clause additionally needs the source's exact site inventory. -/
theorem observer_identity {A : Type} (source : A) : source = source := rfl

#print axioms observer_disagreement
#print axioms observer_identity
end AspisRR.Fixed
end
```

`docs/research/future-version/lean/refine/AspisRRObligationRemainingFixed.lean` — sha256 `598ffd312695eb65da99c95d80f301dfad712d6c22a55adacd3c0de17c050d0e`. All declarations in this file are MODEL interfaces/guards, not source refinement. Line numbers are those of the committed source.

Declarations: `S6PrimeFixed` L15, `DrawHit` L22, `DrawsFresh` L26, `DrawsCausal` L33, `S2PlusFixed` L40, `PoleSetBoundFixed` L45, `PoleAfterCommitFixed` L49, `S4Fixed` L55, `SourcePathsFixed` L59, `DecoderPathsFixed` L63, `singletonSimulator` L69, `outside_read_fails_scope` L71, `guessed_draw_fails_fresh` L81, `history_draw_fails_causal` L93, `excess_openings_fail` L107, `excess_poles_fail` L120, `first_pole_fails_order` L130, `wrong_publication_fails` L142, `wrong_source_root_fails` L154, `missing_decoder_path_fails` L174, `abort_scope_order_publication` L192, `abort_joint_nine_fixed` L211.

```lean
import AspisRRObligationObservers

/-! Fixed targets over named observers; admissibility is separate, so guards
quantify over EVERY observer agreeing with the same independently fixed source.
All guards are model tests on explicit bad source data. Their source attachment
hypotheses do not establish a client instance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.ReadScope AspisRR.Obligations

/-- Whole call, including rejected work; programming is covered by S2. -/
def S6PrimeFixed (S : Simulator) (scope : ScopeObserver) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ∀ av ∈ ow.1.log, av.1 ∈ scope x h ow.1

/-- Guesses are fixed BEFORE the call. Public nonce/digest metadata is not
claimed unpredictable. Both private draws and received answers are included.
The source law must charge prior cache hits, guesses and aliases explicitly. -/
def DrawHit (d : Draws) (guesses : Finset Bytes) : Prop :=
  (∃ label ∈ d.labels, label ∈ guesses) ∨
    (∃ root ∈ d.roots, bytes root ∈ guesses)

def DrawsFresh (S : Simulator) (drawn : DrawsObserver)
    (guesses : History → Finset Bytes) (charge : History → ℚ) : Prop :=
  ∀ x h, 0 ≤ charge h ∧
    probability (S x h) (fun r => DrawHit (drawn x h r) (guesses h)) ≤ charge h

/-- Same public metadata, local randomness and received answers: changing
prior history cannot change provenance. This is NOT inferred from final log. -/
def DrawsCausal (source : SourceObserver) (drawn : DrawsObserver) : Prop :=
  ∀ x h r h' r',
    (source x h r).coins = (source x h' r').coins →
    (source x h r).answers = (source x h' r').answers →
    (source x h r).draws.pubData = (source x h' r').draws.pubData →
    drawn x h r = drawn x h' r'

def S2PlusFixed (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver) (trace : CompletionObserver) : Prop :=
  S2Plus S spec opened trace 22 3

def PoleSetBoundFixed {K : Type} (poles : PoleObserver K) : Prop :=
  ∀ x w h lambda, AspisR1.LiteralProtocol.relation x w →
    (poles w h lambda).card ≤ 856

def PoleAfterCommitFixed (S : Simulator)
    (pole commit : ChronologyObserver) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ i av,
    ow.1.log[i]? = some av → i ∈ pole x h ow.1 →
      ∃ j, j < i ∧ j ∈ commit x h ow.1

def S4Fixed (S : Simulator) (c : Nat) (publication : PublicationObserver) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ow.1.log.length ≤ c ∧ publication x h ow.1 = ow.1.reply

def SourcePathsFixed (S : Simulator) (drawn : DrawsObserver)
    (path : PathsObserver) : Prop :=
  SourcePaths S (fun x => x.pubBytes) drawn path

def DecoderPathsFixed (H : Bytes → State) (log : List (Bytes × State))
    (h : History) (call : CallRecord) (path : PathAnnotation)
    (final : FinalObserver) : Prop :=
  DecoderPaths H log h call (final call).target (final call).roots path
    (fun i => i ∈ (final call).selected)

abbrev singletonSimulator (r : CallRecord) : Simulator := fun _ _ => [(r,1)]

theorem outside_read_fails_scope (source : SourceObserver) (scope : ScopeObserver)
    (admissible : ScopeAdmissible source scope) (x : Public) (h : History)
    (r : CallRecord) (av : Bytes × State) (read : av ∈ r.log)
    (outside : av.1 ∉ sourceFootprint source x h r) :
    ¬ S6PrimeFixed (singletonSimulator r) scope := by
  intro good
  apply outside
  rw [← admissible]
  exact good x h (r,1) (List.mem_singleton_self _) (by norm_num) av read

theorem guessed_draw_fails_fresh (source : SourceObserver) (drawn : DrawsObserver)
    (admissible : DrawsAdmissible source drawn) (x : Public) (h : History)
    (r : CallRecord) (guesses : History → Finset Bytes) (charge : History → ℚ)
    (hit : DrawHit (source x h r).draws (guesses h)) (small : charge h < 1) :
    ¬ DrawsFresh (singletonSimulator r) drawn guesses charge := by
  intro good
  have bound := (good x h).2
  have observed : DrawHit (drawn x h r) (guesses h) := by rw [admissible]; exact hit
  have one : (1 : ℚ) ≤ charge h := by
    simpa [singletonSimulator, probability, observed] using bound
  exact (not_le_of_gt small) one

theorem history_draw_fails_causal (source : SourceObserver) (drawn : DrawsObserver)
    (admissible : DrawsAdmissible source drawn) (x : Public)
    (h h' : History) (r r' : CallRecord)
    (coins : (source x h r).coins = (source x h' r').coins)
    (answers : (source x h r).answers = (source x h' r').answers)
    (metadata : (source x h r).draws.pubData = (source x h' r').draws.pubData)
    (different : (source x h r).draws ≠ (source x h' r').draws) :
    ¬ DrawsCausal source drawn := by
  intro good
  apply different
  have eq := good x h r h' r' coins answers metadata
  rw [admissible] at eq
  exact eq

theorem excess_openings_fail (source : SourceObserver)
    (trace : CompletionObserver) (opened : OpenedObserver)
    (admissible : CompletionAdmissible source trace opened)
    (spec : Public → History → Law (List (Bytes × State)))
    (x : Public) (h : History) (r : CallRecord)
    (excess : 66 < (source x h r).opened.card) :
    ¬ S2PlusFixed (singletonSimulator r) spec opened trace := by
  intro good
  have bound := good.2.1 x h (r,1) (List.mem_singleton_self _) (by norm_num)
  rw [admissible.2] at bound
  change (source x h r).opened.card ≤ 22 * 3 at bound
  omega

theorem excess_poles_fail {K : Type} (emitted poles : PoleObserver K)
    (admissible : PoleSetAdmissible emitted poles)
    (x : Public) (w : Witness) (h : History) (lambda : K)
    (valid : AspisR1.LiteralProtocol.relation x w)
    (excess : 857 ≤ (emitted w h lambda).card) : ¬ PoleSetBoundFixed poles := by
  intro good
  have bound := good x w h lambda valid
  rw [admissible] at bound
  omega

theorem first_pole_fails_order (source : SourceObserver)
    (pole commit : ChronologyObserver)
    (admissible : ChronologyAdmissible source pole commit)
    (x : Public) (h : History) (r : CallRecord) (av : Bytes × State)
    (first : r.log[0]? = some av) (isPole : 0 ∈ (source x h r).poleReads) :
    ¬ PoleAfterCommitFixed (singletonSimulator r) pole commit := by
  intro good
  have observed : 0 ∈ pole x h r := by rw [admissible.1]; exact isPole
  obtain ⟨j, earlier, _⟩ := good x h (r,1) (List.mem_singleton_self _)
    (by norm_num) 0 av first observed
  omega

theorem wrong_publication_fails (source : SourceObserver)
    (publication : PublicationObserver)
    (admissible : PublicationAdmissible source publication)
    (x : Public) (h : History) (r : CallRecord) (c : Nat)
    (different : (source x h r).publication ≠ r.reply) :
    ¬ S4Fixed (singletonSimulator r) c publication := by
  intro good
  apply different
  have eq := (good x h (r,1) (List.mem_singleton_self _) (by norm_num)).2
  rw [admissible] at eq
  exact eq

theorem wrong_source_root_fails (source : SourceObserver)
    (drawn : DrawsObserver) (path : PathsObserver)
    (drawOK : DrawsAdmissible source drawn)
    (pathOK : SourcePathsAdmissible source path)
    (x : Public) (h : History) (r : CallRecord) (H : Bytes → State)
    (consistent : ∀ av ∈ h.log ++ r.log, av.2 = H av.1)
    (i : Nat) (av : Bytes × State) (root : State) (suffixes : List Bytes)
    (read : r.log[i]? = some av)
    (annotation : (source x h r).paths i = some (root,suffixes))
    (missing : root ∉ (source x h r).draws.roots) :
    ¬ SourcePathsFixed (singletonSimulator r) drawn path := by
  intro good
  have annotated : path x h r i = some (root,suffixes) := by
    rw [pathOK.1]; exact annotation
  have bound := (good x h (r,1) (List.mem_singleton_self _) (by norm_num)
    H consistent i av root suffixes read annotated).1
  apply missing
  rw [drawOK] at bound
  exact bound

theorem missing_decoder_path_fails (parsed final : FinalObserver)
    (admissible : DecoderAdmissible parsed final)
    (H : Bytes → State) (log : List (Bytes × State)) (h : History)
    (r : CallRecord) (path : PathAnnotation) (i : Nat) (av : Bytes × State)
    (selected : i ∈ (parsed r).selected) (read : r.log[i]? = some av)
    (success : AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (r.log.take i)) ≠ none)
    (missing : path i = none) : ¬ DecoderPathsFixed H log h r path final := by
  intro good
  have relevant : i ∈ (final r).selected := by rw [admissible]; exact selected
  obtain ⟨sr,tr,suffixes,annotation,_⟩ := good i av relevant read success
  rw [missing] at annotation
  cases annotation

/-- One toy extends the previous SIX with the two observer-independent empty
work obligations. Publication still has an independent source attachment:
the publication of this toy is bottom, as in abortOperation. It is not
an attachment for the real client publication. -/
theorem abort_scope_order_publication (scope : ScopeObserver)
    (pole commit : ChronologyObserver) :
    S6PrimeFixed abortSimulator scope ∧
    PoleAfterCommitFixed abortSimulator pole commit ∧
    S4Fixed abortSimulator 0 (fun _ _ _ => none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h ow hm hp av hav
    have eq := List.mem_singleton.mp hm
    subst ow
    simp [abortRecord] at hav
  · intro x h ow hm hp i av read
    have eq := List.mem_singleton.mp hm
    subst ow
    simp [abortRecord] at read
  · intro x h ow hm hp
    have eq := List.mem_singleton.mp hm
    subst ow
    exact ⟨by simp [abortRecord], rfl⟩

theorem abort_joint_nine_fixed (scope : ScopeObserver)
    (pole commit : ChronologyObserver) :
    (S1Fixed abortSimulator abortReal (fun _ => True) (fun _ => 0) ∧
      S3Fixed abortSimulator ∧ S5 abortSimulator ∧
      ChronologicalProviderFixed 1 0 abortCode ∧
      ConditionalTableLawFixed abortSimulator 1 abortCode ∧
      OperationalRealizationFixed 1 abortCode abortOperation) ∧
    S6PrimeFixed abortSimulator scope ∧
    PoleAfterCommitFixed abortSimulator pole commit ∧
    S4Fixed abortSimulator 0 (fun _ _ _ => none) :=
  ⟨abort_joint_six_fixed, abort_scope_order_publication scope pole commit⟩

#print axioms abort_joint_nine_fixed
#print axioms outside_read_fails_scope
#print axioms guessed_draw_fails_fresh
#print axioms history_draw_fails_causal
#print axioms excess_openings_fail
#print axioms excess_poles_fail
#print axioms first_pole_fails_order
#print axioms wrong_publication_fails
#print axioms wrong_source_root_fails
#print axioms missing_decoder_path_fails
#print axioms abort_scope_order_publication
end AspisRR.Fixed
end
```

`docs/research/future-version/lean/refine/AspisRRObligationObserverGuards.lean` — sha256 `9fa88212db5be1a069310d34b66bcd495446a744ac9bc2ace6140c0eadac0971`. All declarations in this file are MODEL interfaces/guards, not source refinement. Line numbers are those of the committed source.

Declarations: `log_laundering_not_admissible` L13, `empty_draws_not_admissible` L23, `erased_completion_not_admissible` L35, `empty_poles_not_admissible` L42, `erased_pole_reads_not_admissible` L51, `reply_projection_not_admissible` L60, `absent_paths_not_admissible` L67, `erased_selection_not_admissible` L74, `source_observers_admissible` L86, `source_paths_admissible` L96, `parsed_observer_admissible` L102, `emitted_poles_admissible` L105.

```lean
import AspisRRObligationRemainingFixed

/-! Admissibility itself is guarded. These tests exclude the old trivialising
observer when independent source data contains the event it would erase.
The source-equality satisfiers below are exact model witnesses, not assertions
that the proposed source instrumentation has been implemented or refined. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.ReadScope

theorem log_laundering_not_admissible (source : SourceObserver)
    (x : Public) (h : History) (r : CallRecord) (av : Bytes × State)
    (read : av ∈ r.log) (outside : av.1 ∉ sourceFootprint source x h r) :
    ¬ ScopeAdmissible source (fun _ _ r => r.log.map Prod.fst) := by
  intro eq
  apply outside
  have same := congrFun (congrFun (congrFun eq x) h) r
  rw [← same]
  exact List.mem_map.mpr ⟨av,read,rfl⟩

theorem empty_draws_not_admissible (source : SourceObserver) (bad : DrawsObserver)
    (empty : ∀ x h r, (bad x h r).roots = [])
    (x : Public) (h : History) (r : CallRecord) (root : State)
    (received : root ∈ (source x h r).draws.roots) :
    ¬ DrawsAdmissible source bad := by
  intro eq
  have same := congrArg (fun d : Draws => d.roots)
    (congrFun (congrFun (congrFun eq x) h) r)
  rw [empty] at same
  rw [← same] at received
  simp at received

theorem erased_completion_not_admissible (source : SourceObserver)
    (opened : OpenedObserver) (x : Public) (h : History) (r : CallRecord)
    (nonempty : (source x h r).completion ≠ []) :
    ¬ CompletionAdmissible source (fun _ _ _ => []) opened := by
  intro eq
  exact nonempty (congrFun (congrFun (congrFun eq.1 x) h) r).symm

theorem empty_poles_not_admissible {K : Type} (emitted : PoleObserver K)
    (w : Witness) (h : History) (lambda chi : K)
    (member : chi ∈ emitted w h lambda) :
    ¬ PoleSetAdmissible emitted (fun _ _ _ => ∅) := by
  intro eq
  have same := congrFun (congrFun (congrFun eq w) h) lambda
  rw [← same] at member
  simp at member

theorem erased_pole_reads_not_admissible (source : SourceObserver)
    (commit : ChronologyObserver) (x : Public) (h : History) (r : CallRecord)
    (i : Nat) (member : i ∈ (source x h r).poleReads) :
    ¬ ChronologyAdmissible source (fun _ _ _ => ∅) commit := by
  intro eq
  have same := congrFun (congrFun (congrFun eq.1 x) h) r
  rw [← same] at member
  simp at member

theorem reply_projection_not_admissible (source : SourceObserver)
    (x : Public) (h : History) (r : CallRecord)
    (different : (source x h r).publication ≠ r.reply) :
    ¬ PublicationAdmissible source (fun _ _ r => r.reply) := by
  intro eq
  exact different (congrFun (congrFun (congrFun eq x) h) r).symm

theorem absent_paths_not_admissible (source : SourceObserver)
    (x : Public) (h : History) (r : CallRecord) (i : Nat)
    (site : i ∈ (source x h r).sourceSites) :
    ¬ SourcePathsAdmissible source (fun _ _ _ _ => none) := by
  intro eq
  exact ((eq.2 x h r i).mp site) rfl

theorem erased_selection_not_admissible (parsed bad : FinalObserver)
    (empty : ∀ r, (bad r).selected = ∅) (r : CallRecord) (i : Nat)
    (selected : i ∈ (parsed r).selected) : ¬ DecoderAdmissible parsed bad := by
  intro eq
  have same := congrArg FinalObservation.selected (congrFun eq r)
  rw [empty] at same
  rw [← same] at selected
  simp at selected

/-- Simultaneous model satisfier for every equality-based source observer.
No target property (freshness, scope, completion, density, ...) is stored here.
SourcePaths coverage is intentionally separate and still has to be supplied. -/
theorem source_observers_admissible (source : SourceObserver) :
    DrawsAdmissible source (fun x h r => (source x h r).draws) ∧
    ScopeAdmissible source (sourceFootprint source) ∧
    CompletionAdmissible source (fun x h r => (source x h r).completion)
      (fun x h r => (source x h r).opened) ∧
    ChronologyAdmissible source (fun x h r => (source x h r).poleReads)
      (fun x h r => (source x h r).commitReads) ∧
    PublicationAdmissible source (fun x h r => (source x h r).publication) :=
  ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem source_paths_admissible (source : SourceObserver)
    (coverage : ∀ x h r i, i ∈ (source x h r).sourceSites ↔
      (source x h r).paths i ≠ none) :
    SourcePathsAdmissible source (fun x h r => (source x h r).paths) :=
  ⟨rfl,coverage⟩

theorem parsed_observer_admissible (parsed : FinalObserver) :
    DecoderAdmissible parsed parsed := rfl

theorem emitted_poles_admissible {K : Type} (emitted : PoleObserver K) :
    PoleSetAdmissible emitted emitted := rfl

#print axioms log_laundering_not_admissible
#print axioms empty_draws_not_admissible
#print axioms erased_completion_not_admissible
#print axioms empty_poles_not_admissible
#print axioms erased_pole_reads_not_admissible
#print axioms reply_projection_not_admissible
#print axioms absent_paths_not_admissible
#print axioms erased_selection_not_admissible
#print axioms source_observers_admissible
#print axioms source_paths_admissible
#print axioms parsed_observer_admissible
#print axioms emitted_poles_admissible
end AspisRR.Fixed
end
```

`docs/research/future-version/lean/refine/AspisRRObligationHybridFixed.lean` — sha256 `86cf7c0601066b5456b2ab6c1449c994c0d9b6673ce6c56bdc2e7455b4c518f5`. All declarations in this file are MODEL interfaces/guards, not source refinement. Line numbers are those of the committed source.

Declarations: `HybridObserver` L15, `operationalHybrid` L19, `HybridAdmissible` L29, `PublicHybridLawFixed` L37, `public_test_gap_fails` L47, `zero_hybrid_not_admissible` L69, `operational_hybrid_admissible` L80, `public_density_of_fixed` L92.

```lean
import AspisRRObligationRemainingFixed
import AspisRRObligationPublicHybridLaw

/-! The hybrid observer is pinned to the operational H interpreter, not an
arbitrary law vector. Delta is the round-18 constant. Additive source bounds
remain named inputs; no useful numerical value is claimed for them. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortStoredExperimentC4 AspisRR.Operational
open AspisRR.LazyContext AspisRR.HonestIdeal

abbrev HybridObserver := Nat → (PublicRecord → ℚ) → ℚ

variable {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]

def operationalHybrid
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) : HybridObserver :=
  fun j f => mean (fun t => lazyMean
    (H j sample entry sim (nc t) (pc t) D d adv) (fun _ => none)
    (fun r => f (publicRecord r)))

def HybridAdmissible
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (family : HybridObserver) : Prop :=
  family = operationalHybrid sample entry sim nc pc D d adv

def PublicHybridLawFixed (cap : Nat) (family : HybridObserver)
    (epsilonSim epsilonErase epsilonAlias : Nat → ℚ) : Prop :=
  (∀ j < cap, 0 ≤ epsilonSim j ∧ 0 ≤ epsilonErase j ∧ 0 ≤ epsilonAlias j) ∧
  ∀ j < cap, ∀ f : PublicRecord → ℚ, Bounded f →
    family j f ≤ poleFactor deltaBar ^ 8 *
      (family (j+1) f + epsilonSim j + epsilonErase j + epsilonAlias j)

/-- Any actual adjacent public-test violation survives EVERY admissible
observer. The witness is a concrete rational strict inequality, not a renamed
assumption that PublicHybridLawFixed fails. -/
theorem public_test_gap_fails
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (family : HybridObserver)
    (admissible : HybridAdmissible sample entry sim nc pc D d adv family)
    (cap j : Nat) (within : j < cap)
    (epsilonSim epsilonErase epsilonAlias : Nat → ℚ)
    (f : PublicRecord → ℚ) (bounded : Bounded f)
    (gap : poleFactor deltaBar ^ 8 *
      (operationalHybrid sample entry sim nc pc D d adv (j+1) f +
        epsilonSim j + epsilonErase j + epsilonAlias j) <
      operationalHybrid sample entry sim nc pc D d adv j f) :
    ¬ PublicHybridLawFixed cap family epsilonSim epsilonErase epsilonAlias := by
  intro good
  have bound := good.2 j within f bounded
  rw [admissible] at bound
  exact (not_le_of_gt gap) bound

/-- Zeroing all observations makes density vacuous but fails attachment as
soon as one operational test has nonzero expectation. -/
theorem zero_hybrid_not_admissible
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (j : Nat) (f : PublicRecord → ℚ)
    (nonzero : operationalHybrid sample entry sim nc pc D d adv j f ≠ 0) :
    ¬ HybridAdmissible sample entry sim nc pc D d adv (fun _ _ => 0) := by
  intro eq
  exact nonzero (congrFun (congrFun eq j) f).symm

theorem operational_hybrid_admissible
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) :
    HybridAdmissible sample entry sim nc pc D d adv
      (operationalHybrid sample entry sim nc pc D d adv) := rfl

/-- The original consumer's exact public-density formula, now obtained only
for an admissible operational family and the fixed delta. This projects an
OPEN density premise; it is not a per-history-to-public transport proof. -/
theorem public_density_of_fixed
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (family : HybridObserver) (cap : Nat)
    (epsilonSim epsilonErase epsilonAlias : Nat → ℚ)
    (admissible : HybridAdmissible sample entry sim nc pc D d adv family)
    (law : PublicHybridLawFixed cap family epsilonSim epsilonErase epsilonAlias) :
    PublicHybridDensity cap sample entry sim nc pc D d adv deltaBar
      epsilonSim epsilonErase epsilonAlias := by
  have bound := law.2
  rw [admissible] at bound
  exact bound

#print axioms public_test_gap_fails
#print axioms zero_hybrid_not_admissible
#print axioms operational_hybrid_admissible
#print axioms public_density_of_fixed
end AspisRR.Fixed
end
```

Status: target not yet established. Redirect resistance of observed proofs: not established.

### Round 19 landing check

`review_landing.py HEAD origin/future-version` at 5bac391d661 exited 0:
4/4 committed Lean sources have clean exit-0 compile evidence and all four
used bind objects first. No unsound constructs, raised limits, coauthor lines,
missing hashes, files outside the allowed paths, or final sorryAx dependencies.
The seven sorryAx sets printed in its historical-attempt summary are the failed
elaborations retained in COMPILES.json, not final proof dependencies.
Exact output is in RR-LEAN-ROUND19-LANDING.json.

| Final target | Attempt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---|---|---|---|
| AspisRRObligationObservers | RR19-observers-1 | 0 | 4.42 s | 4396196 | 0 |
| AspisRRObligationRemainingFixed | RR19-remaining-3 | 0 | 4.08 s | 4397352 | 0 |
| AspisRRObligationObserverGuards | RR19-observer-guards-1 | 0 | 4.21 s | 4383056 | 0 |
| AspisRRObligationHybridFixed | RR19-hybrid-2 | 0 | 4.77 s | 4384412 | 0 |

Status: target not yet established.

## Lead review of round 19 (zk-11, 17 November 2026)

Accepted. All ten remaining Props are now declared in fixed form over named observers, each with a SEPARATE admissibility Prop and a target violator lemma. The admissibility Props are themselves guarded (the "Trivialising observer rejected" table), so vacuity does not move up a level. The joint toy satisfier covers nine Props; the rest are marked "satisfier: privacy-side conformance". The privacy request list (record ~line 2712) gives each observer's Lean type, its admissibility Prop and the exact source function or object at ea976ef67b6. New guards use only the three logical axioms. review_landing.py at c933f9b1492: 4/4 clean.
The simulator-side interface is now complete and guarded. RR's remaining open items are (a) the privacy lead's observers and conformance proofs against the request list, with the quantitative pre-call guess sets, charges and hybrid errors; and (b) on our side, the capMax/mixed-KS transport over the fixed Props.
Next (round 20): resume (b) conditional on the fixed Props: the capMax split, the mixed fresh-root KS bound, reuse composition, and the RR_honest per-query bound without Q_H ≥ Q_P·c, all conditional and with every premise in the guard table.
Status: target not yet established. Redirect resistance of observed proofs: not established.


## Round 20 — selected-start cap and operand-provenance finding

Merged origin/future-version at `a9789ea6add`; exact parents are in git.
The exact merged source revision is recorded in every compile entry.
This round is PARTIAL. It does not establish the requested mixed fresh-root
KS bound or RR_honest per-adversary-query endpoint. No security target,
query metric, fixed Prop, or existing module has been weakened or changed.

### Claims and limits

1. `AspisRR.Fixed.SelectedCap.no_selected_decode`: with the SAME fixed
   `SourcePathsFixed` and `DecoderPathsFixed` interfaces, a selected S start
   cannot decode off the existing full-log Coll event when every final root
   is absent from the call's drawn roots. It preserves the chronological
   table and the complete log, including prior/rejected/cached work.
   This is a model theorem rerouting the existing conditional path lemma,
   not a new source-refinement result. It uses the symbolic common-shape
   backtracking argument; no preselection of the final statement is made.
2. `adversary_query_cap` and `simulator_query_cap`: the explicitly defined
   single-query upper cap is at most capMax for A, and at most
   `if Coll then capMax else 0` for selected S queries. This is a cap ledger,
   **not** an equality with decoderFirstWeight or a KS hit-mass estimate.
   No inference from this ledger to the mixed KS failure event is claimed.
3. `AspisRR.Fixed.OperandGap`: an independent immutable source DATA observer
   can list `.challenge s` in its frames while listing no draws. At that
   SAME source, ScopeAdmissible, S6PrimeFixed, DrawsAdmissible, DrawsFresh
   (zero charge for EVERY guess set), and DrawsCausal hold jointly.
   SourcePathsAdmissible and SourcePathsFixed also hold with an empty site
   inventory. Literal input overlap has unit call-law mass; corrected L1's
   BadState footprint-alias event holds deterministically. A consistent
   three-read transcript with this challenge query exists outside Coll.
   These are model interface diagnostics, **not** a counterexample to
   accepted fresh-root KS failure, the actual client simulator, or Rust.
   In particular the diagnostic does not prove acceptance, fresh parsed
   roots, or classifier coverage, and must not be reported as doing so.

The distinction matters: S6PrimeFixed constrains membership in frames;
DrawsFresh constrains labels/roots in draws; DrawsCausal constrains dependence
of draws on local inputs. None of these three definitions connects EVERY
OwnFrame state operand to those draws. The exact round-19 source-attachment
request already asks for this provenance in prose. Its satisfaction by Rust
is still open; equality to a separately chosen source DATA observer alone
is not that source theorem. Corrected L1 excludes queries OFF an alias event;
it cannot itself show that this event has the zero DrawHit charge. The
selected path theorem avoids this gap only at sites covered by DecoderPaths.
No unconditional all-S-query separation claim is made here.

### Premise-to-guard audit

Round-19's guard table remains authoritative; this table lists EVERY Prop
premise of the new selected-start/cap theorems. There are no hypotheses
assuming a mixed KS estimate, a failure-event inclusion, a security bound,
or a ledger equality that is the desired conclusion.

| Premise (source binder) | Guard row / exact role and status |
|---|---|
| source : SourcePathsFixed S drawn path | SourcePathsFixed; source/Draws attachments still privacy-side conformance; used without alteration |
| decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) final | DecoderPathsFixed; SAME final/path; actual parser/classifier source attachment open |
| supported : ow ∈ S x h | Positive-support domain of SourcePathsFixed, not an extra simulator property |
| positive : 0 < ow.2 | Positive-support domain of SourcePathsFixed |
| consistent : ∀ q ∈ r.1, q.2 = H q.1 | Existing KS/collision library log-consistency contract; obtained by FS.eval_consistent for actual oracle programs, not asserted of a programmed simulator distribution |
| budget : firstReads emptyTable r.1 ≤ Q | Existing full-log collision-library budget, including S and verifier work; no adversary-only replacement |
| outside : ¬ Coll iv Q r (only no_selected_decode) | Event restriction; removed by the explicit collision gate in simulator_query_cap |
| complete : (h.log ++ ow.1.log).Sublist r.1 | Existing chronological log-assembly interface from conditional_decoder_separation; concrete interpreter/source join still owed |
| fresh : ∀ root ∈ final.roots, root ∉ drawn.roots | Requested fresh-root EVENT restriction for this call; correspondence of actual produced-root union across calls is still owed |
| selected : i ∈ final.selected | DecoderPathsFixed's selected-start domain; no coverage of unselected starts inferred |
| position : ow.1.log[i]? = some av | Exact chronological query-position domain, including duplicates |

`adversary_query_cap` has no Prop hypothesis. All OperandGap theorems have
no Prop hypotheses: base, s, answer, pub, root, iv, x, h, r and guesses are
DATA parameters. Their full quantifiers appear below. In particular base
has only the DATA fields of SourceCall, not a hidden contract/conclusion.
No new external axiom or simulator premise is introduced.

The scope/draw guards do reject disagreeing observers at a FIXED source.
The diagnostic does not contradict that fact. It shows why source operand
provenance / classifier-site coverage cannot be inferred merely from these
observer equalities. An empty true source inventory satisfies the guard;
a false empty inventory for the actual source would not.

### Remaining requested deliverables

| Item | Round-20 disposition |
|---|---|
| all S-query input-state separation with explicit collision/alias mass | Not established. Literal overlap is not in general a small Coll event; diagnostic retained. The selected decoded-start consequence of the fixed path Props is established. Full source-operand and alias-law join still needed. |
| capMax split | Established for the explicitly defined selected-query cap only. Existing round-13 split_charge_le remains a deterministic explicit-ledger fact; neither is promoted to the KS first-hit ledger. |
| mixed (KSFail ∧ fresh roots) and reuse composition | Not established. Need an actual final classifier/first-hit localization and a probability-law transport for the SAME programmed interpreter. No plain KSFail bound in S's world is asserted. |
| RR_honest absolute and normalised bound without Q_H ≥ Q_P*c | Not established. No new endpoint theorem, and no false #check for it. Existing total-budget conditional endpoint remains unchanged. |

No new reuse-envelope estimate or count was composed. The retained
conservative choice is **88** with its stated upper-bound sentence:
For future assembly retain m=88 ORIGINAL indices throughout: it upper-bounds
the pulled-back opened set. The S2+ at-most-66 leaf points do not replace the
folded pullback's at-most-88 original indices. No tightened envelope is mixed
into that choice, and no assertion of exactly 88 distinct points is made.
The whole-history union and conditional saved-label law remain obligations.

For the lead's joint-toy question: the nine-Prop toy is precisely
abort_joint_nine_fixed. It proves S1Fixed only with **abortReal**, not the
client Real law and a useful client epsilon. The sole density interface
needed to turn the toy into a client RR hybrid is **PublicHybridLawFixed**
for the actual operational family; it is not proved for that family.
The record does not assert the stronger and inaccurate claim that exactly
one of all sixteen guarded Props lacks a joint-toy theorem: round 19 names
seven additional conformance rows, and those remain open as recorded.

### Validation

Ran environment check_env.sh: all four pinned emitted source hashes OK.
OLD 4.36.0-rc2 environment retained, with corrected bind objects first:
rr/objs : lead/lean_path_verifier_bind.txt. No emitted Lean, Rust, shared
library or existing lane module was edited. Twenty-eight unchanged RR
predecessor source hashes matched host overlay sources and their objects
were present; reused by reference (ROUND20-REUSE.json). No object tree copied.

Every launch checked HOLD, used a fresh attempt with FV_CAP_G=8,
MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0 and
lean -j1 -M7000 -DElab.async=false. Full commands, exact source hash/revision,
LEAN_PATH, admission reservation, wall/RSS/swap and axioms output for EVERY
attempt are in ROUND20-COMPILES.json. Failed elaboration diagnostics are
retained; only final hash-matched clean exits are accepted. No memory kill.
No full manifest or unchanged runtime/Rust/privacy suite rerun.

| Final module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---|---:|---:|
| AspisRRFixedOperandGap | RR20-gap-3 | 0 | 0:03.99 | 4391276 | 0 |
| AspisRRFixedSelectedCap | RR20-selected-2 | 0 | 0:04.15 | 4389676 | 0 |

All nine final theorem axiom sets are subsets of propext, Classical.choice,
Quot.sound. No emitted external appears. Historical failed drafts contain
sorryAx diagnostics; no final source-hash-matched exit-0 entry does.

### Complete statements and source locations

The following exact source listings are the full statements and proofs of
all new theorems. Each listing identifies its sha256; line numbers are
included for file:line citation. These are model/helper results, not a
source refinement, whole mixed-KS bound, or release security theorem.

`docs/research/future-version/lean/refine/AspisRRFixedOperandGap.lean` — sha256 `87d612dadc6884d4b83f233380a1c2d2bcbb46bd9366d17d4f0a922a7b33a4e2`.

```lean
  1 import AspisRRObligationRemainingFixed
  2 import AspisRRKSDomainOverlap
  3
  4 /-! Model diagnostic for the round-20 separation step. A fixed source DATA
  5 observer can contain a transcript operand without including it in draws.
  6 This is not an instance of the Rust client or a KS-failure counterexample. -/
  7 set_option autoImplicit false
  8 noncomputable section
  9 namespace AspisRR.Fixed.OperandGap
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw
 12 open FS AspisR1
 13 open AspisRR.ReadScope AspisRR.ScopePrefetch AspisRR.KSDomain
 14
 15 /-- No reconstruction from the call log; immutable source data. The missing
 16 invariant is precisely the relation between frames and draw provenance. -/
 17 def source (base : SourceCall) (s : State) : SourceObserver :=
 18   fun _ _ _ => { base with
 19     draws := ⟨[], [], ⟨[], []⟩⟩
 20     frames := [.challenge s]
 21     sourceSites := ∅
 22     paths := fun _ => none }
 23
 24 def record (s answer : State) : CallRecord :=
 25   ⟨none, fun _ => none, [(challengeInput s,answer)], [], false⟩
 26
 27 def drawn (base : SourceCall) (s : State) : DrawsObserver :=
 28   fun x h r => (source base s x h r).draws
 29
 30 theorem fixed_scope (base : SourceCall) (s answer : State) :
 31     ScopeAdmissible (source base s) (sourceFootprint (source base s)) ∧
 32     S6PrimeFixed (singletonSimulator (record s answer))
 33       (sourceFootprint (source base s)) := by
 34   refine ⟨rfl, ?_⟩
 35   intro x h ow member positive av read
 36   have eq := List.mem_singleton.mp member
 37   subst ow
 38   have eq := List.mem_singleton.mp read
 39   subst av
 40   apply List.mem_append_right
 41   exact List.mem_singleton.mpr rfl
 42
 43 theorem fixed_draws (base : SourceCall) (s answer : State)
 44     (guesses : History → Finset Bytes) :
 45     DrawsAdmissible (source base s) (drawn base s) ∧
 46     DrawsFresh (singletonSimulator (record s answer)) (drawn base s) guesses
 47       (fun _ => 0) ∧
 48     DrawsCausal (source base s) (drawn base s) := by
 49   refine ⟨rfl, ?_, ?_⟩
 50   · intro x h
 51     constructor
 52     · exact le_refl _
 53     · simp [probability, singletonSimulator, DrawHit, drawn, source]
 54   · intro x h r h' r' coins answers metadata
 55     rfl
 56
 57 /-- Guarded path attachment is also satisfied: the site inventory is empty.
 58 It does not assert that every transcript operand is a source site. -/
 59 theorem fixed_empty_paths (base : SourceCall) (s answer : State) :
 60     SourcePathsAdmissible (source base s) (fun _ _ _ _ => none) ∧
 61     SourcePathsFixed (singletonSimulator (record s answer)) (drawn base s)
 62       (fun _ _ _ _ => none) := by
 63   refine ⟨⟨rfl, ?_⟩, ?_⟩
 64   · intro x h r i
 65     simp [source]
 66   · intro x h ow member positive H consistent i av root suffixes read annotation
 67     cases annotation
 68
 69 /-- Literal overlap has unit mass under this unit call law, despite zero
 70 DrawHit mass for EVERY pre-call guess set. This is not a collision bound. -/
 71 theorem input_overlap_mass_one (s answer : State) (x : Public) (h : History) :
 72     probability (singletonSimulator (record s answer) x h)
 73       (fun r => ∃ av ∈ r.log, av.1.take 32 = bytes s) = 1 := by
 74   have hit : ∃ av ∈ (record s answer).log, av.1.take 32 = bytes s := by
 75     refine ⟨(challengeInput s,answer), List.mem_singleton_self _, ?_⟩
 76     simp [challengeInput, bytes_length]
 77   simp [singletonSimulator, probability, hit]
 78
 79 /-- Corrected L1's explicit alias event holds deterministically here. Thus
 80 zero DrawHit charge cannot pay for this alias event under the fixed Props. -/
 81 theorem footprint_alias (base : SourceCall) (s : State) (x : Public)
 82     (h : History) (r : CallRecord) :
 83     BadState (sourceFootprint (source base s) x h r) (bytes s) := by
 84   refine ⟨challengeInput s, ?_, Or.inl rfl⟩
 85   apply List.mem_append_right
 86   exact List.mem_singleton.mpr rfl
 87
 88 /-- The operand can be the state of a recorded transcript in a consistent
 89 complete log OUTSIDE the existing collision event. No hash axiom is assumed.
 90 The final origin is earlier, so corrected L1's chronology is respected. -/
 91 theorem operand_overlap_outside_collision (iv : State) (pub : Bytes) (root : State) :
 92     ∃ H : Bytes → State,
 93       let s := H (AspisR1.RawTranscriptFrameBytes.rowZero
 94         (H (AspisR1.RawTranscriptFrameBytes.publicInit pub root)))
 95       (record s (H (challengeInput s))).log = (eval H (prefetch pub root)).1.drop 2 ∧
 96       ¬ BinCombinedMerkleCollision.Coll iv (0 + 3 + 1111)
 97         (eval H (prefetch pub root)) := by
 98   obtain ⟨H, overlap, outside⟩ := overlap_outside_collision iv pub root
 99   refine ⟨H, ?_, outside⟩
100   rw [prefetch_trace]
101   rfl
102
103 #print axioms footprint_alias
104 #print axioms fixed_scope
105 #print axioms fixed_draws
106 #print axioms fixed_empty_paths
107 #print axioms input_overlap_mass_one
108 #print axioms operand_overlap_outside_collision
109 end AspisRR.Fixed.OperandGap
110 end
```

`docs/research/future-version/lean/refine/AspisRRFixedSelectedCap.lean` — sha256 `be41a18ff4b5309dbbdb1023ea978c11e7dccc55fd3dc6f72f2ce4533c7194d6`.

```lean
  1 import AspisRRObligationRemainingFixed
  2 import AspisRRProviderConsequences
  3 import AspisRowStarts
  4
  5 /-! Fixed-Prop selected-start separation and its per-query cap. This does not
  6 identify the selected ledger with the KS library's full first-hit observable.
  7 In particular no mixed KS estimate is a hypothesis of these theorems. -/
  8 set_option autoImplicit false
  9 noncomputable section
 10 namespace AspisRR.Fixed.SelectedCap
 11 attribute [local instance] Classical.propDecidable
 12 open FS AspisV8PairedCommitment AspisR1
 13 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 14 open AspisV8R19.MemoizedProgramLaw
 15 open AspisRR.ReadScope
 16
 17 /-- The guarded path Props suffice at classifier-selected successful starts.
 18 Scope and draw freshness are not substituted for these path attachments. -/
 19 theorem no_selected_decode {O : Type} (iv : State) (Q : Nat)
 20     (S : Simulator) (drawn : DrawsObserver) (path : PathsObserver)
 21     (source : SourcePathsFixed S drawn path)
 22     (x : Public) (h : History) (ow : CallRecord × ℚ)
 23     (supported : ow ∈ S x h) (positive : 0 < ow.2)
 24     (H : Bytes → State) (r : View Bytes State O)
 25     (consistent : ∀ q ∈ r.1, q.2 = H q.1)
 26     (budget : firstReads emptyTable r.1 ≤ Q)
 27     (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
 28     (complete : (h.log ++ ow.1.log).Sublist r.1)
 29     (final : FinalObserver)
 30     (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) final)
 31     (fresh : ∀ root ∈ (final ow.1).roots, root ∉ (drawn x h ow.1).roots)
 32     (i : Nat) (av : Bytes × State) (selected : i ∈ (final ow.1).selected)
 33     (position : ow.1.log[i]? = some av) :
 34     AspisRows40.FinalStarts.decFinal av.1
 35       (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) = none :=
 36   AspisRR.Obligations.conditional_decoder_separation iv Q S (fun x => x.pubBytes)
 37     drawn path source x h ow supported positive H r consistent budget outside complete
 38     (final ow.1).target (final ow.1).roots (fun i => i ∈ (final ow.1).selected)
 39     decoder fresh i av selected position
 40
 41 /-- A cap ledger for one selected query, retaining its chronological table.
 42 This is an upper cap, not the library's decoderFirstWeight. -/
 43 def queryCap (T : Table Bytes State) (address : Bytes) : ℚ := by
 44   classical
 45   exact if AspisRows40.FinalStarts.decFinal address T = none then 0
 46     else AspisPerStep.RowStarts.capMax
 47
 48 theorem adversary_query_cap (T : Table Bytes State) (address : Bytes) :
 49     queryCap T address ≤ AspisPerStep.RowStarts.capMax := by
 50   classical
 51   unfold queryCap
 52   split
 53   · exact AspisPerStep.RowStarts.capMax_nonneg
 54   · exact le_refl _
 55
 56 /-- S's selected query costs zero off the ONE full-log collision event.
 57 The adversary cap above has no such gate. All path and log premises are
 58 visible; final selection and roots may be taken after execution. -/
 59 theorem simulator_query_cap {O : Type} (iv : State) (Q : Nat)
 60     (S : Simulator) (drawn : DrawsObserver) (path : PathsObserver)
 61     (source : SourcePathsFixed S drawn path)
 62     (x : Public) (h : History) (ow : CallRecord × ℚ)
 63     (supported : ow ∈ S x h) (positive : 0 < ow.2)
 64     (H : Bytes → State) (r : View Bytes State O)
 65     (consistent : ∀ q ∈ r.1, q.2 = H q.1)
 66     (budget : firstReads emptyTable r.1 ≤ Q)
 67     (complete : (h.log ++ ow.1.log).Sublist r.1)
 68     (final : FinalObserver)
 69     (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) final)
 70     (fresh : ∀ root ∈ (final ow.1).roots, root ∉ (drawn x h ow.1).roots)
 71     (i : Nat) (av : Bytes × State) (selected : i ∈ (final ow.1).selected)
 72     (position : ow.1.log[i]? = some av) :
 73     queryCap (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) av.1 ≤
 74       if BinCombinedMerkleCollision.Coll iv Q r then AspisPerStep.RowStarts.capMax else 0 := by
 75   classical
 76   by_cases collision : BinCombinedMerkleCollision.Coll iv Q r
 77   · rw [if_pos collision]
 78     exact adversary_query_cap _ _
 79   · rw [if_neg collision]
 80     have absent := no_selected_decode iv Q S drawn path source x h ow supported
 81       positive H r consistent budget collision complete final decoder fresh i av selected position
 82     simp only [queryCap, absent, if_true, le_refl]
 83
 84 #check @no_selected_decode
 85 #print axioms no_selected_decode
 86 #check @adversary_query_cap
 87 #print axioms adversary_query_cap
 88 #check @simulator_query_cap
 89 #print axioms simulator_query_cap
 90 end AspisRR.Fixed.SelectedCap
 91 end
```

Remaining blocker: source operand provenance and actual classifier coverage,
then the selected-ledger / first-hit probability transport under the programmed
interpreter. Next deliverable: prove that exact event/log/conditional-law
attachment before applying the mixed fresh-root KS library and reuse envelope.
Status: target not yet established.

### Round 20 landing review

review_landing.py HEAD origin/future-version at 5c21a778c13: exit 0;
2/2 new Lean files have clean hash-matched bind-first compile entries;
no unsound constructs, raised limits, missing source hashes or final
sorryAx. Full output: RR-LEAN-ROUND20-LANDING.json. Record-only trailing
whitespace was then removed; Lean source hashes are unchanged.

## Lead review of round 20 (zk-11, 17 November 2026)

Accepted as partial. Proved: selected-start separation, and the conditional per-query capMax gate from the fixed path Props. Also an operand-provenance diagnostic, recorded rather than overstated: scope, freshness and causality ALONE do not give all-query input-state separation. Only the selected decoded starts are separated, via the fixed path Props, and literal overlap is not in general a small collision event. review_landing.py at 5589ead0c60: 2/2 clean.
Owed from the host note (added while the round ran): name the tenth fixed Prop that the joint toy does not satisfy, and say why; and give the final RR_honest theorem's #check mapped line by line to the guard table.
Next (round 21): connect classifier coverage and the selected ledger to the KS first-hit observable under the programmed interpreter (the lane's stated next step), then the mixed fresh-root KS bound, reuse composition and the RR_honest per-query endpoint.
Status: target not yet established. Redirect resistance of observed proofs: not established.


## Round 21 — canonical KS first-hit connection (partial)

Merged origin/future-version at 7e6987c20cf before compiling. The canonical
selection now uses the library decoderFirstWeight fresh/decode gate. New
proofs identify its exact ledger/count, give bidirectional classifier-hit
coverage and connect that observable to the same conditional provider call
law and ordinary interpreter trace. A deterministic actual-KS cap gate is
proved on the canonical DecoderPathsFixed instance; the previous arbitrary
parser selection is not silently replaced.

The tenth new guard-table row is PublicHybridLawFixed. The nine-Prop abort
toy does not supply its operational-family attachment; this is not a theorem
that the toy fails that Prop. Seven of the ten new rows are outside the
nine-Prop conjunction. A new constant-family satisfier records the distinction.

The full statement/domain/guard audit, exact claims and limits, remaining
mixed-KS/reuse/endpoint blockers, original-index upper bound 88, source hashes
and all new declarations are in [RR-LEAN-ROUND21.md](RR-LEAN-ROUND21.md).
Final focused bind-first receipts are in ROUND21-COMPILES.json / FINAL.json.
No mixed fresh-root KS bound or new RR_honest endpoint is claimed.
Status: target not yet established.
