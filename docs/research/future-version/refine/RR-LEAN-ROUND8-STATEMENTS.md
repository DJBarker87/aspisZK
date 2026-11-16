# Round 8 full statements

Accepted focused compiles only; complete printed theorem signatures and axioms.

## AspisRRS2Plus

```text
S2Plus_implies_S2 : ∀ (S : Simulator) (spec : Public → History → Law (List (Bytes × State))) (opened : OpenedObserver)
  (trace : CompletionObserver) (q l : ℕ), S2Plus S spec opened trace q l → S2 S spec
'AspisRR.S2Plus_implies_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
S2Plus_combined_readback : ∀ (S : Simulator) (spec : Public → History → Law (List (Bytes × State)))
  (opened : OpenedObserver) (trace : CompletionObserver) (q l : ℕ),
  S2Plus S spec opened trace q l →
    ∀ (x : Public) (h : History),
      ∀ ow ∈ S x h,
        0 < ow.2 →
          ∀ (tag : BinMerkle32Path.Byte) (width : ℕ) (packed salt : Bytes) (label : State),
            List.length packed = width →
              List.length salt = 32 →
                (leafInput tag packed salt, label) ∈ ow.1.programmed →
                  ∀ (suffix : List (Bytes × State)),
                    BinMerkleLeafRecovery.lookupLeaf
                          (BinMerkleRecordedLog.leaves tag width (h.log ++ ow.1.log ++ suffix)) label =
                        some (packed, salt) ∨
                      ProgrammedReadback.LabelCollision (h.log ++ ow.1.log ++ suffix)
'AspisRR.S2Plus_combined_readback' depends on axioms: [propext, Classical.choice, Quot.sound]
S2Plus_installs : ∀ (S : Simulator) (spec : Public → History → Law (List (Bytes × State))) (opened : OpenedObserver)
  (trace : CompletionObserver) (q l : ℕ),
  S2Plus S spec opened trace q l →
    ∀ (x : Public) (h : History),
      ∀ ow ∈ S x h, 0 < ow.2 → ∀ av ∈ ow.1.programmed, ow.1.conflict = false → ow.1.table av.1 = some av.2
'AspisRR.S2Plus_installs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Definitions underlying the named premise (source, not an instance):

```lean
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 BinMerkle32Leaf

/-- Saved labels are keyed by commitment root and leaf position. -/
inductive CompletionEvent where
  | save (root : State) (position : Nat) (label : State)
  | install (root : State) (position : Nat) (address : Bytes) (label : State)
  | read (address : Bytes) (label : State)

abbrev CompletionTrace := List CompletionEvent
abbrev CompletionObserver := Public → History → CallRecord → CompletionTrace
abbrev OpenedObserver := Public → History → CallRecord → Finset Bytes

def installed (tr : CompletionTrace) : List (Bytes × State) :=
  tr.filterMap fun e => match e with
    | .install _ _ a v => some (a,v)
    | _ => none

/-- Complete only a missing entry. A conflicting attempted installation
retains the cached answer and is reported by CallRecord.conflict. -/
def completeEntry (tab : (Bytes → Option State)) (a : Bytes) (v : State) : (Bytes → Option State) :=
  fun b => if b = a then (tab a).or (some v) else tab b

def completionStep (tab : (Bytes → Option State)) : CompletionEvent → (Bytes → Option State)
  | .save _ _ _ => tab
  | .install _ _ a v => completeEntry tab a v
  | .read a v => completeEntry tab a v

/-- (a) Only this call's opened salted-leaf addresses can be programmed;
parents, roots and transcript derivations remain ordinary reads. Retains the
original exact list/joint-law spec; an arbitrary spec is not a uniform law. -/
def LeafOnlyProgramming (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver) (trace : CompletionObserver) : Prop :=
  S2 S spec ∧ ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    installed (trace x h ow.1) = ow.1.programmed ∧
    ∀ av ∈ ow.1.programmed,
      av.1 ∈ opened x h ow.1 ∧
      ∃ (tag : BinMerkle32Path.Byte) (payload salt : Bytes),
        salt.length = 32 ∧ av.1 = leafInput tag payload salt

/-- (b) Per-call opened-address bound. Root-specific index pullback, notably
u/4 for the folded tree, must also be tracked before applying coverage. -/
def OpenedSetBound (S : Simulator) (opened : OpenedObserver)
    (q leavesPerQuery : Nat) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    (opened x h ow.1).card ≤ q * leavesPerQuery

/-- (c) Labels fixed at commitment, installed once at opening, never
 overwritten. Incoming table entries are preserved by the S2 conjunct above.
Conflicting calls are charged, rather than asserted to install over a cache. -/
def ImmutableCompletion (S : Simulator) (trace : CompletionObserver) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    (∀ pre post root pos a v,
      trace x h ow.1 = pre ++ .install root pos a v :: post →
      .save root pos v ∈ pre) ∧
    (∀ root pos v w, .save root pos v ∈ trace x h ow.1 →
      .save root pos w ∈ trace x h ow.1 → v = w) ∧
    ((installed (trace x h ow.1)).map Prod.fst).Nodup ∧
    (∀ av ∈ ow.1.programmed, ow.1.conflict = false →
      ow.1.table av.1 = some av.2) ∧
    ow.1.table = (trace x h ow.1).foldl completionStep h.table

/-- S2+ (exactly three conjuncts): leaf-only programming; |O_j| ≤ q times
leaves per query; immutable completion and saved-label chronology.
This remains OPEN on the privacy/source side. It contains no KS or acceptance
bound and no coupling to the ordinary ROM. -/
def S2Plus (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver) (trace : CompletionObserver)
    (q leavesPerQuery : Nat) : Prop :=
  LeafOnlyProgramming S spec opened trace ∧
  OpenedSetBound S opened q leavesPerQuery ∧
  ImmutableCompletion S trace

```

## AspisRRCampaignAccounting

```text
@tested_le_queries : ∀ {Candidate : Type} [inst : DecidableEq Candidate] (decode : Bytes → Option Candidate)
  (queries : List Bytes), (tested decode queries).card ≤ queries.length
'AspisRR.CampaignAccounting.tested_le_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
@tested_le_Q_H : ∀ {Candidate : Type} [inst : DecidableEq Candidate] (decode : Bytes → Option Candidate)
  (queries : List Bytes) (Q_H : ℕ), queries.length ≤ Q_H → (tested decode queries).card ≤ Q_H
'AspisRR.CampaignAccounting.tested_le_Q_H' depends on axioms: [propext, Classical.choice, Quot.sound]
@including_final_le : ∀ {Candidate : Type} [inst : DecidableEq Candidate] (decode : Bytes → Option Candidate)
  (queries : List Bytes) (final : Candidate), (insert final (tested decode queries)).card ≤ queries.length + 1
'AspisRR.CampaignAccounting.including_final_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@output_costs_zero : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State (Public × Witness))
  (entry : Public → Witness → Seed → Program Bytes State Reply) (nc pc : ℕ → Seed)
  (f : AspisR1.OraclePortStoredExperimentC4.Input) (H : Bytes → State),
  (eval H (game sample entry nc pc (Adversary.output f) 0 [] [] 0)).2.hashCalls = 0 ∧
    (eval H (game sample entry nc pc (Adversary.output f) 0 [] [] 0)).2.forgery = f
'AspisRR.CampaignAccounting.output_costs_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
unqueried_final_counterexample : ¬(insert () (tested (fun x => none) [])).card ≤ 0
'AspisRR.CampaignAccounting.unqueried_final_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
@finite_campaign_union : ∀ {I : Type} [Fintype I] (events : Finset I) (mass : I → ℚ) (e : ℚ),
  (∀ i ∈ events, mass i ≤ e) → ∀ (T Q_H : ℕ), events.card = T → T ≤ Q_H → 0 ≤ e → ∑ i ∈ events, mass i ≤ ↑Q_H * e
'AspisRR.CampaignAccounting.finite_campaign_union' depends on axioms: [propext, Classical.choice, Quot.sound]
@probability_union : ∀ {I Ω : Type} [inst : Fintype Ω] [Nonempty Ω] (events : Finset I) (E : I → Ω → Prop),
  (mean fun ω => indicator (fun ω => ∃ i ∈ events, E i ω) ω) ≤ ∑ i ∈ events, mean (indicator (E i))
'AspisRR.CampaignAccounting.probability_union' depends on axioms: [propext, Classical.choice, Quot.sound]
foldedPullback_card : ∀ (opened : Finset ℕ), (foldedPullback opened).card ≤ opened.card * 4
'AspisRR.CampaignAccounting.foldedPullback_card' depends on axioms: [propext, Classical.choice, Quot.sound]
```
