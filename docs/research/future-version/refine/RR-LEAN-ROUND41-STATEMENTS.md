# Round 41 full statements and proofs

Model theorems only. Status: target not yet established.
## AspisRR41FreshBound.lean

SHA256 `f850be10fa5e9b22d1afb125edf4f5922c1da377b7a5288cc39a6b8a2d61e488`; clean attempt `rr-r41-mass-1`.

| Theorem | Source line |
| --- | --- |
| ledger_at | 25 |
| ledger_mass | 48 |
| fresh_split | 72 |

```lean
import AspisRR41SameSite

/-! Sharper FreshKS bound for the fixed instrumented model observer.
The named simulator collision charge and sampler work are explicit. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round41
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace AspisRR.KSSelectedScan
open AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
attribute [local instance] Classical.propDecidable

/-- Public row-ledger observable; no private tape enters replay. -/
def ledgerScore (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Outcome)
    (s : Snapshot PVSim.Round23.Run (Outcome × Bool)) : ℚ :=
  Round34.rrVerifierScore D P (s.log,s.output)

/-- Replay of the ledger on the original complete log agrees exactly. -/
theorem ledger_at (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Outcome)
    (T : Trace PVSim.Round23.Run (Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State) :
    ledgerScore D P (snapshot H T) =
      VerifierPrefix.score (eval H (Round32.rowCampaign D (Round34.forgeryProver P))).2 := by
  unfold ledgerScore Round34.rrVerifierScore
  have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
  change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
    (eval H (HitMass.original D dV_aspisR33 (Round34.forgeryProver P))).1 at logs
  have trace := congrArg Prod.fst (run_projection H T)
  rw [same] at trace
  have replay := OracleProgramReplay.eval_oracleOf H
    (Round32.rowCampaign D (Round34.forgeryProver P)) (snapshot H T).log
    (by change ∀ av ∈ (run H T).1, av.2 = H av.1
        rw [trace]; exact FS.eval_consistent H _)
    (by
      intro a ha
      obtain ⟨tail,ht⟩ := Round34.row_prefix_original D (Round34.forgeryProver P) H
      change a ∈ ((run H T).1.map Prod.fst)
      rw [trace,logs,ht,List.map_append]
      exact List.mem_append_left _ ha)
  rw [replay]

theorem ledger_mass (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Outcome)
    (T : Trace PVSim.Round23.Run (Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P) :
    lazyMean (observe T) emptyTable (fun r => ledgerScore D P r.2) ≤
      AspisRowStarts40.verifierCharge40 := by
  have eq : lazyMean (observe T) emptyTable (fun r => ledgerScore D P r.2) =
      lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable (Round34.rrVerifierScore D P) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    rw [eval_observe]
    have projection := run_projection H T
    rw [same] at projection
    exact congrArg (Round34.rrVerifierScore D P) projection
  rw [eq]
  exact Round34.rr_verifier_one_charge D P

abbrev bankFailed (v : RawCutProverCompiler.RunView) (coins : HonestIdeal.Coins) : Prop :=
  GSConcreteByteDecoderBank.failed
    (AspisWide.GSConcreteReceivedWordInputs.fromWords
      (RawCutWordsFromRunExecutableBin.initialWordsFromRun v)
      (fun _ => RawCutWordsFromRunExecutableBin.finalWordFromRun v)) coins

/-- FreshKS is partitioned at the recovered PREFIX site. The verifier arm
is the ledger observable, never the larger full-log verifier-hit event. -/
theorem fresh_split
    {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall PVSim.Round23.Run))
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (B : Nat) :
    let P := erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let T := VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let whole := Round35.exactWhole D (Round34.forgeryProver P) (Tape := PVSim.Round23.Run)
    (∀ H : Bytes → State, (eval H P).1.length ≤ B) →
    ∀ (H : Bytes → State) (coins : HonestIdeal.Coins),
      RootSplit.FreshKS (Round40.own T) (eval H (erase T)) coins →
      RecordedBinaryExperimentBin.binaryCollision (B+1111)
        (eval H (AspisR33.exp D (Round34.forgeryProver P))) ∨
      PaidHit (snapshot H T) ∨
      FinalOriginHit .sampler (fun _ => whole (snapshot H T)) (snapshot H T) ∨
      FreshSimulatorStart PVSim.Round23.drawn (fun _ => whole (snapshot H T)) (snapshot H T) ∨
      ledgerScore D P (snapshot H T) = 1 ∨
      bankFailed (eval H (AspisR33.exp D (Round34.forgeryProver P))) coins := by
  intro P T whole budget H coins fresh
  have same : erase T = AspisRR.experiment D dV_aspisR33 P := erase_experiment D _ _
  by_cases coll : RecordedBinaryExperimentBin.binaryCollision (B+1111)
      (eval H (AspisR33.exp D (Round34.forgeryProver P)))
  · exact Or.inl coll
  right
  have fresh' := fresh
  rw [same] at fresh'
  obtain (⟨unused,hit⟩ | bank) := Round34.freshKS_prefix_or_bank D P B budget
    (Round40.own T) H coins fresh' coll
  · obtain ⟨s,member,bad,_,after,_,_,_,origins⟩ := Round36.attached_prefix_indexed D P T same H hit
    rcases origins with advHit | sampleHit | simHit | verHit
    · exact Or.inl (final_adversary_sub_paid (fun _ => whole (snapshot H T)) _ advHit.2)
    · exact Or.inr (Or.inl sampleHit.2)
    · right; right; left
      refine ⟨?_,simHit.2⟩
      apply (Round37.fresh_roots_iff T PVSim.Round23.drawn H).mp
      exact fresh.2
    · right; right; right; left
      rw [ledger_at D P T same H]
      exact (same_site_ledger sample code nc pc adv D H s member verHit.1 bad).2
  · exact Or.inr (Or.inr (Or.inr (Or.inr bank)))

#print axioms ledger_at
#print axioms ledger_mass
#print axioms fresh_split
#check @fresh_split
end AspisRR.Round41
end
```

### Clean compiler checks and axiom output

```text
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/rr/objs-x20:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
source_revision=075e34e387576793a0a3006aac48ca8912fd7e1a
f850be10fa5e9b22d1afb125edf4f5922c1da377b7a5288cc39a6b8a2d61e488  /home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR41FreshBound.lean
'AspisRR.Round41.ledger_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.ledger_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.fresh_split' depends on axioms: [propext, Classical.choice, Quot.sound]
@fresh_split : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall PVSim.Round23.Run)) (nc pc : ℕ → Seed)
  (adv : Adversary) (D : LiteralByteProtocol.Decoder) (B : ℕ),
  have P := erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
  have T :=
    VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
  have whole := Round35.exactWhole D (Round34.forgeryProver P);
  (∀ (H : Bytes → State), (eval H P).1.length ≤ B) →
    ∀ (H : Bytes → State) (coins : HonestIdeal.Coins),
      RootSplit.FreshKS (Round40.own T) (eval H (erase T)) coins →
        RecordedBinaryExperimentBin.binaryCollision (B + 1111) (eval H (exp D (Round34.forgeryProver P))) ∨
          PaidHit (snapshot H T) ∨
            FinalOriginHit Origin.sampler (fun x => whole (snapshot H T)) (snapshot H T) ∨
              FreshSimulatorStart PVSim.Round23.drawn (fun x => whole (snapshot H T)) (snapshot H T) ∨
                ledgerScore D P (snapshot H T) = 1 ∨ bankFailed (eval H (exp D (Round34.forgeryProver P))) coins
```

## AspisRR41SameSite.lean

SHA256 `49d4efbff8b750fc05dcccf727a6b7de8b489e088a8a98023d38d96a2950ef41`; clean attempt `rr-r41-site-6`.

| Theorem | Source line |
| --- | --- |
| scan_suffix | 23 |
| run_seq_origins | 43 |
| run_lift_origins | 51 |
| game_no_verifier | 60 |
| verifier_index_after_game | 80 |
| ledger_output | 101 |
| same_site_ledger | 113 |

```lean
import AspisRR40FixedObserver

/-! Same-site comparison on the instrumented model. No source conformance
or small-event premise is added. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round41
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace AspisRR.KSSelectedScan
open AspisRR.FinalTranscriptClassifier
open AspisR1.DecodedFirstReadUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
attribute [local instance] Classical.propDecidable
variable {Tape Seed O R X M C Y : Type}

/-- Removing earlier occurrences changes only the site's absolute index.
The before-table, address, answer and completion suffix are literally retained. -/
theorem scan_suffix (dec : Dec X M C Bytes State Y)
    (pre rows : List (Bytes × State)) (n : Nat) (t : Table Bytes State)
    (s : Site Bytes State) (member : s ∈ scan dec n t (pre ++ rows))
    (lower : n + pre.length ≤ s.index) :
    s ∈ scan dec (n + pre.length) (applyTrace t pre) rows := by
  induction pre generalizing n t with
  | nil => simpa [applyTrace] using member
  | cons av pre ih =>
    rcases av with ⟨a,v⟩
    simp only [List.cons_append, scan, List.mem_append] at member
    rcases member with head | tail
    · split_ifs at head with gate
      · have eq := List.mem_singleton.mp head
        subst s
        simp only [List.length_cons] at lower
        omega
      · cases head
    · have h := ih (n+1) (put t a v) tail (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using lower)
      simpa [applyTrace, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem run_seq_origins (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R) :
    (run H (seq P k)).2.2.1 = (run H P).2.2.1 ++
      (run H (k (eval H (erase P)).2)).2.2.1 := by
  induction P with
  | done o => rfl
  | ask origin a next ih => simp only [seq, run, erase, eval, ih, List.cons_append]
  | visit x h r next ih => exact ih

theorem run_lift_origins (H : Bytes → State) (origin : Origin) (P : Program Bytes State O) :
    (run H (lift (Tape := Tape) origin P)).2.2.1 =
      List.replicate (eval H P).1.length origin := by
  induction P with
  | done o => rfl
  | ask a next ih => simp only [lift, run, eval, List.length_cons, ih, List.replicate_succ]

/-- Every prior read has its actual non-verifier origin, including refused
calls and sampler work. No assumption on the code's query count is needed. -/
theorem game_no_verifier (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    .verifier ∉ (run H (VisitTrace.game sample code nc pc adv j xs hs q h)).2.2.1 := by
  induction adv generalizing j xs hs q h with
  | output f => simp [VisitTrace.game, run]
  | hash a k ih => simpa [VisitTrace.game, run] using ih (H a) j xs hs (q+1) _
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · simp only [VisitTrace.game, if_pos rel, invoke, run_seq_origins, run_lift_origins,
        List.mem_append, List.mem_replicate, reduceCtorEq, and_false, false_or, run]
      exact ih _ _ _ _ _ _
    · simpa only [VisitTrace.game, if_neg rel] using ih none (j+1) (x::xs) hs q _
  | prove_h i k ih =>
    simp only [VisitTrace.game, invoke, run_seq_origins, run_lift_origins, List.mem_append,
      List.mem_replicate, reduceCtorEq, and_false, false_or, run]
    exact ih _ _ _ _ _ _

/-- An actual verifier origin starts after ALL prior game occurrences. -/
theorem verifier_index_after_game
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat)
    (atOrigin : (run H (VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩))).2.2.1[i]? = some .verifier) :
    (eval H (erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩))).1.length ≤ i := by
  let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  have no := game_no_verifier sample code nc pc adv H 0 [] [] 0 ⟨emptyTable,[],[]⟩
  have len := origins_length H G
  have logs := congrArg Prod.fst (run_projection H G)
  change (run H (VisitTrace.experiment D dV_aspisR33 G)).2.2.1[i]? = some .verifier at atOrigin
  rw [VisitTrace.experiment, run_seq_origins] at atOrigin
  by_contra low
  have low' : ¬ (eval H (erase G)).1.length ≤ i := low
  have within : i < (run H G).2.2.1.length := by rw [len, logs]; omega
  rw [List.getElem?_append, if_pos within] at atOrigin
  exact no (List.mem_of_getElem? atOrigin)

/-- The ledger's output is the table BEFORE the rows and exactly their log. -/
theorem ledger_output (D : LiteralByteProtocol.Decoder) (A : Prover) (H : Bytes → State) :
    (eval H (Round32.rowCampaign D A)).2 =
      (applyTrace emptyTable (eval H (canon A)).1,
        (eval H (VerifierPrefix.rows D (eval H (canon A)).2)).1) := by
  simp only [Round32.rowCampaign, VerifierPrefix.campaign, VerifierPrefix.suffix,
    eval_bind, Operational.track_eval, eval, List.append_nil]
  simpa only [List.nil_append, LazyContext.finalTable] using congrArg
    (fun t => (t,(eval H (VerifierPrefix.rows D (eval H (canon A)).2)).1))
    (KSCanonicalCap.finalTable_eq_applyTrace emptyTable (eval H (canon A)).1)

/-- The SAME selected site, including its suffix, is in the one-charge row
ledger. This uses its actual origin and never admits terminal-only starts. -/
theorem same_site_ledger
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    let P := erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let T := VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let A := Round34.forgeryProver P
    ∀ s ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable
      (eval H (ChargePrefix.charged D A)).1,
      (run H T).2.2.1[s.index]? = some .verifier →
      siteHit AspisRows40.FinalStarts.decFinal
        (FinalClassifier (fun _ => Round35.exactWhole D A (snapshot H T)) (snapshot H T).output) s →
      s ∈ scan AspisRows40.FinalStarts.decFinal (eval H (canon A)).1.length
        (eval H (Round32.rowCampaign D A)).2.1 (eval H (Round32.rowCampaign D A)).2.2 ∧
      VerifierPrefix.score (eval H (Round32.rowCampaign D A)).2 = 1 := by
  intro P T A s member origin hit
  have lower := verifier_index_after_game sample code nc pc adv D H s.index origin
  have prior : (eval H (canon A)).1 = (eval H P).1 := by
    simp only [A, canon_eval, Round34.forgeryProver, eval_bind, eval, List.append_nil]
  have trace : (eval H (ChargePrefix.charged D A)).1 =
      (eval H (canon A)).1 ++ (eval H (VerifierPrefix.rows D (eval H (canon A)).2)).1 := by
    simp only [ChargePrefix.charged_eval, ChargePrefix.base_trace,
      VerifierPrefix.rows, eval_bind, eval, List.append_nil]
  rw [trace] at member
  have selected := scan_suffix AspisRows40.FinalStarts.decFinal _ _ 0 emptyTable s member
    (by simpa only [Nat.zero_add, prior] using lower)
  simp only [Nat.zero_add] at selected
  rw [ledger_output]
  refine ⟨selected, ?_⟩
  have causal : siteHit AspisRows40.FinalStarts.decFinal
      (AspisCharge40.classifier40 AspisOneTx.decodePairS) s := by
    obtain ⟨own,pend,g,p,m,c,decoded,follow,bad⟩ := hit
    exact ⟨own,pend,g,p,m,c,decoded,follow,bad.1⟩
  have hh := (hit_iff AspisRows40.FinalStarts.decFinal
    (AspisCharge40.classifier40 AspisOneTx.decodePairS)
    (eval H (canon A)).1.length _ _).mpr ⟨s,selected,causal⟩
  exact if_pos hh

#print axioms scan_suffix
#print axioms run_seq_origins
#print axioms run_lift_origins
#print axioms game_no_verifier
#print axioms verifier_index_after_game
#print axioms ledger_output
#print axioms same_site_ledger
#check @same_site_ledger
end AspisRR.Round41
end
```

### Clean compiler checks and axiom output

```text
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/rr/objs-x20:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
source_revision=075e34e387576793a0a3006aac48ca8912fd7e1a
49d4efbff8b750fc05dcccf727a6b7de8b489e088a8a98023d38d96a2950ef41  /home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR41SameSite.lean
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR41SameSite.lean:70:34: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR41SameSite.lean:73:35: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR41SameSite.lean:97:28: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR41SameSite.lean:151:8: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
'AspisRR.Round41.scan_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.run_seq_origins' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.run_lift_origins' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.game_no_verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.verifier_index_after_game' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.ledger_output' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.same_site_ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
@same_site_ledger : ∀ {Tape Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary)
  (D : LiteralByteProtocol.Decoder) (H : Bytes → State),
  have P := erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
  have T :=
    VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
  have A := Round34.forgeryProver P;
  ∀ s ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable (eval H (ChargePrefix.charged D A)).1,
    (run H T).2.2.1[s.index]? = some Origin.verifier →
      siteHit AspisRows40.FinalStarts.decFinal
          (FinalClassifier (fun x => Round35.exactWhole D A (snapshot H T)) (snapshot H T).output) s →
        s ∈
            scan AspisRows40.FinalStarts.decFinal (eval H (canon A)).1.length (eval H (Round32.rowCampaign D A)).2.1
              (eval H (Round32.rowCampaign D A)).2.2 ∧
          VerifierPrefix.score (eval H (Round32.rowCampaign D A)).2 = 1
```

## AspisRR41SharpFreshKS.lean

SHA256 `abac68360b351e2ccd73a88beca51de3bf22fa1b955e9dfc08977e4b55c4fa0f`; clean attempt `rr-r41-sharp-3`.

| Theorem | Source line |
| --- | --- |
| coupled_left | 23 |
| coupled_right | 30 |
| cover_score | 37 |
| sharper_freshKS | 60 |

```lean
import AspisRR41FreshBound

/-! Composition for the instrumented model, retaining every named loss. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round41
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace AspisRR.KSSelectedScan
open AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
attribute [local instance] Classical.propDecidable
variable {O R : Type}

/-- Analysis-only replay on the SAME oracle; neither output is resampled. -/
def coupled (P : Program Bytes State O) (Q : Program Bytes State R) :=
  bind P fun o => bind (OracleProgramRecording.record Q) fun v => .done (o,v)

theorem coupled_left (P : Program Bytes State O) (Q : Program Bytes State R) (f : O → ℚ) :
    lazyMean (coupled P Q) emptyTable (fun r => f r.2.1) =
      lazyMean P emptyTable (fun r => f r.2) := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simp only [coupled, eval_bind, OracleProgramRecording.eval_record, eval]

theorem coupled_right (P : Program Bytes State O) (Q : Program Bytes State R)
    (f : View Bytes State R → ℚ) :
    lazyMean (coupled P Q) emptyTable (fun r => f r.2.2) = lazyMean Q emptyTable f := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simp only [coupled, eval_bind, OracleProgramRecording.eval_record, eval]

private theorem cover_score (e a b c d f : Prop) (v : ℚ) (hv : 0 ≤ v)
    (cover : e → a ∨ b ∨ c ∨ d ∨ v = 1 ∨ f) :
    indicator e ≤ indicator a + indicator b + indicator c + indicator d + v + indicator f := by
  have base := indicator_mono cover
  have h1 := indicator_or_le a (b ∨ c ∨ d ∨ v = 1 ∨ f)
  have h2 := indicator_or_le b (c ∨ d ∨ v = 1 ∨ f)
  have h3 := indicator_or_le c (d ∨ v = 1 ∨ f)
  have h4 := indicator_or_le d (v = 1 ∨ f)
  have h5 := indicator_or_le (v = 1) f
  have val : indicator (v = 1) ≤ v := by
    by_cases h : v = 1
    · simp [indicator, h]
    · simpa only [indicator, if_neg h] using hv
  linarith only [base,h1,h2,h3,h4,h5,val]

/-- The simulator starts have their OWN kappa-only term, not a row charge. -/
def simulatorTerm (Q : Nat) : ℚ := BinCombinedMerkleCollision.kappa Q

def samplerTerm (c_sample Q_P : Nat) : ℚ :=
  ((c_sample*Q_P : Nat):ℚ) * AspisPerStep.RowStarts.capMax

/-- B bounds all pre-verifier occurrences. It appears ONLY in collision
budgets; there is no B*capMax. Source/provider/path obligations are retained. -/
theorem sharper_freshKS (B Q_H Q_P n c c_sample : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (sampleCap : SamplerQueryCap sample c_sample)
    (runs : Public → History → Law PVSim.Round23.Run)
    (code : Fin n → Public → History → Program Bytes State (JointCall PVSim.Round23.Run))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (PVSim.Round23.simulator runs) n code)
    (source : SourcePathsFixed (PVSim.Round23.simulator runs) PVSim.Round23.drawn PVSim.Round23.path)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let P := erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let T := VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let whole := Round35.exactWhole D (Round34.forgeryProver P) (Tape := PVSim.Round23.Run)
    (∀ H : Bytes → State, (eval H P).1.length ≤ B) →
    (∀ H : Bytes → State, (eval H (erase T)).2.1.hashCalls ≤ Q_H ∧
      (eval H (erase T)).2.1.proverCalls ≤ Q_P) →
    (∀ H : Bytes → State, ∀ v ∈ (run H T).2.2.2,
      DecoderPathsFixed H (run H T).1 v.history v.call
        (PVSim.Round23.path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H T).2.1.1.forgery
          (whole (snapshot H T)) v.history v.after)) →
    lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round40.own T))) ≤
      BinCombinedMerkleCollision.kappa (B+1111) +
        (Q_H:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40 +
          1/(2:ℚ)^126 + simulatorTerm (B+1111) + samplerTerm c_sample Q_P := by
  intro P T whole budget work decoder
  let A := Round34.forgeryProver P
  let N := AspisR33.exp D A
  let J := coupled (observe T) N
  let fresh := fun s : Snapshot PVSim.Round23.Run (Outcome × Bool) =>
    HonestIdeal.coinScore (RootSplit.FreshKS (Round40.own T)) (s.log,s.output)
  let coll := fun v : RawCutProverCompiler.RunView => indicator
    (RecordedBinaryExperimentBin.binaryCollision (B+1111) v)
  let paid := fun s : Snapshot PVSim.Round23.Run (Outcome × Bool) => indicator (PaidHit s)
  let samp := fun s : Snapshot PVSim.Round23.Run (Outcome × Bool) => indicator
    (FinalOriginHit .sampler (fun _ => whole s) s)
  let sim := fun s : Snapshot PVSim.Round23.Run (Outcome × Bool) => indicator
    (FreshSimulatorStart PVSim.Round23.drawn (fun _ => whole s) s)
  let bank := fun v : RawCutProverCompiler.RunView => mean (fun coins => indicator (bankFailed v coins))
  have same : erase T = AspisRR.experiment D dV_aspisR33 P := erase_experiment D _ _
  have capA : ∀ H : Bytes → State, (eval H A).1.length ≤ B := by
    intro H
    simpa only [A, Round34.forgeryProver, eval_bind, eval, List.append_nil] using budget H
  have target : lazyMean (erase T) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round40.own T))) =
      lazyMean J emptyTable (fun r => fresh r.2.1) := by
    rw [coupled_left]
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    rw [eval_observe]
    exact congrArg (HonestIdeal.coinScore (RootSplit.FreshKS (Round40.own T)))
      (run_projection H T).symm
  have union : lazyMean J emptyTable (fun r => fresh r.2.1) ≤
      lazyMean J emptyTable (fun r => coll r.2.2 + paid r.2.1 + samp r.2.1 + sim r.2.1 +
        ledgerScore D P r.2.1 + bank r.2.2) := by
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    simp only [J, coupled, eval_bind, OracleProgramRecording.eval_record, eval, eval_observe]
    change mean (fun coins => indicator
      (RootSplit.FreshKS (Round40.own T) ((snapshot H T).log,(snapshot H T).output) coins)) ≤ _
    have pointwise (coins : HonestIdeal.Coins) := cover_score
      (RootSplit.FreshKS (Round40.own T) (eval H (erase T)) coins)
      _ _ _ _ _ (ledgerScore D P (snapshot H T))
      (by unfold ledgerScore Round34.rrVerifierScore VerifierPrefix.score; exact indicator_nonneg _)
      (fresh_split sample code nc pc adv D B budget H coins)
    have bound := mean_mono pointwise
    simp only [HonestIdeal.mean_add, mean_const] at bound
    rw [← run_projection H T] at bound
    exact bound
  have collisionBound : lazyMean J emptyTable (fun r => coll r.2.2) ≤
      BinCombinedMerkleCollision.kappa (B+1111) := by
    rw [coupled_right]
    exact BinCombinedMerkleCollision.mass SelectedTranscriptParams.params.iv (B+1111) N
      (AspisR33.projected_first_reads D A B capA)
  have paidBound : lazyMean J emptyTable (fun r => paid r.2.1) ≤
      (Q_H:ℚ)*AspisPerStep.RowStarts.capMax := by
    rw [coupled_left]
    exact operational_paid_mass_semantic sample code nc pc adv Q_H D dV_aspisR33 (fun H => (work H).1)
  have sampleBound : lazyMean J emptyTable (fun r => samp r.2.1) ≤ samplerTerm c_sample Q_P := by
    rw [coupled_left]
    exact Round35.sampler_snapshot_mass sample c_sample Q_P sampleCap code nc pc adv D dV_aspisR33 whole
      (fun H => (work H).2)
  have total : ∀ H : Bytes → State, firstReads emptyTable (eval H (erase T)).1 ≤ B+1111 := by
    intro H
    rw [same]
    have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
    change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
      (eval H (HitMass.original D dV_aspisR33 A)).1 at logs
    rw [logs]
    exact (AspisRec40.CallBudget.firstReads_le_length _ _).trans (original_length D A H B capA)
  have simBound : lazyMean J emptyTable (fun r => sim r.2.1) ≤ simulatorTerm (B+1111) := by
    rw [coupled_left]
    exact Round35.simulator_snapshot_mass SelectedTranscriptParams.params.iv (B+1111) n c sample
      (PVSim.Round23.simulator runs) code provider law PVSim.Round23.drawn PVSim.Round23.path source
      nc pc adv D dV_aspisR33 whole total decoder
  have verifierBound : lazyMean J emptyTable (fun r => ledgerScore D P r.2.1) ≤
      AspisRowStarts40.verifierCharge40 := by
    rw [coupled_left]
    exact ledger_mass D P T same
  have bankBound : lazyMean J emptyTable (fun r => bank r.2.2) ≤ 1/(2:ℚ)^126 := by
    rw [coupled_right]
    apply le_trans _ (le_of_eq (lazyMean_const N emptyTable (1/(2:ℚ)^126)))
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    have h := GSConcreteByteDecoderBank.failure_small
      (AspisWide.GSConcreteReceivedWordInputs.fromWords
        (RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H N))
        (fun _ => RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H N)))
    simpa only [one_div_pow] using h.le
  simp only [lazyMean_add] at union
  rw [target]
  linarith only [union,collisionBound,paidBound,sampleBound,simBound,verifierBound,bankBound]

#print axioms coupled_left
#print axioms coupled_right
#print axioms sharper_freshKS
#check @sharper_freshKS
end AspisRR.Round41
end
```

### Clean compiler checks and axiom output

```text
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/rr/objs-x20:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
source_revision=075e34e387576793a0a3006aac48ca8912fd7e1a
abac68360b351e2ccd73a88beca51de3bf22fa1b955e9dfc08977e4b55c4fa0f  /home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR41SharpFreshKS.lean
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR41SharpFreshKS.lean:49:29: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
'AspisRR.Round41.coupled_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.coupled_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round41.sharper_freshKS' depends on axioms: [propext, Classical.choice, Quot.sound]
sharper_freshKS : ∀ (B Q_H Q_P n c c_sample : ℕ) (sample : ℕ → Fin n → Program Bytes State Public),
  SamplerQueryCap sample c_sample →
    ∀ (runs : Public → History → Law PVSim.Round23.Run)
      (code : Fin n → Public → History → Program Bytes State (JointCall PVSim.Round23.Run)),
      ChronologicalProviderFixed n c code →
        ConditionalTableLawFixed (PVSim.Round23.simulator runs) n code →
          SourcePathsFixed (PVSim.Round23.simulator runs) PVSim.Round23.drawn PVSim.Round23.path →
            ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder),
              have P :=
                erase
                  (VisitTrace.game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
              have T :=
                VisitTrace.experiment D dV_aspisR33
                  (VisitTrace.game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
              have whole := Round35.exactWhole D (Round34.forgeryProver P);
              (∀ (H : Bytes → State), (eval H P).1.length ≤ B) →
                (∀ (H : Bytes → State),
                    (eval H (erase T)).2.1.hashCalls ≤ Q_H ∧ (eval H (erase T)).2.1.proverCalls ≤ Q_P) →
                  (∀ (H : Bytes → State),
                      ∀ v ∈ (run H T).2.2.2,
                        DecoderPathsFixed H (run H T).1 v.history v.call
                          (PVSim.Round23.path v.publicInput v.history v.call)
                          (ParsedAttachment.finalObserver (run H T).2.1.1.forgery (whole (snapshot H T)) v.history
                            v.after)) →
                    lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round40.own T))) ≤
                      BinCombinedMerkleCollision.kappa (B + 1111) + ↑Q_H * AspisPerStep.RowStarts.capMax +
                              AspisRowStarts40.verifierCharge40 +
                            1 / 2 ^ 126 +
                          simulatorTerm (B + 1111) +
                        samplerTerm c_sample Q_P
```

