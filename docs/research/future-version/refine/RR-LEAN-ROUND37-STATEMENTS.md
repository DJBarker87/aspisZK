# Round 37 full statements and proofs

## AspisRR37DrawnRoot.lean

```lean
import AspisRR23SelectedCap
import AspisRowStarts

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
open FS AspisR1
namespace Round37
attribute [local instance] Classical.propDecidable
/-- The guarded path Props suffice at classifier-selected successful starts.
Scope and draw freshness are not substituted for these path attachments. -/
theorem selected_root_drawn {O : Type} (iv : State) (Q : Nat)
    (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
    (source : SourcePathsFixed S drawn path)
    (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (complete : (h.log ++ ow.1.log).Sublist r.1)
    (final : (FinalObserver Tape))
    (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) final)
    (i : Nat) (av : Bytes × State) (selected : i ∈ (final ow.1).selected)
    (position : ow.1.log[i]? = some av)
    (decoded : AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) ≠ none) :
    ∃ root suffixes, path x h ow.1 i = some (root,suffixes) ∧
      root ∈ (final ow.1).roots ∧ root ∈ (drawn x h ow.1).roots ∧
      AspisRR.OriginPath.Recorded H r.1 (final ow.1).target root suffixes := by
  obtain ⟨sourceRoot, targetRoot, suffixes, annotation, targetMem, targetPath, targetState⟩ :=
    decoder i av selected position decoded
  obtain ⟨sourceMem, sourcePath, sourceState⟩ := source x h ow supported positive H
    (fun q hq => consistent q (complete.subset hq)) i av sourceRoot suffixes position annotation
  have recordedPrefix : (h.log ++ ow.1.log.take i).Sublist r.1 :=
    ((List.Sublist.refl h.log).append (List.take_sublist i ow.1.log)).trans complete
  have equal : AspisRR.OriginPath.state H (x.pubBytes) sourceRoot suffixes =
      AspisRR.OriginPath.state H (final ow.1).target targetRoot suffixes :=
    AspisRR.ReadScope.bytes_injective (sourceState.symm.trans targetState)
  have rootsEqual := AspisRR.OriginPath.root_eq_of_state_eq iv Q H r consistent budget
    outside (x.pubBytes) (final ow.1).target sourceRoot targetRoot suffixes
    (sourcePath.trans recordedPrefix) targetPath equal
  subst targetRoot
  exact ⟨sourceRoot,suffixes,annotation,targetMem,sourceMem,targetPath⟩


#print axioms selected_root_drawn
#check @selected_root_drawn
end Round37
end AspisRR.Repaired
end
```

## AspisRR37ProducedRoots.lean

```lean
import AspisRR36AttachedOrigins
import AspisRR37DrawnRoot
import AspisRR35SnapshotOrigins

/-! A named produced-root observer for a fixed instrumented execution.
Replay runs the SAME deterministic code and fixed seed schedule on the
recorded oracle answers; it does not choose a representative private tape.
All actual calls, including rejected calls, contribute their source draws.
This is an analysis observer, not a claim about emitted instrumentation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round37
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace AspisRR.KSSelectedScan
open AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4
variable {Tape O : Type}
attribute [local instance] Classical.propDecidable

/-- Oracle agreement on the actual reads preserves private invocation data,
origins, and complete suffixes, as well as public output. -/
theorem run_agrees (T : Trace Tape O) (H G : Bytes → State)
    (agree : ∀ av ∈ (run H T).1, G av.1 = av.2) : run G T = run H T := by
  induction T with
  | done o => rfl
  | ask origin a next ih =>
    have atHead : G a = H a := agree (a,H a) (by simp only [run, List.mem_cons, true_or])
    have tail := ih (H a) (fun av mem => agree av (List.mem_cons_of_mem _ mem))
    simp only [run, atHead, tail]
  | visit x h call next ih =>
    have tail := ih agree
    simp only [run, tail]

/-- The complete public read log uniquely replays this fixed trace. -/
theorem replay_run (T : Trace Tape O) (H : Bytes → State) :
    run (OracleProgramReplay.oracleOf (run H T).1) T = run H T := by
  apply run_agrees
  intro av mem
  have consistent : ∀ q ∈ (run H T).1, q.2 = H q.1 := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact FS.eval_consistent H (erase T)
  exact (OracleProgramReplay.oracleOf_eq H (run H T).1 consistent av.1
    (List.mem_map.mpr ⟨av,mem,rfl⟩)).trans (consistent av mem).symm

/-- Every source-drawn/received root in every actual invocation. The observer
is fixed once T and the independently supplied source draws are fixed. -/
def produced (T : Trace Tape (Outcome × Bool)) (drawn : DrawsObserver Tape)
    (r : AspisRR.Run) : List State :=
  ((run (OracleProgramReplay.oracleOf r.1) T).2.2.2).flatMap
    (fun v => (drawn v.publicInput v.history v.call).roots)

/-- Exact equality, not an inclusion premise on the observer. -/
theorem produced_at (T : Trace Tape (Outcome × Bool)) (drawn : DrawsObserver Tape)
    (H : Bytes → State) :
    produced T drawn (eval H (erase T)) =
      ((run H T).2.2.2).flatMap (fun v => (drawn v.publicInput v.history v.call).roots) := by
  unfold produced
  rw [← congrArg Prod.fst (run_projection H T), replay_run]

/-- Original RootSplit freshness for this named observer is EXACTLY freshness
against all actual invocation draws, including rejected and cached work. -/
theorem fresh_roots_iff (T : Trace Tape (Outcome × Bool)) (drawn : DrawsObserver Tape)
    (H : Bytes → State) :
    ¬ RootSplit.Reused (produced T drawn) (eval H (erase T)) ↔
      ∀ v ∈ (run H T).2.2.2,
        ∀ root ∈ ParsedAttachment.parsedRoots (run H T).2.1.1.forgery.stored,
          root ∉ (drawn v.publicInput v.history v.call).roots := by
  rw [ParsedClassifierAttachment.fresh_iff, produced_at]
  have output := congrArg Prod.snd (run_projection H T)
  change (run H T).2.1 = (eval H (erase T)).2 at output
  rw [← output]
  simp only [List.mem_flatMap]
  constructor
  · intro fresh v member root parsed drawnRoot
    exact fresh root parsed ⟨v,member,drawnRoot⟩
  · rintro fresh root parsed ⟨v,member,drawnRoot⟩
    exact fresh v member root parsed drawnRoot

#print axioms run_agrees
#print axioms replay_run
#print axioms produced_at
#print axioms fresh_roots_iff
#check @fresh_roots_iff
end AspisRR.Round37
end
```

## AspisRR37SimulatorAssociation.lean

```lean
import AspisRR37ProducedRoots

/-! The actual simulator-origin arm is charged by kappa, with no capMax
charge for simulator starts. The verifier-ledger comparison is separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round37
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace AspisRR.KSSelectedScan
open AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4
variable {Tape : Type}
attribute [local instance] Classical.propDecidable

/-- Each selected hit IN a call is attached to an actual drawn root off the
charged collision event. The annotation retains this site's index/suffixes. -/
theorem call_hit_root {O : Type} (iv : State) (Q : Nat)
    (S : Repaired.Simulator Tape) (drawn : DrawsObserver Tape) (path : PathsObserver Tape)
    (source : SourcePathsFixed S drawn path)
    (x : Public) (h : History) (ow : JointCall Tape × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (complete : (h.log ++ ow.1.log).Sublist r.1)
    (after : List (Bytes × State)) (input : Input)
    (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1)
      (ParsedAttachment.finalObserver input whole h after))
    (s : Site Bytes State)
    (member : s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table (ow.1.log ++ after))
    (within : s.index < ow.1.log.length)
    (hit : siteHit AspisRows40.FinalStarts.decFinal
      (attached (AspisAcceptance.bad AspisOneTx.decodePairS) input.statement whole) s) :
    ∃ root suffixes, path x h ow.1 s.index = some (root,suffixes) ∧
      root ∈ ParsedAttachment.parsedRoots input.stored ∧
      root ∈ (drawn x h ow.1).roots ∧
      AspisRR.OriginPath.Recorded H r.1 input.statement.pubBytes root suffixes := by
  obtain ⟨pre,eq,idx,tab,_,decoded⟩ := scan_spec _ _ _ _ s member
  have idx' : s.index = pre.length := by simpa only [Nat.zero_add] using idx
  have combinedPosition : (ow.1.log ++ after)[s.index]? = some (s.address,s.answer) := by
    rw [eq,idx']; simp
  have position : ow.1.log[s.index]? = some (s.address,s.answer) := by
    simpa only [List.getElem?_append, if_pos within] using combinedPosition
  have chosen := ParsedAttachment.attached_site_selected input whole h after ow.1 s member within hit
  have combinedBefore : AspisRR.LazyContext.finalTable h.table
      ((ow.1.log ++ after).take s.index) = s.before := by
    rw [eq,idx',List.take_left,KSCanonicalCap.finalTable_eq_applyTrace,← tab]
  have before : AspisRR.LazyContext.finalTable h.table (ow.1.log.take s.index) = s.before := by
    simpa only [List.take_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt within),
      List.take_zero, List.append_nil] using combinedBefore
  apply Repaired.Round37.selected_root_drawn iv Q S drawn path source x h ow supported positive
    H r consistent budget outside complete (ParsedAttachment.finalObserver input whole h after)
    decoder s.index (s.address,s.answer) chosen position
  rw [before]
  exact decoded

/-- Every actual simulator-origin event (including round 36's arm) has a
parsed root drawn by an ACTUAL invocation, unless the common collision fires. -/
theorem simulator_hit_root (iv : State) (Q n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (S : Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (whole : Round35.SnapshotWhole Tape) (H : Bytes → State) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    firstReads emptyTable (eval H (erase T)).1 ≤ Q →
    (∀ v ∈ (run H T).2.2.2, DecoderPathsFixed H (run H T).1 v.history v.call
      (path v.publicInput v.history v.call)
      (ParsedAttachment.finalObserver (run H T).2.1.1.forgery
        (whole (snapshot H T)) v.history v.after)) →
    FinalOriginHit .simulator (fun _ => whole (snapshot H T)) (snapshot H T) →
    BinCombinedMerkleCollision.Coll iv Q (eval H (erase T)) ∨
      ∃ v ∈ (run H T).2.2.2,
        ∃ root ∈ ParsedAttachment.parsedRoots (run H T).2.1.1.forgery.stored,
          root ∈ (drawn v.publicInput v.history v.call).roots := by
  intro T budget decoder hit
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q (eval H (erase T))
  · exact Or.inl collision
  right
  have marked := (loggedHit_eq .simulator AspisRows40.FinalStarts.decFinal _ H T emptyTable).mp hit
  obtain ⟨v,member,s,selected,within,bad⟩ := operational_simulator_localization
    AspisRows40.FinalStarts.decFinal _ H n c sample code provider nc pc adv D d marked
  obtain ⟨weight,support,positive⟩ := operational_visit_support H n sample S code law nc pc adv D d v member
  have complete := (operational_visit_complete H n c sample code provider nc pc adv D d v member).2
  have trace := congrArg Prod.fst (run_projection H T)
  have dec := decoder v member
  rw [trace] at complete dec
  obtain ⟨root,suffixes,_,parsed,drawnRoot,_⟩ := call_hit_root iv Q S drawn path source
    v.publicInput v.history (v.call,weight) support positive H (eval H (erase T))
    (FS.eval_consistent H (erase T)) budget collision complete v.after
    (run H T).2.1.1.forgery (whole (snapshot H T)) dec s selected within bad
  exact ⟨v,member,root,parsed,drawnRoot⟩

/-- The SAME original FreshKS event's simulator arm costs one kappa(Q).
No simulator work appears multiplied by capMax. Extractor coins are retained. -/
theorem freshKS_simulator_mass (iv : State) (Q n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (S : Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (whole : Round35.SnapshotWhole Tape) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H : Bytes → State, ∀ v ∈ (run H T).2.2.2,
      DecoderPathsFixed H (run H T).1 v.history v.call (path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H T).2.1.1.forgery
          (whole (snapshot H T)) v.history v.after)) →
    lazyMean (observe T) emptyTable (fun r => HonestIdeal.coinScore
      (fun rr coins => RootSplit.FreshKS (produced T drawn) rr coins ∧
        FinalOriginHit .simulator (fun _ => whole r.2) r.2) (r.2.log,r.2.output)) ≤
      BinCombinedMerkleCollision.kappa Q := by
  intro T budget decoder
  apply le_trans _ (Round35.simulator_snapshot_mass iv Q n c sample S code provider law
    drawn path source nc pc adv D d whole budget decoder)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  rw [eval_observe]
  unfold HonestIdeal.coinScore
  rw [← mean_const (X := HonestIdeal.Coins) (indicator
    (FreshSimulatorStart drawn (fun _ => whole (snapshot H T)) (snapshot H T)))]
  apply mean_mono
  intro coins
  change indicator (RootSplit.FreshKS (produced T drawn)
    ((snapshot H T).log,(snapshot H T).output) coins ∧
      FinalOriginHit .simulator (fun _ => whole (snapshot H T)) (snapshot H T)) ≤ _
  apply indicator_mono
  rintro ⟨fresh,hit⟩
  refine ⟨?_,hit⟩
  apply (fresh_roots_iff T drawn H).mp
  have eq := run_projection H T
  change ((snapshot H T).log,(snapshot H T).output) = eval H (erase T) at eq
  rw [← eq]
  exact fresh.2

/-- Original RR FreshKS reaches the exact round-36 origin arms, retaining
its collision and private-bank alternatives. In the simulator arm the SAME
freshness is now against actual invocation draws, with no inclusion premise. -/
theorem freshKS_origin_split (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (T : Trace Tape (Outcome × Bool))
    (same : erase T = AspisRR.experiment D AspisR33.dV_aspisR33 P)
    (drawn : DrawsObserver Tape) (B : Nat)
    (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B)
    (H : Bytes → State) (coins : HonestIdeal.Coins)
    (fresh : RootSplit.FreshKS (produced T drawn)
      (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P)) coins)
    (clean : ¬ RecordedBinaryExperimentBin.binaryCollision (B+1111)
      (eval H (AspisR33.exp D (Round34.forgeryProver P)))) :
    let whole : FinalWhole := fun _ => Round35.exactWhole D (Round34.forgeryProver P) (snapshot H T)
    FinalOriginHit .adversary whole (snapshot H T) ∨
    FinalOriginHit .sampler whole (snapshot H T) ∨
    FreshSimulatorStart drawn whole (snapshot H T) ∨
    FinalOriginHit .verifier whole (snapshot H T) ∨
    GSConcreteByteDecoderBank.failed
      (AspisWide.GSConcreteReceivedWordInputs.fromWords
        (RawCutWordsFromRunExecutableBin.initialWordsFromRun
          (eval H (AspisR33.exp D (Round34.forgeryProver P))))
        (fun _ => RawCutWordsFromRunExecutableBin.finalWordFromRun
          (eval H (AspisR33.exp D (Round34.forgeryProver P))))) coins := by
  intro whole
  obtain (⟨unused,hit⟩ | bank) := Round34.freshKS_prefix_or_bank D P B budget
    (produced T drawn) H coins fresh clean
  · have roots : ∀ v ∈ (run H T).2.2.2,
        ∀ root ∈ ParsedAttachment.parsedRoots (run H T).2.1.1.forgery.stored,
          root ∉ (drawn v.publicInput v.history v.call).roots := by
      apply (fresh_roots_iff T drawn H).mp
      rw [same]
      exact unused
    rcases Round35.exact_prefix_origins D P T same H hit with adv | sampler | sim | verifier
    · exact Or.inl adv
    · exact Or.inr (Or.inl sampler)
    · exact Or.inr (Or.inr (Or.inl ⟨roots,sim⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl verifier)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr bank)))

#print axioms freshKS_origin_split
#check @freshKS_origin_split

#print axioms call_hit_root
#print axioms simulator_hit_root
#print axioms freshKS_simulator_mass
#check @call_hit_root
#check @simulator_hit_root
#check @freshKS_simulator_mass
end AspisRR.Round37
end
```

## Unchanged hypothesis definitions: AspisRR23Targets.lean

```lean
import AspisRR23Observers

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
attribute [local instance] Classical.propDecidable
open AspisRR.Fixed
/-- Whole call, including rejected work; programming is covered by S2. -/
def S6PrimeFixed (S : (Simulator Tape)) (scope : (ScopeObserver Tape)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ∀ av ∈ ow.1.log, av.1 ∈ scope x h ow.1

/-- Guesses are fixed BEFORE the call. Public nonce/digest metadata is not
claimed unpredictable. Both private draws and received answers are included.
The source law must charge prior cache hits, guesses and aliases explicitly. -/
def DrawHit (d : Draws) (guesses : Finset Bytes) : Prop :=
  (∃ label ∈ d.labels, label ∈ guesses) ∨
    (∃ root ∈ d.roots, bytes root ∈ guesses)

/-- Certified reachable histories share S1's domain. The finite inventory
covers the table, recorded inputs/outputs AND independently supplied pre-call
knowledge. Arbitrary histories retain an explicit conservative outside charge. -/
def DrawsFresh (S : (Simulator Tape)) (drawn : (DrawsObserver Tape))
    (reachable : History → Prop) (inventory : History → PriorInventory)
    (externalKnowledge : History → Finset Bytes)
    (charge outsideCharge : History → ℚ) : Prop :=
  (∀ h, reachable h → HistoryInvariant inventory externalKnowledge h) ∧
  ∀ x h, 0 ≤ charge h ∧ 0 ≤ outsideCharge h ∧
    probability (S x h) (fun r => DrawHit (drawn x h r) (inventory h).knowledge) ≤
      if reachable h ∧ HistoryInvariant inventory externalKnowledge h
      then charge h else outsideCharge h

/-- Same public metadata, local randomness and received answers: changing
prior history cannot change provenance. This is NOT inferred from final log. -/
def DrawsCausal (S : Simulator Tape) (source : SourceObserver Tape)
    (drawn : DrawsObserver Tape) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ h' ow',
    ow' ∈ S x h' → 0 < ow'.2 →
    (source x h ow.1).coins = (source x h' ow'.1).coins →
    (source x h ow.1).answers = (source x h' ow'.1).answers →
    (source x h ow.1).draws.pubData = (source x h' ow'.1).draws.pubData →
    drawn x h ow.1 = drawn x h' ow'.1

def S2PlusFixed (S : (Simulator Tape))
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : (OpenedObserver Tape)) (trace : (CompletionObserver Tape)) : Prop :=
  S2Plus S spec opened trace 22 3

def PoleSetBoundFixed {K : Type} (poles : PoleObserver K) : Prop :=
  ∀ x w h lambda, AspisR1.LiteralProtocol.relation x w →
    (poles w h lambda).card ≤ 856

def PoleAfterCommitFixed (S : (Simulator Tape))
    (pole commit : (ChronologyObserver Tape)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ i av,
    ow.1.log[i]? = some av → i ∈ pole x h ow.1 →
      ∃ j, j < i ∧ j ∈ commit x h ow.1

def S4Fixed (S : (Simulator Tape)) (c : Nat) (publication : (PublicationObserver Tape)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ow.1.log.length ≤ c ∧ publication x h ow.1 = ow.1.reply

def SourcePathsFixed (S : (Simulator Tape)) (drawn : (DrawsObserver Tape))
    (path : (PathsObserver Tape)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ H,
    (∀ av ∈ h.log ++ ow.1.log, av.2 = H av.1) →
    ∀ i av root suffixes,
      ow.1.log[i]? = some av → path x h ow.1 i = some (root,suffixes) →
      root ∈ (drawn x h ow.1).roots ∧
      AspisRR.OriginPath.Recorded H (h.log ++ ow.1.log.take i) x.pubBytes root suffixes ∧
      av.1.take 32 = bytes (AspisRR.OriginPath.state H x.pubBytes root suffixes)

def DecoderPathsFixed (H : Bytes → State) (log : List (Bytes × State))
    (h : History) (call : (JointCall Tape)) (path : PathAnnotation)
    (final : (FinalObserver Tape)) : Prop :=
  AspisRR.Obligations.DecoderPaths H log h call.toCallRecord (final call).target (final call).roots path
    (fun i => i ∈ (final call).selected)

end AspisRR.Repaired
end
```

## Unchanged hypothesis definitions: AspisRRObligationDecoderPaths.lean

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

## Unchanged hypothesis definitions: AspisRR23Observers.lean

```lean
import AspisRR23Completion

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
open AspisRR.Fixed

/-- transcript.rs:8-12 at ea976ef67b6, private-leaf-salts cfg selected.
The selected domain is fixed bytes, never an address-builder parameter. -/
def openingStartAddress (variant : Fin 256) (semanticState : State) : Bytes :=
  [85,78,80,82,79,86,69,68,58,82,49,58,80,82,73,86,65,84,69,45,83,65,76,84,69,68,58,80,51] ++
    [variant] ++ bytes semanticState

/-- Reached prefix operand bundle. None means the statement digest was read
but the precommit call was not reached. [] means no public-prefix read.
Attempt identities and public operands are fixed by independent instrumentation;
failures and retries remain in this list, without a fabricated nonce. -/
structure AttemptPublic where
  attempt : Nat
  precommit : Option (Fin 256 × State × State)

def attemptPrefix (x : Public) (a : AttemptPublic) : List Bytes :=
  statementDigestAddress x :: (match a.precommit with
    | none => []
    | some (variant,digest,nonce) => [precommitAddress x variant digest nonce])

abbrev FinalObservation := AspisRR.Fixed.FinalObservation
/-- Fixed grammar DATA, interpreted only by the round-18 byte constructors.
The source join must attach operands to reached local values, including
rejected attempts; this list is not a list of arbitrary byte addresses. -/
inductive OwnFrame where
  | leaf (tag : Fin 256) (payload : Bytes) (salt : State)
  | node (left right : State)
  | openingStart (variant : Fin 256) (semanticState : State)
  | start (root : State)
  | semantic (state : State) (row : Nat) (tag : Fin 256) (payload : Bytes)
  | opening (state : State) (row : Nat) (payload : Bytes)
  | challenge (state : State)
  | advance (state : State)

def frameAddress (x : Public) : OwnFrame → Bytes
  | .leaf tag payload salt => saltedLeafAddress tag payload salt
  | .node l r => nodeAddress l r
  | .openingStart variant state => openingStartAddress variant state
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
  attempts : List AttemptPublic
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

abbrev SourceObserver (Tape : Type) := Public → History → JointCall Tape → SourceCall
abbrev DrawsObserver (Tape : Type) := Public → History → JointCall Tape → Draws
abbrev ScopeObserver (Tape : Type) := Public → History → JointCall Tape → List Bytes
abbrev ChronologyObserver (Tape : Type) := Public → History → JointCall Tape → Finset Nat
abbrev PublicationObserver (Tape : Type) := Public → History → JointCall Tape → Reply
abbrev PathsObserver (Tape : Type) := Public → History → JointCall Tape → PathAnnotation

def sourceFootprint (source : (SourceObserver Tape)) (x : Public) (h : History)
    (r : JointCall Tape) : List Bytes :=
  let s := source x h r
  s.attempts.flatMap (attemptPrefix x) ++ s.frames.map (frameAddress x)

def DrawsAdmissible (source : (SourceObserver Tape)) (drawn : (DrawsObserver Tape)) : Prop :=
  drawn = fun x h r => (source x h r).draws

def ScopeAdmissible (source : (SourceObserver Tape)) (scope : (ScopeObserver Tape)) : Prop :=
  scope = sourceFootprint source

def CompletionAdmissible (source : (SourceObserver Tape))
    (trace : (CompletionObserver Tape)) (opened : (OpenedObserver Tape)) : Prop :=
  trace = (fun x h r => (source x h r).completion) ∧
  opened = (fun x h r => (source x h r).opened)

def ChronologyAdmissible (source : (SourceObserver Tape))
    (pole commit : (ChronologyObserver Tape)) : Prop :=
  pole = (fun x h r => (source x h r).poleReads) ∧
  commit = (fun x h r => (source x h r).commitReads)

def PublicationAdmissible (source : (SourceObserver Tape))
    (publication : (PublicationObserver Tape)) : Prop :=
  publication = fun x h r => (source x h r).publication

/-- Exact annotation AND coverage; no always-None escape at a source site. -/
def SourcePathsAdmissible (source : (SourceObserver Tape)) (path : (PathsObserver Tape)) : Prop :=
  path = (fun x h r => (source x h r).paths) ∧
  ∀ x h r i, i ∈ (source x h r).sourceSites ↔ path x h r i ≠ none

abbrev FinalObserver (Tape : Type) := JointCall Tape → FinalObservation

def DecoderAdmissible (parsed : (FinalObserver Tape)) (final : (FinalObserver Tape)) : Prop :=
  final = parsed

/-- Emitted witness/lambda slot set. Lambda is explicit: a set chosen after
seeing chi would have the wrong quantifiers. K is supplied by the field join. -/
abbrev PoleObserver (K : Type) := Witness → History → K → Finset K

def PoleSetAdmissible {K : Type} (emitted poles : PoleObserver K) : Prop :=
  poles = emitted

end AspisRR.Repaired
end
```

## Unchanged hypothesis definitions: AspisRRRootSplit.lean

```lean
import AspisRRHonestChain
import AspisOneTxMergedRecovery

/-! Root-split public chain, without full-log-to-cut read-back. Produced roots
are observer DATA: identifying them with actual S calls is still an obligation.
No new probability/security hypothesis is introduced by the split. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RootSplit
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.HonestIdeal AspisRR.LazyContext AspisRR.Operational

/-- Exactly the three stored model roots, only on a successful summed parse. -/
def Reused (produced : Run → List State) (r : Run) : Prop :=
  ∃ p, AspisOneTx.parseSummed r.2.1.forgery.stored = some p ∧
    ∃ k < 3, OraclePortBatchDraft.committedRoot p k ∈ produced r

def FreshKS (produced : Run → List State) (r : Run) (c : Coins) : Prop :=
  KSFailure r c ∧ ¬ Reused produced r

def ReusedAccept (produced : Run → List State) (r : Run) (_c : Coins) : Prop :=
  r.2.2 = true ∧ NewStatement r ∧ Reused produced r

/-- Mixed-root proofs go to the reused branch if ANY of their three roots
was produced by S. The fresh branch requires all three to be new. -/
theorem ideal_win_root_split (produced : Run → List State)
    (r : Run) (c : Coins) (hw : Win_h r) :
    FreshKS produced r c ∨ ReusedAccept produced r c ∨ WHSuccess r c := by
  classical
  by_cases hr : Reused produced r
  · exact Or.inr (Or.inl ⟨hw.1,hw.2.1,hr⟩)
  · rcases ideal_win_split r c hw with hk | hh
    · exact Or.inl ⟨hk,hr⟩
    · exact Or.inr (Or.inr hh)

theorem root_split_score (produced : Run → List State) (r : Run) :
    honestTest r ≤ coinScore (FreshKS produced) r +
      (coinScore (ReusedAccept produced) r + coinScore WHSuccess r) := by
  classical
  have h : ∀ c : Coins, honestTest r ≤ indicator (FreshKS produced r) c +
      (indicator (ReusedAccept produced r) c + indicator (WHSuccess r) c) := by
    intro c
    by_cases hw : Win_h r
    · have hs := ideal_win_root_split produced r c hw
      by_cases hf : FreshKS produced r c <;>
        by_cases hr : ReusedAccept produced r c <;>
        by_cases hh : WHSuccess r c <;>
        simp_all [honestTest,indicator]
    · unfold honestTest indicator
      rw [if_neg hw]
      split <;> split <;> split <;> norm_num
  have hm := mean_mono h
  simpa only [mean_const,mean_add,coinScore] using hm

/-- The exact ideal masses to be bounded, rather than an assumed KS estimate
for the whole programmed log. This is a model event decomposition. -/
theorem ideal_root_split_mass {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (produced : Run → List State)
    (P : Tape → Program Bytes State (Outcome × Bool)) :
    mean (fun t => honestMass (P t)) ≤
      mean (fun t => lazyMean (P t) (fun _ => none) (coinScore (FreshKS produced))) +
      (mean (fun t => lazyMean (P t) (fun _ => none) (coinScore (ReusedAccept produced))) +
       mean (fun t => lazyMean (P t) (fun _ => none) (coinScore WHSuccess))) := by
  have h := mean_mono (fun t => lazy_le_add (P t) (fun _ => none)
    honestTest (coinScore (FreshKS produced))
    (fun r => coinScore (ReusedAccept produced) r + coinScore WHSuccess r)
    (root_split_score produced))
  have h2 := mean_mono (fun t => lazy_le_add (P t) (fun _ => none)
    (fun r => coinScore (ReusedAccept produced) r + coinScore WHSuccess r)
    (coinScore (ReusedAccept produced)) (coinScore WHSuccess) (fun _ => le_refl _))
  rw [mean_add] at h h2
  exact h.trans (add_le_add (le_refl _) h2)

/-- RR_honest public hybrid transport with the ideal endpoint split by roots.
S remains the existing named public-density premise, with its PoleSetBound,
PoleAfterCommit and HonestCompilerIdentities construction still open. The RHS
retains actual masses: neither the uniform KS join nor reuse is assumed away. -/
theorem RR_honest_round7_split {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i seed, ValidSample (sample i seed))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (Q_P : Nat) (budget : CallLimit Q_P adv 0)
    (δ : ℚ) (εSim εErase εAlias : Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (he : ∀ j < Q_P, 0 ≤ εSim j + εErase j + εAlias j)
    (S : PublicHybridDensity Q_P sample entry sim nc pc D d adv δ εSim εErase εAlias)
    (produced : Run → List State) :
    let P := publicIdealRunFamily sample sim nc pc D d adv
    mean (fun t => honestMass (realExperiment sample entry nc pc D d adv t)) ≤
      poleFactor δ ^ (8*Q_P) *
        (mean (fun t => lazyMean (P t) (fun _ => none) (coinScore (FreshKS produced))) +
         (mean (fun t => lazyMean (P t) (fun _ => none) (coinScore (ReusedAccept produced))) +
          mean (fun t => lazyMean (P t) (fun _ => none) (coinScore WHSuccess))) +
         ∑ j ∈ Finset.range Q_P, (εSim j + εErase j + εAlias j)) := by
  dsimp only
  have endpoint := ideal_root_split_mass produced
    (publicIdealRunFamily sample sim nc pc D d adv)
  conv at endpoint =>
    lhs
    rw [← ideal_family_eq sample valid sim nc pc D d adv]
  have transport := honest_public_campaign_transport sample entry sim nc pc D d adv Q_P
    budget δ εSim εErase εAlias hδ0 hδ1 he S
  unfold idealRunFamily at endpoint
  exact transport.trans (mul_le_mul_of_nonneg_left
    (add_le_add endpoint (le_refl _)) (pow_nonneg (inv_nonneg.mpr (by linarith)) _))

#check @ideal_win_root_split
#print axioms ideal_win_root_split
#check @root_split_score
#print axioms root_split_score
#check @ideal_root_split_mass
#print axioms ideal_root_split_mass
#check @RR_honest_round7_split
#print axioms RR_honest_round7_split
end AspisRR.RootSplit
end
```

