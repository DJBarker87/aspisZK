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
