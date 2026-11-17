import AspisRR28VerifierPrefixMass

/-! Exact full-block localisation, retaining the terminal oracle decision.
The subsequent split preserves the row-start completion suffix. Neither split
asserts that an arbitrary terminal decision has no additional starts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed O R X M C Y : Type}
attribute [local instance] Classical.propDecidable

/-- No loss of bfollow's later completion reads at the row boundary. -/
theorem hits_append_exact (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (t : Table Bytes State) (pre after : List (Bytes × State)) :
    hitsChain3 dec bad t (pre ++ after) ↔
      PrefixHit dec bad t pre after ∨ hitsChain3 dec bad (advance t pre) after := by
  induction pre generalizing t with
  | nil => simp only [List.nil_append, PrefixHit, advance, List.foldl_nil, false_or]
  | cons av rest ih =>
      rcases av with ⟨a,v⟩
      simp only [List.cons_append, hitsChain3, PrefixHit, advance, List.foldl_cons]
      change (AspisRR.MarkedMass.Start dec bad t a ((a,v)::(rest ++ after)) ∨ _) ↔ _
      rw [ih]
      tauto

/-- A differently marked lifted prefix cannot acquire verifier origin from
its suffix; all its reads still advance the chronological table. -/
theorem originHit_other_lift_seq (origin actual : Origin) (different : actual ≠ origin)
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (P : Program Bytes State O) (k : O → Trace Tape R)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    OriginHit origin dec bad H (seq (lift actual P) k) t after ↔
      OriginHit origin dec bad H (k (eval H P).2) (advance t (eval H P).1) after := by
  rw [originHit_seq, originHit_lift]
  simp only [different, false_and, false_or, erase_lift]

/-- Derived syntactically for the actual game, with arbitrary sample/code,
including arbitrary sampler prefixes and rejected simulator calls. -/
theorem game_no_verifier_start
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    ¬ OriginHit .verifier dec bad H (game sample code nc pc adv j xs hs q h) t after := by
  induction adv generalizing j xs hs q h t after with
  | output f => exact not_false
  | hash a k ih =>
      simp only [game, OriginHit, mark, erase, eval, List.cons_append,
        AspisRR.MarkedMass.Hit, choose, reduceCtorEq, decide_false, Bool.false_eq_true,
        false_and, false_or]
      exact ih (H a) _ _ _ _ _ _ _
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · simp only [game, if_pos rel, invoke]
        rw [originHit_other_lift_seq .verifier .simulator (by decide)]
        exact ih _ _ _ _ _ _ _ _
      · simp only [game, if_neg rel]
        exact ih _ _ _ _ _ _ _ _
  | prove_h i k ih =>
      simp only [game]
      rw [originHit_other_lift_seq .verifier .sampler (by decide)]
      simp only [invoke]
      rw [originHit_other_lift_seq .verifier .simulator (by decide)]
      exact ih _ _ _ _ _ _ _ _

/-- The exact residual in final_classifier_mass_semantic localises to the
WHOLE verifier block at its ACTUAL incoming table. No collision/freshness or
query budget is needed for this equality, and no table is reset. -/
theorem final_verifier_block
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
    let G := game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let E := experiment D d G
    FinalOriginHit .verifier whole (snapshot H E) ↔
      hitsChain3 AspisRows40.FinalStarts.decFinal
        (FinalClassifier whole (snapshot H E).output)
        (advance emptyTable (eval H (erase G)).1)
        (eval H (AspisR33.HitMass.verifier D d (eval H (erase G)).2.forgery)).1 := by
  intro G E
  change LoggedHit .verifier _ _ (run H E).2.2.1 emptyTable (run H E).1 ↔ _
  rw [loggedHit_eq]
  change OriginHit .verifier _ _ H (seq G _) emptyTable [] ↔ _
  rw [originHit_seq]
  have absent := game_no_verifier_start AspisRows40.FinalStarts.decFinal
    (FinalClassifier whole (snapshot H E).output) sample code nc pc adv H
    0 [] [] 0 ⟨emptyTable,[],[]⟩ emptyTable
    ((eval H (erase (seq (lift (Tape := Tape) .verifier (AspisR33.HitMass.verifier D d
      (eval H (erase G)).2.forgery)) (fun ok => .done ((eval H (erase G)).2,ok))))).1 ++ [])
  rw [or_iff_right absent, originHit_seq, originHit_lift]
  simp only [OriginHit, mark, AspisRR.MarkedMass.Hit, true_and, or_false,
    erase, eval, List.append_nil]
  have exactHit := hits_append_exact AspisRows40.FinalStarts.decFinal
    (FinalClassifier whole (snapshot H E).output)
    (advance emptyTable (eval H (erase G)).1)
    (eval H (AspisR33.HitMass.verifier D d (eval H (erase G)).2.forgery)).1 []
  simpa only [List.append_nil, hitsChain3, or_false] using exactHit.symm

/-- Exact decomposition of the full verifier residual into row starts with
ALL terminal completion reads, and starts IN the terminal decision itself.
The pure row event bounded in Round 28 is not substituted for either arm. -/
theorem final_verifier_rows_terminal
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
    let G := game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let E := experiment D d G
    let input := (eval H (erase G)).2.forgery
    let rows := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
      ⟨input.statement,[]⟩)
    let after := (eval H (d input.stored (LiteralTranscript.erasePrefix rows.2)
      (LiteralTranscript.erase (input.proof 40)))).1
    let t := advance emptyTable (eval H (erase G)).1
    let cls := FinalClassifier whole (snapshot H E).output
    FinalOriginHit .verifier whole (snapshot H E) ↔
      PrefixHit AspisRows40.FinalStarts.decFinal cls t rows.1 after ∨
        hitsChain3 AspisRows40.FinalStarts.decFinal cls (advance t rows.1) after := by
  intro G E input rows after t cls
  have block : FinalOriginHit .verifier whole (snapshot H E) ↔
      hitsChain3 AspisRows40.FinalStarts.decFinal cls t
        (eval H (AspisR33.HitMass.verifier D d input)).1 :=
    final_verifier_block sample code nc pc adv D d whole H
  apply block.trans
  change hitsChain3 AspisRows40.FinalStarts.decFinal cls t
    (eval H (AspisR33.HitMass.verifier D d input)).1 ↔ _
  simp only [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  exact hits_append_exact AspisRows40.FinalStarts.decFinal cls t rows.1 after

#check @hits_append_exact
#print axioms hits_append_exact
#check @originHit_other_lift_seq
#print axioms originHit_other_lift_seq
#check @game_no_verifier_start
#print axioms game_no_verifier_start
#check @final_verifier_block
#print axioms final_verifier_block
#check @final_verifier_rows_terminal
#print axioms final_verifier_rows_terminal
end AspisRR.VisitTrace
end
