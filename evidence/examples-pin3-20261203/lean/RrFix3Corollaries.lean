import RrFix3Parse
import RrFix2AvgSat
import RrFix2FixedSat

/-! Real-parse corollaries for the concrete redirect-resistance satisfiers (`RrFix2AvgSat` and
`RrFix2FixedSat`) at the frozen `pin3` format.

Closes the gap identified on `RrFix2AvgSat.stmtOfPub` and `RrFix2FixedSat.stmtOfPublic`:
1. General theorem lifted to `AspisRREnv.realSourceParser` (`compiled_payment_realSourceParser`).
2. Concrete parse proofs for `concreteWithdrawal` and `concreteTransfer`, proving that
   `stmtOfPub` / `stmtOfPublic` equals the actual parsed statement `s` (never `defaultStmt`),
   and `s.nullifier` is the payment's public nullifier.
3. Corollaries for BOTH schedules of `avgNonReplayCampaign` (`onePay`, `twoPay`) and for the
   fixed-table example (`fixedSat`): the submitted tag-2 publication parses under `realSourceParser`,
   shares the nullifier of the FIRST OBSERVED PAYMENT's real parsed statement, and is not in the
   honest book. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

noncomputable section

namespace ManySpend.RrFix3

open PTOP.R2L PTOP.R2L.Compile PTOP.R2L.Inhab3
open ManySpend.MsFinal2 ManySpend.MfFix ManySpend.RrFinalM2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRREnv

/-- **General theorem (`realSourceParser`)**: every compiled relayer payment
(`I3.CompileReturn32 payment compiled`) parses under `AspisRREnv.realSourceParser` to a statement
`s` whose nullifier is the payment's public nullifier (word-by-word and byte-for-byte). -/
theorem compiled_payment_realSourceParser (platform : I1.PlatformWord64)
    (range : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (returned : I3.CompileReturn32 payment compiled) :
    ∃ s : AspisRREnv.RealStatementTy,
      AspisRREnv.realSourceParser.parse (Compile.sourcePublic (I3.publicOf32 payment compiled)) = some s ∧
      (∀ i : Fin 8,
        (AspisR1.RetainedExactLimbCodec.m31ResidueEquiv.symm (s.nullifier i)).val =
          ((Compile.semanticView (I3.publicOf32 payment compiled)).nullifier.val[i.val]'(by
            rw [(Compile.semanticView (I3.publicOf32 payment compiled)).nullifier.property]
            exact i.isLt)).val) ∧
      AspisR1.PublicFieldBlockCodec.encodeDigest s.nullifier =
        (Compile.encodeWords (Compile.semanticView (I3.publicOf32 payment compiled)).nullifier.val).map
          Compile.modelByte :=
  compiled_payment_parses platform range mapRow payment compiled returned

/-- `concreteWithdrawal` parses under `realSourceParser` to a real statement `s` whose nullifier is
the withdrawal's public nullifier, so `RrFix2.stmtOfPub` and `RrFix2Fixed.stmtOfPublic` equal `s`
(never `defaultStmt`). -/
theorem concreteWithdrawal_parses (std : StdRows3) (andW : I1.StdFeeAndThenWithdrawal22) :
    let c := ManySpend.RrFix2.concreteWithdrawal std andW
    let pubW := I3.publicOf32 c.payment c.compiled
    ∃ s : AspisRREnv.RealStatementTy,
      AspisRREnv.realSourceParser.parse (Compile.sourcePublic pubW) = some s ∧
      ManySpend.RrFix2.stmtOfPub pubW = s ∧
      ManySpend.RrFix2Fixed.stmtOfPublic (ManySpend.Multi.compiledRow (ManySpend.RrFix2Fixed.concreteWithdrawal std andW)).publicInput = s ∧
      (∀ i : Fin 8,
        (AspisR1.RetainedExactLimbCodec.m31ResidueEquiv.symm (s.nullifier i)).val =
          ((Compile.semanticView pubW).nullifier.val[i.val]'(by
            rw [(Compile.semanticView pubW).nullifier.property]
            exact i.isLt)).val) ∧
      AspisR1.PublicFieldBlockCodec.encodeDigest s.nullifier =
        (Compile.encodeWords (Compile.semanticView pubW).nullifier.val).map Compile.modelByte := by
  dsimp only
  obtain ⟨s, hparse, hwords, hbytes⟩ :=
    compiled_payment_realSourceParser std.platformW std.range (stdRows3_mapRow std)
      (ManySpend.RrFix2.concreteWithdrawal std andW).payment
      (ManySpend.RrFix2.concreteWithdrawal std andW).compiled
      (exhibitedWithdrawalG_returned std andW ManySpend.RrFix2.concreteBaseEffects)
  refine ⟨s, hparse, ManySpend.RrFix2.stmtOfPub_eq_of_parse _ s hparse, ?_, hwords, hbytes⟩
  exact ManySpend.RrFix2Fixed.stmtOfPublic_eq_of_parse _ s hparse

/-- `concreteTransfer` parses under `realSourceParser` to a real statement `s` whose nullifier is
the transfer's public nullifier, so `RrFix2.stmtOfPub` and `RrFix2Fixed.stmtOfPublic` equal `s`
(never `defaultStmt`). -/
theorem concreteTransfer_parses (std : StdRows3) (andT : I1.StdFeeAndThenTransfer22) :
    let c := ManySpend.RrFix2.concreteTransfer std andT
    let pubT := I3.publicOf32 c.payment c.compiled
    ∃ s : AspisRREnv.RealStatementTy,
      AspisRREnv.realSourceParser.parse (Compile.sourcePublic pubT) = some s ∧
      ManySpend.RrFix2.stmtOfPub pubT = s ∧
      ManySpend.RrFix2Fixed.stmtOfPublic (ManySpend.Multi.compiledRow (ManySpend.RrFix2Fixed.concreteTransfer std andT)).publicInput = s ∧
      (∀ i : Fin 8,
        (AspisR1.RetainedExactLimbCodec.m31ResidueEquiv.symm (s.nullifier i)).val =
          ((Compile.semanticView pubT).nullifier.val[i.val]'(by
            rw [(Compile.semanticView pubT).nullifier.property]
            exact i.isLt)).val) ∧
      AspisR1.PublicFieldBlockCodec.encodeDigest s.nullifier =
        (Compile.encodeWords (Compile.semanticView pubT).nullifier.val).map Compile.modelByte := by
  dsimp only
  obtain ⟨s, hparse, hwords, hbytes⟩ :=
    compiled_payment_realSourceParser std.platformW std.range (stdRows3_mapRow std)
      (ManySpend.RrFix2.concreteTransfer std andT).payment
      (ManySpend.RrFix2.concreteTransfer std andT).compiled
      (exhibitedTransferG_returned std andT ManySpend.RrFix2.concreteBaseEffects)
  refine ⟨s, hparse, ManySpend.RrFix2.stmtOfPub_eq_of_parse _ s hparse, ?_, hwords, hbytes⟩
  exact ManySpend.RrFix2Fixed.stmtOfPublic_eq_of_parse _ s hparse

/-- **Corollary (1-payment schedule `.onePay` of `avgNonReplayCampaign`)**:
the first observed payment (`concreteWithdrawal`) parses under `realSourceParser` to a real
statement `sW` whose nullifier is the withdrawal's public nullifier, and the submission of
`avgNonReplayCampaign` on `[pubW]` has `tag = 2`, parses under `realSourceParser` to `sSub`,
shares the nullifier of `sW`, and is not in the honest book `[sW]`. -/
theorem avgNonReplayCampaign_onePay_real_parse_corollary (std : StdRows3)
    (andW : I1.StdFeeAndThenWithdrawal22) (proofBytes : Bytes) (usedKey : State) :
    let cW := ManySpend.RrFix2.concreteWithdrawal std andW
    let pubW := I3.publicOf32 cW.payment cW.compiled
    let pub := nonReplayPub (ManySpend.RrFix2.stmtOfPub pubW) (ManySpend.RrFix2.stmtOfPub pubW) proofBytes usedKey
    ∃ sW sSub : AspisRREnv.RealStatementTy,
      AspisRREnv.realSourceParser.parse (Compile.sourcePublic pubW) = some sW ∧
      AspisR1.PublicFieldBlockCodec.encodeDigest sW.nullifier =
        (Compile.encodeWords (Compile.semanticView pubW).nullifier.val).map Compile.modelByte ∧
      pub.statement.tag = 2 ∧
      AspisRREnv.realSourceParser.parse pub.statement = some sSub ∧
      AspisRR.RealStatement.shares AspisRREnv.realSourceParser sSub sW ∧
      sSub ∉ ([sW] : List AspisRREnv.RealStatementTy) := by
  dsimp only
  obtain ⟨sW, hparseW, hstmtW, _, _, hbytesW⟩ := concreteWithdrawal_parses std andW
  have hform := ManySpend.RrFix2.avgNonReplayCampaign_redirect_form_false std andW proofBytes usedKey
  dsimp only at hform
  rw [hstmtW] at hform
  refine ⟨sW, AspisR1.SemanticPublicWire.toPublic (redirectWire sW sW),
    hparseW, hbytesW, ?_, ?_, hform.2.2.1, ?_⟩
  · simpa only [hstmtW] using hform.1
  · simpa only [hstmtW] using hform.2.1
  · simp [hform.2.2.2]

/-- **Corollary (2-payment schedule `.twoPay` of `avgNonReplayCampaign`)**:
both observed payments (`concreteWithdrawal`, `concreteTransfer`) parse under `realSourceParser`
to real statements `sW`, `sT` carrying their public nullifiers, and the submission of
`avgNonReplayCampaign` on `[pubW, pubT]` has `tag = 2`, parses under `realSourceParser` to `sSub`,
shares the nullifier of the FIRST observed payment's real parsed statement `sW`, and is not in
the honest book `[sW, sT]`. -/
theorem avgNonReplayCampaign_twoPay_real_parse_corollary (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (proofBytes : Bytes) (usedKey : State) :
    let cW := ManySpend.RrFix2.concreteWithdrawal std andW
    let cT := ManySpend.RrFix2.concreteTransfer std andT
    let pubW := I3.publicOf32 cW.payment cW.compiled
    let pubT := I3.publicOf32 cT.payment cT.compiled
    let pub := nonReplayPub (ManySpend.RrFix2.stmtOfPub pubW) (ManySpend.RrFix2.stmtOfPub pubT) proofBytes usedKey
    ∃ sW sT sSub : AspisRREnv.RealStatementTy,
      AspisRREnv.realSourceParser.parse (Compile.sourcePublic pubW) = some sW ∧
      AspisRREnv.realSourceParser.parse (Compile.sourcePublic pubT) = some sT ∧
      AspisR1.PublicFieldBlockCodec.encodeDigest sW.nullifier =
        (Compile.encodeWords (Compile.semanticView pubW).nullifier.val).map Compile.modelByte ∧
      AspisR1.PublicFieldBlockCodec.encodeDigest sT.nullifier =
        (Compile.encodeWords (Compile.semanticView pubT).nullifier.val).map Compile.modelByte ∧
      pub.statement.tag = 2 ∧
      AspisRREnv.realSourceParser.parse pub.statement = some sSub ∧
      AspisRR.RealStatement.shares AspisRREnv.realSourceParser sSub sW ∧
      sSub ∉ ([sW, sT] : List AspisRREnv.RealStatementTy) := by
  dsimp only
  obtain ⟨sW, hparseW, hstmtW, _, _, hbytesW⟩ := concreteWithdrawal_parses std andW
  obtain ⟨sT, hparseT, hstmtT, _, _, hbytesT⟩ := concreteTransfer_parses std andT
  have hform := ManySpend.RrFix2.avgNonReplayCampaign_redirect_form_true std andT andW proofBytes usedKey
  dsimp only at hform
  rw [hstmtW, hstmtT] at hform
  refine ⟨sW, sT, AspisR1.SemanticPublicWire.toPublic (redirectWire sW sT),
    hparseW, hparseT, hbytesW, hbytesT, ?_, ?_, hform.2.2.1, ?_⟩
  · simpa only [hstmtW, hstmtT] using hform.1
  · simpa only [hstmtW, hstmtT] using hform.2.1
  · simp [hform.2.2.2.1, hform.2.2.2.2]

/-- **Corollary (fixed-table example `RrFix2Fixed`)**:
both observed payments (`concreteWithdrawal`, `concreteTransfer`) parse under `realSourceParser`
to real statements `sW`, `sT` carrying their public nullifiers, and the submission of the
fixed-table campaign has `tag = 2`, parses under `realSourceParser` to `sSub`, shares the
nullifier of the FIRST observed payment's real parsed statement `sW`, and is not in the honest
book `[sW, sT]`. -/
theorem fixedSat_real_parse_corollary (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (proofBytes : Bytes) (usedKey : State) :
    let p₀ := ManySpend.RrFix2Fixed.concreteWithdrawal std andW
    let p₁ := ManySpend.RrFix2Fixed.concreteTransfer std andT
    let pub := nonReplayPub
      (ManySpend.RrFix2Fixed.stmtOfPublic (ManySpend.Multi.compiledRow p₀).publicInput)
      (ManySpend.RrFix2Fixed.stmtOfPublic (ManySpend.Multi.compiledRow p₁).publicInput)
      proofBytes usedKey
    ∃ sW sT sSub : AspisRREnv.RealStatementTy,
      AspisRREnv.realSourceParser.parse (ManySpend.Multi.compiledRow p₀).publicInput = some sW ∧
      AspisRREnv.realSourceParser.parse (ManySpend.Multi.compiledRow p₁).publicInput = some sT ∧
      AspisR1.PublicFieldBlockCodec.encodeDigest sW.nullifier =
        (Compile.encodeWords (Compile.semanticView (I3.publicOf32 p₀.payment p₀.compiled)).nullifier.val).map Compile.modelByte ∧
      AspisR1.PublicFieldBlockCodec.encodeDigest sT.nullifier =
        (Compile.encodeWords (Compile.semanticView (I3.publicOf32 p₁.payment p₁.compiled)).nullifier.val).map Compile.modelByte ∧
      pub.statement.tag = 2 ∧
      AspisRREnv.realSourceParser.parse pub.statement = some sSub ∧
      AspisRR.RealStatement.shares AspisRREnv.realSourceParser sSub sW ∧
      sSub ∉ ([sW, sT] : List AspisRREnv.RealStatementTy) := by
  dsimp only
  obtain ⟨sW, hparseW, _, hstmtW, _, hbytesW⟩ := concreteWithdrawal_parses std andW
  obtain ⟨sT, hparseT, _, hstmtT, _, hbytesT⟩ := concreteTransfer_parses std andT
  have hform := ManySpend.RrFix2Fixed.fixedSat_redirect_form std andT andW proofBytes usedKey
  dsimp only at hform
  rw [hstmtW, hstmtT] at hform
  refine ⟨sW, sT, AspisR1.SemanticPublicWire.toPublic (redirectWire sW sT),
    hparseW, hparseT, hbytesW, hbytesT, ?_, ?_, hform.2.2.1, ?_⟩
  · simpa only [hstmtW, hstmtT] using hform.1
  · simpa only [hstmtW, hstmtT] using hform.2.1
  · simp [hform.2.2.2.1, hform.2.2.2.2]

end ManySpend.RrFix3
end

#print axioms ManySpend.RrFix3.compiled_payment_realSourceParser
#print axioms ManySpend.RrFix3.concreteWithdrawal_parses
#print axioms ManySpend.RrFix3.concreteTransfer_parses
#print axioms ManySpend.RrFix3.avgNonReplayCampaign_onePay_real_parse_corollary
#print axioms ManySpend.RrFix3.avgNonReplayCampaign_twoPay_real_parse_corollary
#print axioms ManySpend.RrFix3.fixedSat_real_parse_corollary
