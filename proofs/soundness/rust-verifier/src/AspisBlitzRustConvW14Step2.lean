import AspisBlitzRustConvW14Step1
import AspisSemanticEquationReader
import AspisSemanticTerminalReader
import AspisSemanticBeginValues
import AspisDigOpeningViewValues
import AspisDigPackedValues
import AspisSemanticSumcheckInitial
import AspisSemanticFinishMasked
import AspisRelationEquality

/-! STEP 2 (W14): Arithmetic join — derive `R0.bnd`..`R9.bnd` and `harith`
(`running = masked`) from `EquationEndpoint`, `semantic_rounds_reader_equations`,
and `masked_terminal_reader`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW14
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisRefine AspisRefine.Join AspisRefine.Relation AspisRefine.Semantic
open AspisRefine.SemanticTranscript AspisRefine.Messages
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisBlitzRustConvW5 AspisBlitzRustConvW12 AspisBlitzRustConvW13
attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0P.Mask.terminalZ R0P.Mask.maskClaimsR0
  R0P.SemSource.terminalValue R0P.Mask.maskValue semanticPublic absQM31

private theorem maskEmbed_injective : Function.Injective Semantic.maskEmbed :=
  RingHom.injective (algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact)

private theorem maskEmbed_eval_poly
    (p : Polynomial AspisV8R15.ExactTowerBase.QM31Exact)
    (x : AspisV8R15.ExactTowerBase.QM31Exact) :
    Semantic.maskEmbed (p.eval x) =
      (Polynomial.map Semantic.maskEmbed p).eval (Semantic.maskEmbed x) := by
  rw [Polynomial.eval_map]
  change Semantic.maskEmbed (Polynomial.eval₂ (RingHom.id _) x p) =
    Polynomial.eval₂ (Semantic.maskEmbed.comp (RingHom.id _)) (Semantic.maskEmbed x) p
  exact Polynomial.hom_eval₂ p (RingHom.id _) Semantic.maskEmbed x

private theorem recbytes_of_abstract
    (proof : Slice U8) (parsed : Parsed) (source : verifier.View × r1_wire.Prefix)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (row : U8) (hr : row.val < 27) :
    codecModelBytes (SemanticTranscript.recordAt source.2 row) = rowBytes parsed row.val := by
  rw [← ha]
  simp only [SemanticTranscript.recordAt_bytes, Parser.abstractPackedParsed, rowBytes, ite_eq_left hr]
  rfl

private theorem round_poly_map_eq
    (p : r1_wire.Prefix) (n : Nat) (hr15 : 15 ≤ n) (hr25 : n < 25)
    (vr : r1_wire.ValidatedRecord) (hvr : r1_wire.Prefix.validated_record p (byteRow n) = .ok (.Ok vr))
    (a : Array aspis_core.field.QM31 28#usize)
    (ha : r1_wire.ValidatedRecord.decode_k 28#usize vr 0#usize = .ok (.Ok a))
    (xs : SemanticCoefficientCodec.Coefficients)
    (hd : SemanticRecordCodec.decode ⟨n, hr25⟩ (codecModelBytes (recordAt p (byteRow n))) =
      some ⟨.polynomial xs, by simp only [SemanticRecordCodec.validRow]; omega⟩) :
    Polynomial.map Semantic.maskEmbed (semanticPolynomial a) =
      SemanticCoefficientCodec.polynomial xs := by
  have hrec := validated_record_success p (byteRow n) vr hvr
  have hfr : vr.framed = recordAt p (byteRow n) := congrArg r1_wire.ValidatedRecord.framed hrec
  obtain ⟨hlen, hlow⟩ := semantic_polynomial_low_sequence ⟨n, hr25⟩ hr15 (recordAt p (byteRow n)) xs hd
  rw [← hfr] at hlen hlow
  have va := decode_k_low28 vr 28 (by omega) hlen xs hlow 0#usize (by scalar_tac) a ha
  exact semanticPolynomial_map a xs (fun j => by
    have d := (va j).2
    have ei : (⟨(0#usize).val + j.val, by have := j.isLt; scalar_tac⟩ : Fin 28) = j :=
      Fin.ext (Nat.zero_add _)
    rw [ei] at d
    simpa only [Relation.arrayAt, Semantic.arrayAt] using d)

private theorem view_semantic_alpha_eq
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (mpub : Semantic.ModelPublic) (proof : Slice U8) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q) = some view)
    (j : Fin 10) :
    (view.semantic.map Prod.snd).getD (15 + j.val) 0 =
      R0P.SemSource.semChal (causalBlock H mpub (codecModelBytes proof) parsed (15 + j.val)) := by
  have sv := (opening_view_values _ view hview).1
  have hb := parsed_row_bounds _ _ hp
  have challenge := readRows_challenge D X mpub (codecModelBytes proof) parsed H q hb
  have hj : j.val < 10 := j.isLt
  have hc := challenge (15 + j.val) (by omega) (by omega)
  rw [SelectedChallengeMap.semantic_row _ (by omega)] at hc
  have hc' : LiteralChallengeRead.ordinaryAt
      ((readRows D X mpub (codecModelBytes proof) parsed H q).take 25) (15 + j.val) =
      some (R0P.SemSource.semChal (causalBlock H mpub (codecModelBytes proof) parsed (15 + j.val))) := by
    simpa only [LiteralChallengeRead.ordinaryAt, List.getElem?_take,
      ite_eq_left (by omega : 15 + j.val < 25)] using hc
  exact semantic_read_challenge 0 _ _ sv (15 + j.val) _ hc'

private theorem round_state_step
    (H : Oracle) (p : r1_wire.Prefix) (initState : State)
    (t : T) (n : Nat) (hn : n < 27)
    (R : RoundIn p (byteRow n))
    (ht : FinalRows.stateOfBytes t.state = recordState H p n initState) :
    FinalRows.stateOfBytes (R.nxt H t).state = recordState H p (n + 1) initState := by
  have hrec := validated_record_success p (byteRow n) R.vr R.hvr
  have hrow : R.vr.row = byteRow n := congrArg r1_wire.ValidatedRecord.row hrec
  have hfr : R.vr.framed = recordAt p (byteRow n) := congrArg r1_wire.ValidatedRecord.framed hrec
  unfold RoundIn.nxt
  rw [hrow, hfr]
  change FinalRows.stateOfBytes (prefixStep H p t (byteRow n)).state = recordState H p (n + 1) initState
  rw [prefixStep_state, byteRow_val n (by omega), ht]
  rfl

private theorem rounds_val_eq_causal
    (H : Oracle) (mpub : Semantic.ModelPublic) (proof : Slice U8) (parsed : Parsed)
    (source : verifier.View × r1_wire.Prefix)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (j : Fin 10) (R : RoundIn source.2 (byteRow (15 + j.val)))
    (t : T)
    (ht : FinalRows.stateOfBytes t.state =
      recordState H source.2 (15 + j.val)
        (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof)))))
    (xs : SemanticCoefficientCodec.Coefficients)
    (hd : SemanticRecordCodec.decode ⟨15 + j.val, by omega⟩
      (codecModelBytes (recordAt source.2 (byteRow (15 + j.val)))) =
      some ⟨.polynomial xs, by simp only [SemanticRecordCodec.validRow]; omega⟩) :
    Semantic.maskEmbed (R.val H t) =
      (SemanticCoefficientCodec.polynomial xs).eval
        (R0P.SemSource.semChal (causalBlock H mpub (codecModelBytes proof) parsed (15 + j.val))) := by
  have hrec := validated_record_success source.2 (byteRow (15 + j.val)) R.vr R.hvr
  have hrow : R.vr.row = byteRow (15 + j.val) := congrArg r1_wire.ValidatedRecord.row hrec
  have hfr : R.vr.framed = recordAt source.2 (byteRow (15 + j.val)) := congrArg r1_wire.ValidatedRecord.framed hrec
  have hpm := round_poly_map_eq source.2 (15 + j.val) (by omega) (by omega)
    R.vr R.hvr R.a R.ha xs hd
  have hp' : AspisOneTx.parseSummed (codecModelBytes proof) =
      some (prefixParsed (codecModelBytes proof) source.2) := by
    change AspisOneTx.parseSummed (codecModelBytes proof) = some (Parser.abstractPackedParsed proof source)
    rw [ha]; exact hp
  unfold RoundIn.val
  rw [maskEmbed_eval_poly, hpm]
  have hrow_val : R.vr.row.val = 15 + j.val := by rw [hrow, byteRow_val _ (by omega)]
  have h1 : (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes t.state) R.vr.row.val
      (codecModelBytes R.vr.framed)))).1 =
      recordChallenge H source.2 (15 + j.val)
        (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof)))) := by
    unfold recordChallenge
    rw [ht, hrow_val, hfr, recordAt_bytes, byteRow_val _ (by omega)]
  have hrc := recordChallenge_causal H mpub (codecModelBytes proof) source.2 hp' (15 + j.val) (by omega) (by omega)
  have h_arg : Semantic.maskEmbed (R0P.SemSource.qm31Sample
      (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes t.state) R.vr.row.val
        (codecModelBytes R.vr.framed)))).1) =
      R0P.SemSource.semChal (causalBlock H mpub (codecModelBytes proof) parsed (15 + j.val)) := by
    rw [← ha]
    change Semantic.maskEmbed (R0P.SemSource.qm31Sample (step H _).1) =
      R0P.SemSource.semChal (causalBlock H mpub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) (15 + j.val))
    rw [h1, hrc]
    rfl
  exact congrArg (fun x => (SemanticCoefficientCodec.polynomial xs).eval x) h_arg

theorem rounds_bnd_of_endpoint
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (mpub : Semantic.ModelPublic) (proof : Slice U8) (parsed : Parsed) (H : Oracle)
    (source : verifier.View × r1_wire.Prefix) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (hend : R3SemanticRemainingJoins.EquationEndpoint i.decoded
      ((typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)).take 33) i.data)
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q) = some view)
    (t0 : T)
    (ht0 : FinalRows.stateOfBytes t0.state =
      H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof))))
    (vr14 : r1_wire.ValidatedRecord)
    (hvr14 : r1_wire.Prefix.validated_record source.2 14#u8 = .ok (.Ok vr14))
    (r0 : Array aspis_core.field.QM31 1#usize)
    (hr0 : r1_wire.ValidatedRecord.decode_k 1#usize vr14 0#usize = .ok (.Ok r0))
    (running0 : aspis_core.field.QM31)
    (hrun0 : Array.index_usize r0 0#usize = .ok running0)
    (R0 : RoundIn source.2 15#u8) (R1 : RoundIn source.2 16#u8)
    (R2 : RoundIn source.2 17#u8) (R3 : RoundIn source.2 18#u8)
    (R4 : RoundIn source.2 19#u8) (R5 : RoundIn source.2 20#u8)
    (R6 : RoundIn source.2 21#u8) (R7 : RoundIn source.2 22#u8)
    (R8 : RoundIn source.2 23#u8) (R9 : RoundIn source.2 24#u8)
    (t15 : T) (ht15 : t15 = beginRows.foldl (prefixStep H source.2) t0)
    (t16 : T) (ht16 : t16 = R0.nxt H t15)
    (t17 : T) (ht17 : t17 = R1.nxt H t16)
    (t18 : T) (ht18 : t18 = R2.nxt H t17)
    (t19 : T) (ht19 : t19 = R3.nxt H t18)
    (t20 : T) (ht20 : t20 = R4.nxt H t19)
    (t21 : T) (ht21 : t21 = R5.nxt H t20)
    (t22 : T) (ht22 : t22 = R6.nxt H t21)
    (t23 : T) (ht23 : t23 = R7.nxt H t22) :
    R0.bnd = absQM31 running0 ∧ R1.bnd = R0.val H t15 ∧ R2.bnd = R1.val H t16 ∧
    R3.bnd = R2.val H t17 ∧ R4.bnd = R3.val H t18 ∧ R5.bnd = R4.val H t19 ∧
    R6.bnd = R5.val H t20 ∧ R7.bnd = R6.val H t21 ∧ R8.bnd = R7.val H t22 ∧
    R9.bnd = R8.val H t23 := by
  obtain ⟨ps, cs, he, hd⟩ := semantic_reader_payloads D X mpub proof parsed H q hp view hview
  have liftEq : SelectedSemanticPrefixFacts.lift view.semantic = SemanticPayloadView.rounds
      (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK view.c2) ps cs := by
    rw [he]; rfl
  let claim := SemanticPayloadView.claimAt14 ps
  let polys := fun j : Fin 10 => SemanticCoefficientCodec.polynomial (SemanticPayloadView.coeffAt ps j)
  have hclaim : R0P.Mask.claimOf (SelectedSemanticPrefixFacts.lift view.semantic) = some claim := by
    rw [liftEq, SemanticPayloadView.claimOf_rounds]
  have hpolys : R0P.Mask.semPolysZ (SelectedSemanticPrefixFacts.lift view.semantic) = some polys := by
    rw [liftEq, SemanticPayloadView.semPolysZ_rounds]
  have eqs := hend view claim polys hview hclaim hpolys
  have h14 : SemanticRecordCodec.decode 14 (codecModelBytes (recordAt source.2 14#u8)) =
      some ⟨.maskSum (SemanticPayloadView.claimPayloadAt14 ps), by simp [SemanticRecordCodec.validRow]⟩ := by
    rw [recbytes_of_abstract proof parsed source ha 14#u8 (by decide)]
    have hp14 : ps 14 = ⟨.maskSum (SemanticPayloadView.claimPayloadAt14 ps), by simp [SemanticRecordCodec.validRow]⟩ :=
      Subtype.ext (SemanticPayloadView.claimAt14_payload ps)
    exact (hd 14 (by decide)).trans (congrArg some hp14)
  have hxs (j : Fin 10) : SemanticRecordCodec.decode ⟨15 + j.val, by omega⟩
      (codecModelBytes (recordAt source.2 (byteRow (15 + j.val)))) =
      some ⟨.polynomial (SemanticPayloadView.coeffAt ps j), by simp only [SemanticRecordCodec.validRow]; omega⟩ := by
    rw [recbytes_of_abstract proof parsed source ha _ (by rw [byteRow_val _ (by omega)]; omega)]
    rw [byteRow_val _ (by omega)]
    have hpj : ps ⟨15 + j.val, by omega⟩ =
        ⟨.polynomial (SemanticPayloadView.coeffAt ps j), by simp only [SemanticRecordCodec.validRow]; omega⟩ :=
      Subtype.ext (SemanticPayloadView.coeffAt_payload ps j)
    exact (hd ⟨15 + j.val, by omega⟩ (by dsimp; omega)).trans (congrArg some hpj)
  have hclaim_eq : claim = Semantic.maskEmbed (absQM31 running0) := by
    have hinit := (semantic_initial_claim_values source.2 vr14 r0 running0
      (SemanticPayloadView.claimPayloadAt14 ps) hvr14 hr0 hrun0 h14).2
    rw [hinit]
    rfl
  have hbnd_eq (j : Fin 10) (R : RoundIn source.2 (byteRow (15 + j.val))) :
      Semantic.maskEmbed R.bnd = (polys j).eval 0 + (polys j).eval 1 := by
    have hpm := round_poly_map_eq source.2 (15 + j.val) (by omega) (by omega)
      R.vr R.hvr R.a R.ha (SemanticPayloadView.coeffAt ps j) (hxs j)
    unfold RoundIn.bnd
    rw [map_add, maskEmbed_eval_poly, maskEmbed_eval_poly, hpm, map_zero, map_one]
  let initS := H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof)))
  have s15 : FinalRows.stateOfBytes t15.state = recordState H source.2 15 initS := by
    rw [ht15]
    change FinalRows.stateOfBytes ((rowList 15).foldl (prefixStep H source.2) t0).state = _
    rw [fold_record_state H source.2 t0 15 (by omega), ht0]
  have s16' : FinalRows.stateOfBytes t16.state = recordState H source.2 16 initS := by
    rw [ht16]; exact round_state_step H source.2 initS t15 15 (by omega) R0 s15
  have s17' : FinalRows.stateOfBytes t17.state = recordState H source.2 17 initS := by
    rw [ht17]; exact round_state_step H source.2 initS t16 16 (by omega) R1 s16'
  have s18' : FinalRows.stateOfBytes t18.state = recordState H source.2 18 initS := by
    rw [ht18]; exact round_state_step H source.2 initS t17 17 (by omega) R2 s17'
  have s19' : FinalRows.stateOfBytes t19.state = recordState H source.2 19 initS := by
    rw [ht19]; exact round_state_step H source.2 initS t18 18 (by omega) R3 s18'
  have s20' : FinalRows.stateOfBytes t20.state = recordState H source.2 20 initS := by
    rw [ht20]; exact round_state_step H source.2 initS t19 19 (by omega) R4 s19'
  have s21' : FinalRows.stateOfBytes t21.state = recordState H source.2 21 initS := by
    rw [ht21]; exact round_state_step H source.2 initS t20 20 (by omega) R5 s20'
  have s22' : FinalRows.stateOfBytes t22.state = recordState H source.2 22 initS := by
    rw [ht22]; exact round_state_step H source.2 initS t21 21 (by omega) R6 s21'
  have s23' : FinalRows.stateOfBytes t23.state = recordState H source.2 23 initS := by
    rw [ht23]; exact round_state_step H source.2 initS t22 22 (by omega) R7 s22'
  have step_bnd (j : Fin 9) (Rj : RoundIn source.2 (byteRow (15 + j.val)))
      (Rj1 : RoundIn source.2 (byteRow (15 + (j.val + 1)))) (tj : T)
      (htj : FinalRows.stateOfBytes tj.state = recordState H source.2 (15 + j.val)
        (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof))))) :
      Rj1.bnd = Rj.val H tj := by
    apply maskEmbed_injective
    rw [hbnd_eq j.succ Rj1, rounds_val_eq_causal H mpub proof parsed source hp ha j.castSucc Rj tj htj _ (hxs j.castSucc)]
    rw [← view_semantic_alpha_eq D X mpub proof parsed H q hp view hview j.castSucc]
    exact eqs.2.1 j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply maskEmbed_injective
    rw [hbnd_eq 0 R0, eqs.1, hclaim_eq]
  · exact step_bnd 0 R0 R1 t15 s15
  · exact step_bnd 1 R1 R2 t16 s16'
  · exact step_bnd 2 R2 R3 t17 s17'
  · exact step_bnd 3 R3 R4 t18 s18'
  · exact step_bnd 4 R4 R5 t19 s19'
  · exact step_bnd 5 R5 R6 t20 s20'
  · exact step_bnd 6 R6 R7 t21 s21'
  · exact step_bnd 7 R7 R8 t22 s22'
  · exact step_bnd 8 R8 R9 t23 s23'

theorem harith_of_endpoint
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (mpub : Semantic.ModelPublic) (sp : SemanticPublic)
    (hpre : PublicPre pub)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsp : r0.Public.semantic pub = .ok sp)
    (ca : CanonM31 sp.asset_id)
    (proof : Slice U8) (parsed : Parsed) (H : Oracle)
    (source : verifier.View × r1_wire.Prefix) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (hend : R3SemanticRemainingJoins.EquationEndpoint i.decoded
      ((typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)).take 33) i.data)
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q) = some view)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (cv : ∀ j : Fin 15, Semantic.maskEmbed (absQM31 (beginChallengeAt challenges j)) =
      (view.semantic.map Prod.snd).getD j.val 0)
    (t15 t25 : T) (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (hsr : r1_semantic.semantic_rounds (dig H) source.2 t15 = .ok (.Ok (running, alpha, t25)))
    (ea : ∀ j : Fin 10, Semantic.maskEmbed (absQM31 (Semantic.arrayAt alpha j)) =
      (view.semantic.map Prod.snd).getD (15 + j.val) 0)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (cclaims : ∀ r j, CanonQM31 (Relation.arrayAt (Relation.arrayAt claims r) j))
    (claims_eq : ∀ (r : Fin 3) (l : Fin 29),
      Semantic.maskEmbed (absQM31 (Semantic.arrayAt (Semantic.arrayAt claims r) l)) =
        i.data.Y ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩ l)
    (terminal : aspis_core.field.QM31)
    (hterm : r0.Public.terminal_qm31 pub claims alpha challenges = .ok (.Ok terminal))
    (clambda : CanonQM31 challenges.lambda) (cchi : CanonQM31 challenges.chi)
    (ct : CanonQM31 challenges.theta) (czc : ∀ j, CanonQM31 (Semantic.arrayAt challenges.zc j))
    (cmu : CanonQM31 challenges.mu) (ceta : CanonQM31 challenges.eta)
    (extra : Array aspis_core.field.QM31 29#usize)
    (cextra : ∀ j, CanonQM31 (Relation.arrayAt extra j))
    (extra_eq : ∀ l : Fin 29, Semantic.maskEmbed (absQM31 (Semantic.arrayAt extra l)) = i.data.Y 3 l)
    (epub : SpendDataMap.mapPublic Semantic.maskEmbed (semanticPublic sp) =
      SpendDataMap.mapPublic ExactBaseProjection.embed i.decoded) :
    ∀ (mask etaT sum eg masked : aspis_core.field.QM31),
      aspis_core.state_only_hiding.state_only_selected_mask_value
        (finish_openings_read H claims).choose (finish_mask_read H claims).choose
        (Relation.arrayAt (Relation.arrayAt claims ⟨0, by scalar_tac⟩) ⟨27, by scalar_tac⟩)
        alpha = .ok mask →
      aspis_core.field.QM31.mul challenges.eta terminal = .ok etaT →
      aspis_core.field.QM31.add mask etaT = .ok sum →
      eg = Relation.arrayAt extra ⟨28, by scalar_tac⟩ →
      aspis_core.field.QM31.add sum eg = .ok masked →
      running = masked := by
  intro mask etaT sum eg masked hmask hetaT hsum heg hmasked
  obtain ⟨ps, cs, he, _⟩ := semantic_reader_payloads D X mpub proof parsed H q hp view hview
  have liftEq : SelectedSemanticPrefixFacts.lift view.semantic = SemanticPayloadView.rounds
      (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK view.c2) ps cs := by
    rw [he]; rfl
  let claim := SemanticPayloadView.claimAt14 ps
  let polys := fun j : Fin 10 => SemanticCoefficientCodec.polynomial (SemanticPayloadView.coeffAt ps j)
  have hclaim : R0P.Mask.claimOf (SelectedSemanticPrefixFacts.lift view.semantic) = some claim := by
    rw [liftEq, SemanticPayloadView.claimOf_rounds]
  have hpolys : R0P.Mask.semPolysZ (SelectedSemanticPrefixFacts.lift view.semantic) = some polys := by
    rw [liftEq, SemanticPayloadView.semPolysZ_rounds]
  obtain ⟨crun, calpha, eqs_sr⟩ := semantic_rounds_reader_equations D X mpub proof parsed H source q
    hp ha t15 t25 running alpha hsr view claim polys hview hclaim hpolys
  have eqs_ep := hend view claim polys hview hclaim hpolys
  have hrun_eq_term : Semantic.maskEmbed (absQM31 running) = R3SemanticRemainingJoins.terminal i.decoded view i.data := by
    have heq1 := eqs_sr.2.2
    dsimp only at heq1
    rw [ea 9] at heq1
    exact heq1.symm.trans eqs_ep.2.2
  have hmtr : R0P.Mask.terminalZ (R0P.Mask.maskClaimsR0 AspisR1.ConcretePackBasis.basis)
        (AspisR1.SpendDataMap.mapPublic Semantic.maskEmbed (semanticPublic sp))
        (Semantic.maskEmbed (absQM31 challenges.lambda)) (Semantic.maskEmbed (absQM31 challenges.chi))
        (Semantic.maskEmbed (absQM31 challenges.theta)) (Semantic.maskEmbed (absQM31 challenges.mu))
        (Semantic.maskEmbed (absQM31 challenges.eta))
        (fun j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt challenges.zc j)))
        AspisR1.ConcretePackBasis.basis
        (fun r j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt (Semantic.arrayAt claims r) j)))
        (fun j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt extra j)))
        (fun j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt alpha j))) =
      R3SemanticRemainingJoins.terminal i.decoded view i.data := by
    have el : Semantic.maskEmbed (absQM31 challenges.lambda) = (view.semantic.map Prod.snd).getD 0 0 := by
      simpa only [beginChallengeAt, ite_true] using (cv ⟨0, by decide⟩)
    have ech : Semantic.maskEmbed (absQM31 challenges.chi) = (view.semantic.map Prod.snd).getD 1 0 := by
      simpa [beginChallengeAt] using (cv ⟨1, by decide⟩)
    have eth : Semantic.maskEmbed (absQM31 challenges.theta) = (view.semantic.map Prod.snd).getD 2 0 := by
      simpa [beginChallengeAt] using (cv ⟨2, by decide⟩)
    have emu : Semantic.maskEmbed (absQM31 challenges.mu) = (view.semantic.map Prod.snd).getD 13 0 := by
      simpa [beginChallengeAt] using (cv ⟨13, by decide⟩)
    have eeta : Semantic.maskEmbed (absQM31 challenges.eta) = (view.semantic.map Prod.snd).getD 14 0 := by
      simpa [beginChallengeAt] using (cv ⟨14, by decide⟩)
    have ezc (j : Fin 10) : Semantic.maskEmbed (absQM31 (Semantic.arrayAt challenges.zc j)) =
        (view.semantic.map Prod.snd).getD (3 + j.val) 0 := by
      have hj := j.isLt
      simpa [beginChallengeAt, show 3 + j.val ≠ 0 by omega, show 3 + j.val ≠ 1 by omega,
        show 3 + j.val ≠ 2 by omega, show 3 + j.val < 13 by omega] using (cv ⟨3 + j.val, by omega⟩)
    rw [epub, el, ech, eth, emu, eeta]
    unfold R3SemanticRemainingJoins.terminal
    simp_rw [ezc, claims_eq, extra_eq, ea]
    rfl
  obtain ⟨_, _, hwd_lt, _⟩ := publicPre_fee_and_withdrawal pub sp hpre hsp
  obtain ⟨can, cn, crecip, cchange, cf, croot, cf2⟩ :=
    public_semantic_input_canonical pub mpub sp hpub hsp
  have hdig := semantic_digest_fact ContractMap pub sp hsp can cn crecip cchange cf croot cf2
  have heval := Semantic.SemBFact_evaluate_with_selectors ContractMap sp challenges.lambda challenges.chi clambda cchi
  have cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) := by
    cases hwd : sp.withdrawal_amount with
    | none => simp [core.option.Option.unwrap_or, CanonM31]
    | some w =>
      have hlt := hwd_lt w hwd
      change CanonM31 w
      unfold CanonM31
      exact Nat.lt_trans hlt (by decide)
  obtain ⟨cterm, eterm⟩ := terminal_qm31_wide_refines ContractMap ContractClone sp claims alpha challenges
    (fun r j => by simpa only [Relation.arrayAt, Semantic.arrayAt] using cclaims ⟨r.val, by omega⟩ ⟨j.val, by omega⟩)
    (fun j => by simpa only [Relation.arrayAt, Semantic.arrayAt] using calpha ⟨j.val, by omega⟩)
    ct ca cw hdig heval pub hsp czc cmu terminal hterm
  obtain ⟨a, ha_rd, ea_rd⟩ := finish_openings_read H claims
  obtain ⟨m, hm_rd, em_rd⟩ := finish_mask_read H claims
  have ha_eq : (finish_openings_read H claims).choose = a :=
    Result.ok_injective ((finish_openings_read H claims).choose_spec.1.symm.trans ha_rd)
  have hm_eq : (finish_mask_read H claims).choose = m :=
    Result.ok_injective ((finish_mask_read H claims).choose_spec.1.symm.trans hm_rd)
  rw [ha_eq, hm_eq] at hmask
  obtain ⟨mask', hmask', cmask, emask⟩ := state_only_selected_mask_value_refines a m
    (Relation.arrayAt (Relation.arrayAt claims ⟨0, by scalar_tac⟩) ⟨27, by scalar_tac⟩) alpha
    (by intro j; rw [ea_rd]; simpa only [Relation.arrayAt, Semantic.arrayAt] using
      cclaims ⟨0, by scalar_tac⟩ ⟨0 + j.val, by have := j.isLt; scalar_tac⟩)
    (by intro j; rw [em_rd]; simpa only [Relation.arrayAt, Semantic.arrayAt] using
      cclaims ⟨0, by scalar_tac⟩ ⟨16 + j.val, by have := j.isLt; scalar_tac⟩)
    (cclaims _ _) (by intro j; simpa only [Relation.arrayAt, Semantic.arrayAt] using calpha j)
  have emaskv : mask' = mask := Result.ok_injective (hmask'.symm.trans hmask)
  subst mask'
  obtain ⟨etaT', het, cet, eet⟩ := qm31_mul_refines challenges.eta terminal ceta cterm
  have eeta : etaT' = etaT := Result.ok_injective (het.symm.trans hetaT)
  subst etaT'
  obtain ⟨sum', hsum', csum, esum⟩ := qm31_add_refines mask etaT cmask cet
  have esumv : sum' = sum := Result.ok_injective (hsum'.symm.trans hsum)
  subst sum'
  have ceg : CanonQM31 eg := by rw [heg]; exact cextra _
  obtain ⟨masked', hmasked', cmasked, emasked⟩ := qm31_add_refines sum eg csum ceg
  have emaskedv : masked' = masked := Result.ok_injective (hmasked'.symm.trans hmasked)
  subst masked'
  have hmasked_eq_termZ : Semantic.maskEmbed (absQM31 masked) =
      R0P.Mask.terminalZ (R0P.Mask.maskClaimsR0 AspisR1.ConcretePackBasis.basis)
        (AspisR1.SpendDataMap.mapPublic Semantic.maskEmbed (semanticPublic sp))
        (Semantic.maskEmbed (absQM31 challenges.lambda)) (Semantic.maskEmbed (absQM31 challenges.chi))
        (Semantic.maskEmbed (absQM31 challenges.theta)) (Semantic.maskEmbed (absQM31 challenges.mu))
        (Semantic.maskEmbed (absQM31 challenges.eta))
        (fun j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt challenges.zc j)))
        AspisR1.ConcretePackBasis.basis
        (fun r j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt (Semantic.arrayAt claims r) j)))
        (fun j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt extra j)))
        (fun j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt alpha j))) := by
    rw [emasked, esum, eet, map_add, map_add, map_mul, eterm, heg, emask]
    simp_rw [ea_rd, em_rd]
    unfold R0P.Mask.terminalZ R0P.Mask.maskClaimsR0
    simp only [show (0 : Fin 3) = ⟨0, by omega⟩ from rfl,
      show (27 : Fin 29) = ⟨27, by omega⟩ from rfl,
      show (28 : Fin 29) = ⟨28, by omega⟩ from rfl,
      Fin.castLE]
    dsimp only [Relation.arrayAt, Semantic.arrayAt]
    ring
  have heq_embed : Semantic.maskEmbed (absQM31 running) = Semantic.maskEmbed (absQM31 masked) :=
    hrun_eq_term.trans (hmtr.symm.trans hmasked_eq_termZ.symm)
  exact Relation.absQM31_injective_on running masked crun cmasked (maskEmbed_injective heq_embed)

#check @rounds_bnd_of_endpoint
#print axioms rounds_bnd_of_endpoint
#check @harith_of_endpoint
#print axioms harith_of_endpoint
end AspisBlitzRustConvW14
end
