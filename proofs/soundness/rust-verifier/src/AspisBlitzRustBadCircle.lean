import AspisBlitzRustBadCoupling
import AspisRRKS16Hit
import AspisRRKS20Clean

/-! The circle-sample coincidence event `CirclePointsCoincide`, its
address-distinctness and independent-pair mass (`2 * circleCeiling`), its
adaptive campaign mass via `no_third_route` + `nodeC_hit_mass`, and the
instantiated Rust campaign soundness theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustBad
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortCompactDraft OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport AspisRefine.Extension AspisV8PairedCommitment
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-- Exact one-sample atom ceiling for `qm31Sample : State → QM31Exact`:
`⌈2^256 / P^4⌉ / 2^256` where `P = 2^31 - 1` (`P^4 ≈ 2^124`). -/
def circleCeiling : ℚ :=
  (((256^32 - 1) / (AspisV8R15.ExactTowerBase.P^4) + 1 : Nat) : ℚ) / (256^32)

theorem circleCeiling_eq : circleCeiling =
    5444517880876220229045745149051146347265 / (2:ℚ)^256 := by
  norm_num [circleCeiling, AspisV8R15.ExactTowerBase.P]

theorem circleCeiling_nonneg : 0 ≤ circleCeiling := by
  unfold circleCeiling
  positivity

private def residueEquiv (B n : Nat) (hn : 0 < n) (r : Fin n) (hr : r.val < B) :
    Fin ((B - 1 - r.val) / n + 1) ≃ {x : Fin B // x.val % n = r.val} where
  toFun k := ⟨⟨r.val + n * k.val, by
    have hk : k.val ≤ (B - 1 - r.val) / n := by omega
    have hb := (Nat.mul_le_mul_left n hk).trans (Nat.mul_div_le (B - 1 - r.val) n)
    omega⟩, by simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt r.isLt]⟩
  invFun x := ⟨(x.val.val - r.val) / n, by
    have hx : x.val.val ≤ B - 1 := by omega
    have hb := Nat.div_le_div_right (c := n) (Nat.sub_le_sub_right hx r.val)
    omega⟩
  left_inv k := by
    apply Fin.ext
    simp only
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left k.val hn
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    simp only
    have hh := Nat.mod_add_div x.val.val n
    rw [x.property] at hh
    have hs : x.val.val - r.val = n * (x.val.val / n) := by omega
    rw [hs, Nat.mul_div_cancel_left _ hn]
    omega

private theorem encoded_atom_exact {A E : Type} [Fintype A] [Fintype E]
    {B n : Nat} (hn : 0 < n) (input : A ≃ Fin B) (output : Fin n ≃ E)
    (y : E) (hr : (output.symm y).val < B) :
    mean (fun a => indicator (output (R0C.ModuloCounting.reduce hn (input a)) = y)) =
      (((B - 1 - (output.symm y).val) / n + 1 : Nat) : ℚ) / B := by
  rw [R0C.Counting.mean_indicator_card]
  have hcard : Fintype.card A = B := (Fintype.card_congr input).trans (Fintype.card_fin B)
  rw [hcard]
  congr 1
  have he : {a : A // output (R0C.ModuloCounting.reduce hn (input a)) = y} ≃
      {x : Fin B // x.val % n = (output.symm y).val} :=
    input.subtypeEquiv (fun a => by
      rw [output.apply_eq_iff_eq_symm_apply]
      exact Fin.ext_iff)
  rw [Fintype.card_congr he,
    ← Fintype.card_congr (residueEquiv B n hn (output.symm y) hr), Fintype.card_fin]

private theorem encoded_atom_le {A E : Type} [Fintype A] [Fintype E]
    {B n : Nat} (hn : 0 < n) (hnB : n ≤ B)
    (input : A ≃ Fin B) (output : Fin n ≃ E) (y : E) :
    mean (fun a => indicator (output (R0C.ModuloCounting.reduce hn (input a)) = y)) ≤
      (((B - 1) / n + 1 : Nat) : ℚ) / B := by
  rw [encoded_atom_exact hn input output y ((output.symm y).isLt.trans_le hnB)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg B)
  exact_mod_cast Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le (B - 1) (output.symm y).val)) 1

private theorem qm31_atom_le (y : AspisV8R15.ExactTowerBase.QM31Exact) :
    mean (fun s : State => indicator (R0P.SemSource.qm31Sample s = y)) ≤ circleCeiling := by
  unfold R0P.SemSource.qm31Sample circleCeiling
  exact encoded_atom_le (by norm_num [AspisV8R15.ExactTowerBase.P])
    (by norm_num [AspisV8R15.ExactTowerBase.P])
    R0C.ModuloField.blockRank R0P.SemSource.qm31Rank y

private theorem circle1_mass_le (z0 : AspisR0.ChordGeometry.Point AspisWideTower.WideExact)
    (hz0 : z0 ≠ R0P.SemSource.circleFallback1) :
    mean (fun s : State => indicator
      (R0P.SemSource.circleBad1Pred z0 (R0P.SemSource.qm31Sample s))) ≤ circleCeiling := by
  let bad := Finset.univ.filter (R0P.SemSource.circleBad1Pred z0)
  have hm := R0C.ModuloCounting.event_mass_le R0P.SemSource.qm31Sample
    circleCeiling qm31_atom_le bad
  have he (s : State) : R0P.SemSource.qm31Sample s ∈ bad ↔
      R0P.SemSource.circleBad1Pred z0 (R0P.SemSource.qm31Sample s) := by
    simp [bad]
  rw [mean_congr (fun s => indicator_iff (he s))] at hm
  have hc : (bad.card : ℚ) ≤ 1 := by
    exact_mod_cast R0P.SemSource.circleBad1_card z0 hz0
  exact hm.trans (by nlinarith [circleCeiling_nonneg])

/-- The two circle sample points selected by the model run at rows 25 and 26
coincide. Matches the Rust finishing check `z0 ≠ z1` via `selectedSample`. -/
def CirclePointsCoincide (H : Bytes → State) (input : Input) : Prop :=
  ∃ parsed, AspisOneTx.parseSummed input.stored = some parsed ∧
    CircleMap.selectedSample .First
        (Messages.causalBlock H input.statement input.stored parsed 25) =
      CircleMap.selectedSample .Second
        (Messages.causalBlock H input.statement input.stored parsed 26)

/-- Context-indexed wrapper matching the argument order of `ConverseOffFilter`. -/
def circlePointsCoincideCtx (d : Input) (c : EntryContext) (H : Bytes → State) : Prop :=
  CirclePointsCoincide H (callerImage d c)

/-- Row 25 and row 26 absorb addresses are always distinct (they differ at the
round-label byte at index 33). Thus the two circle-sample squeeze addresses
are distinct unless an oracle collision occurs between these absorb outputs. -/
theorem absorb_25_ne_26 (s0 s1 : State) (d0 d1 : Bytes) :
    RawTranscriptFrameBytes.absorb s0 25 d0 ≠ RawTranscriptFrameBytes.absorb s1 26 d1 := by
  intro h
  have h33 := congrArg (fun l : Bytes => (l.drop 33).head?) h
  simp [RawTranscriptFrameBytes.absorb, RawTranscriptFrameBytes.label,
    List.drop_append, bytes_length] at h33

/-- Independent-pair coincidence mass: for two independent uniform states
`s0, s1 : State`, the probability that `selectedSample .First s0 = selectedSample .Second s1`
is at most `2 * circleCeiling` (where `circleCeiling = 5444517880876220229045745149051146347265 / 2^256 ≈ 2^-124`). -/
theorem independent_coincidence_mass :
    mean (fun s0 : State => mean (fun s1 : State =>
      indicator (CircleMap.selectedSample .First s0 = CircleMap.selectedSample .Second s1))) ≤
      2 * circleCeiling := by
  have hrow : ∀ s0 : State,
      mean (fun s1 : State =>
        indicator (CircleMap.selectedSample .First s0 = CircleMap.selectedSample .Second s1)) ≤
      indicator (R0P.SemSource.qm31Sample s0 = R0P.SemSource.circleFallbackParameter1) +
        circleCeiling := by
    intro s0
    by_cases h0 : R0P.SemSource.circleSample0 s0 = R0P.SemSource.circleFallback1
    · have h1 : mean (fun s1 : State =>
          indicator (CircleMap.selectedSample .First s0 = CircleMap.selectedSample .Second s1)) ≤ 1 := by
        rw [← mean_const (X := State) (1 : ℚ)]
        exact mean_mono (fun _ => by unfold indicator; split_ifs <;> norm_num)
      have hz0 : R0P.SemSource.z0Bad' (R0P.SemSource.circleSample0 s0) := by
        unfold R0P.SemSource.z0Bad' R0C.SemStatement.z0Bad
        exact Or.inr h0
      have hq : R0P.SemSource.qm31Sample s0 = R0P.SemSource.circleFallbackParameter1 :=
        (R0P.SemSource.circleSample0_bad_iff s0).mp hz0
      have hi : indicator (R0P.SemSource.qm31Sample s0 = R0P.SemSource.circleFallbackParameter1) = 1 := by
        simp [indicator, hq]
      linarith [circleCeiling_nonneg]
    · have hle : mean (fun s1 : State =>
          indicator (CircleMap.selectedSample .First s0 = CircleMap.selectedSample .Second s1)) ≤
          mean (fun s1 : State =>
            indicator (R0P.SemSource.circleBad1Pred (R0P.SemSource.circleSample0 s0)
              (R0P.SemSource.qm31Sample s1))) := by
        apply mean_mono
        intro s1
        apply indicator_mono
        intro heq
        change R0P.SemSource.circleSample0 s0 = R0P.SemSource.circleSample1 s1 at heq
        unfold R0P.SemSource.circleBad1Pred R0C.SemStatement.z1Bad
        exact Or.inr heq.symm
      have hc := hle.trans (circle1_mass_le (R0P.SemSource.circleSample0 s0) h0)
      have hi : (0 : ℚ) ≤ indicator (R0P.SemSource.qm31Sample s0 = R0P.SemSource.circleFallbackParameter1) := by
        unfold indicator; split_ifs <;> norm_num
      linarith
  have hm : mean (fun s0 : State => mean (fun s1 : State =>
      indicator (CircleMap.selectedSample .First s0 = CircleMap.selectedSample .Second s1))) ≤
      circleCeiling + circleCeiling := by
    refine (mean_mono hrow).trans ?_
    rw [mean_add, mean_const]
    exact add_le_add (qm31_atom_le _) le_rfl
  linarith

private theorem hitFrom_of_getElem?_aux {X M C : Type}
    (bad : Prefix X M C → M → C → Prop) (x : X) :
    ∀ (rs prev : List (M × C)) (i : Nat) (m : M) (c : C),
      rs[i]? = some (m, c) → bad ⟨x, prev ++ rs.take i⟩ m c →
      GenericNoHit.hitFrom bad x prev rs
  | [], _, _, _, _, hget, _ => by simp at hget
  | (m', c') :: rest, prev, 0, m, c, hget, hbad => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
    rcases hget with ⟨rfl, rfl⟩
    unfold GenericNoHit.hitFrom
    exact Or.inl (by simpa using hbad)
  | (m', c') :: rest, prev, i + 1, m, c, hget, hbad => by
    simp only [List.getElem?_cons_succ] at hget
    unfold GenericNoHit.hitFrom
    exact Or.inr (hitFrom_of_getElem?_aux bad x rest (prev ++ [(m', c')]) i m c hget
      (by simpa [List.append_assoc] using hbad))

private theorem hitFrom_of_getElem? {X M C : Type}
    (bad : Prefix X M C → M → C → Prop) (x : X) (rs : List (M × C))
    (i : Nat) (m : M) (c : C)
    (hget : rs[i]? = some (m, c)) (hbad : bad ⟨x, rs.take i⟩ m c) :
    GenericNoHit.hitFrom bad x [] rs :=
  hitFrom_of_getElem?_aux bad x rs [] i m c hget (by simpa using hbad)

private theorem transcript_entry_causal (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public) (b : Bytes)
    (parsed : Parsed) (H : Bytes → State) (hb : Messages.ParseFact_rowBounds b parsed)
    (i : Nat) (hlo : 0 < i) (hhi : i < 31) :
    (Messages.transcript D X pub b parsed H 40).rounds[i]? =
      some (.payload ⟨rowBytes (Messages.storedView b parsed) i, hb i hlo (by omega)⟩,
        Messages.causalStep H pub b parsed i (Messages.causalState H pub b parsed i)) := by
  have he := Messages.transcript_entry_value (AspisR33.protocolR33 D X) b H pub
    (Messages.msgsOf D X pub b parsed H) 40 i (by omega)
  dsimp only at he
  have hv := Messages.causal_row_value D X pub b parsed H hb i hhi
  dsimp only at hv
  rw [hv] at he
  have he' : (Messages.transcript D X pub b parsed H 40).rounds[i]? =
      some (LiteralTranscript.erase ((AspisR33.protocolR33 D X).msg b
          (Messages.msgsOf D X pub b parsed H) i
          (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) b H pub
            (Messages.msgsOf D X pub b parsed H) i)),
        Messages.causalStep H pub b parsed i
          (UnifiedSampler.stateOf SelectedTranscriptParams.params
            (Messages.transcript D X pub b parsed H i))) := by
    simp only [Messages.transcript, LiteralTranscript.erasePrefix, List.getElem?_map, he,
      Option.map_some]
  rw [Messages.transcript_causal_state D X pub b parsed H hb i (by omega)] at he'
  rw [AspisR33.message_off33 D X b _ i _ (by omega)] at he'
  rw [Messages.early_bytes D X pub b parsed H hb i hlo (by omega)] at he'
  exact he'

/-- On any admitted, model-accepted entry image, `CirclePointsCoincide` triggers
`AspisAcceptance.bad` at round 25 (`bad0`) or round 26 (`bad1`), hence
`GenericNoHit.hitFrom` on `rounds40`. -/
theorem coincide_gives_hitFrom (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor) (P : Prover) (c : EntryContext) (H : Bytes → State)
    (himg : EntryImage c (eval H P).2)
    (hm : Transport.ModelAccepts D H (eval H P).2)
    (hcoinc : CirclePointsCoincide H (eval H P).2) :
    GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.FailureBound.expE D P)).2.1.1 []
      (AspisR33.FailureBound.rounds40 D P H (eval H (AspisR33.FailureBound.expE D P))) := by
  obtain ⟨_, pub, proof, _, image⟩ := himg
  obtain ⟨mpub, parsed, hpub, hp, stored, statement, _⟩ := id image
  obtain ⟨parsed', hp', heq⟩ := hcoinc
  have hp'' : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed' := by
    rw [← stored]; exact hp'
  have ep : parsed' = parsed := Option.some.inj (hp''.symm.trans hp)
  subst parsed'
  rw [stored, statement] at heq
  have hb := Messages.parsed_row_bounds _ _ hp
  have hstmt : (eval H (AspisR33.FailureBound.expE D P)).2.1.1 = mpub := by
    change (eval H (AspisR33.exp D P)).2.1.1 = mpub
    rw [Transport.settling_statement D P H, statement]
  have hreached := image_reached D X P H pub proof mpub parsed hpub hp image
  have hacc_can : (eval H (AspisR33.HitMass.original D
      (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode)
      (OraclePortStoredAdmissionC4.canon P))).2.2 = true := by
    rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision]
    exact accept_of_model D P H hm
  have hvalid_can := AspisRR.RoundKS20.canonical_valid AspisRR.RoundKS14.separatedNode D P H hacc_can
  have hvalid_exp : ∀ row, row < 33 →
      LiteralTranscript.valid row ((eval H (AspisR33.exp D P)).2.1.2 row) := by
    intro row hrow
    have hv := hvalid_can row hrow
    simp only [AspisR33.Run.input] at hv
    simp only [AspisR33.exp, AspisR33.HitMass.projected, eval_bind, eval,
      AspisR33.HitMass.recorded_eval, AspisR33.HitMass.original_eval,
      OraclePortStoredAdmissionC4.canon_eval] at hv ⊢
    change LiteralTranscript.valid row (CanonicalCutEnrichedTranscript.enrichMessage _ _)
    generalize (OraclePortStoredAdmissionC4.canonInput (eval H P).2).proof row = m at hv ⊢
    unfold LiteralTranscript.valid at hv
    split at hv <;> simp_all [CanonicalCutEnrichedTranscript.enrichMessage, LiteralTranscript.valid]
  rw [hstmt]
  change GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) mpub []
    (AspisR33.CleanFacts.rounds40 D P H (eval H (AspisR33.exp D P)))
  unfold AspisR33.CleanFacts.rounds40
  set tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
  have hmap : (AspisR33.transcriptR33 (AspisR33.pr D) (AspisR33.CleanFacts.stored P H) H
      (eval H (AspisR33.exp D P)).2.1.1 (eval H (AspisR33.exp D P)).2.1.2 40).rounds.map
      (fun mc => (LiteralTranscript.erase mc.1, mc.2)) = tr.rounds := by
    have henrich : LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D)
        (AspisR33.CleanFacts.stored P H) H
        (eval H (AspisR33.exp D P)).2.1.1 (eval H (AspisR33.exp D P)).2.1.2 40) =
        AspisR33.Run.reached40 D (OraclePortStoredAdmissionC4.canon P) H := by
      simp only [AspisR33.Run.reached40, AspisR33.Run.input, OraclePortStoredAdmissionC4.canon_eval,
        AspisR33.CleanFacts.stored, AspisR33.exp, AspisR33.HitMass.projected, eval_bind, eval,
        AspisR33.HitMass.recorded_eval, AspisR33.HitMass.original_eval]
      apply transcript_off33
      intro j _
      exact CanonicalCutEnrichedTranscript.erase_enrichMessage _ _
    have hr := congrArg (fun p => p.rounds) (henrich.trans hreached)
    simpa only [LiteralTranscript.erasePrefix] using hr
  set rs := (AspisR33.transcriptR33 (AspisR33.pr D) (AspisR33.CleanFacts.stored P H) H
    (eval H (AspisR33.exp D P)).2.1.1 (eval H (AspisR33.exp D P)).2.1.2 40).rounds
  have h25t := transcript_entry_causal D X mpub (codecModelBytes proof) parsed H hb 25
    (by omega) (by omega)
  have h26t := transcript_entry_causal D X mpub (codecModelBytes proof) parsed H hb 26
    (by omega) (by omega)
  have hget_raw : ∀ (i : Nat) (b : SelectedTranscriptParams.Message) (c : LiteralTranscript.Challenge),
      i < 33 → tr.rounds[i]? = some (TranscriptView.Message.payload b, c) →
      ∃ m : LiteralTranscript.Message, rs[i]? = some (m, c) ∧ LiteralTranscript.valid i m := by
    intro i b c hi ht
    have hent := Messages.transcript_entry_value (AspisR33.pr D) (AspisR33.CleanFacts.stored P H) H
      (eval H (AspisR33.exp D P)).2.1.1 (eval H (AspisR33.exp D P)).2.1.2 40 i (by omega)
    dsimp only at hent
    rw [AspisR33.message_off33 D _ _ _ i _ (by omega)] at hent
    change rs[i]? = some ((eval H (AspisR33.exp D P)).2.1.2 i, _) at hent
    rw [← hmap, List.getElem?_map, hent] at ht
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
    exact ⟨(eval H (AspisR33.exp D P)).2.1.2 i, by rw [hent, ht.2], hvalid_exp i hi⟩
  obtain ⟨m25, h25, hv25⟩ := hget_raw 25 _ _ (by omega) h25t
  obtain ⟨m26, h26, hv26⟩ := hget_raw 26 _ _ (by omega) h26t
  have hlen : 26 < rs.length := by
    by_contra hle
    have hnone := List.getElem?_eq_none (by omega : rs.length ≤ 26)
    rw [hnone] at h26
    cases h26
  by_cases h0 : R0P.SemSource.circleSample0
      (Messages.causalBlock H mpub (codecModelBytes proof) parsed 25) =
      R0P.SemSource.circleFallback1
  · refine hitFrom_of_getElem? (AspisAcceptance.bad AspisOneTx.decodePairS) mpub rs 25 m25 _ h25 ?_
    have hround : (⟨mpub, rs.take 25⟩ : LiteralTranscript.Prefix).round = 25 := by
      simp [Prefix.round, List.length_take, Nat.min_eq_left (by omega : 25 ≤ rs.length)]
    rw [AspisAcceptance.bad_lt32 _ _ _ (by omega)]
    unfold LiteralClassifier.bad
    simp only [hround, show ¬ (25 : Nat) < 25 by omega, ite_false]
    simp only [LiteralOrdinaryDensity.event, hround, hv25, true_and, Messages.causalStep]
    norm_num only
    simp only [LiteralCircleDensity.bad0, SelectedChallengeMap.first_circle_view]
    unfold R0P.SemSource.z0Bad' R0C.SemStatement.z0Bad
    exact Or.inr h0
  · refine hitFrom_of_getElem? (AspisAcceptance.bad AspisOneTx.decodePairS) mpub rs 26 m26 _ h26 ?_
    have hround : (⟨mpub, rs.take 26⟩ : LiteralTranscript.Prefix).round = 26 := by
      simp [Prefix.round, List.length_take, Nat.min_eq_left (by omega : 26 ≤ rs.length)]
    rw [AspisAcceptance.bad_lt32 _ _ _ (by omega)]
    unfold LiteralClassifier.bad
    simp only [hround, show ¬ (26 : Nat) < 25 by omega, ite_false]
    simp only [LiteralOrdinaryDensity.event, hround, hv26, true_and, Messages.causalStep]
    norm_num only
    simp only [ite_false, ite_true]
    have hord : LiteralChallengeRead.ordinaryAt (rs.take 26) 25 =
        some (SelectedChallengeMap.sigma 25
          (Messages.causalBlock H mpub (codecModelBytes proof) parsed 25)) := by
      simp only [LiteralChallengeRead.ordinaryAt, List.getElem?_take,
        if_pos (by omega : 25 < 26), h25, Option.bind_some, Messages.causalStep,
        show (25 : Nat) ≠ 0 by omega, ite_false, Messages.causalBlock]
    simp only [LiteralCircleEvents.bad1, hord, LiteralCircleDensity.bad1]
    rw [(SelectedChallengeMap.circle_parameter_rows _).1,
        (SelectedChallengeMap.circle_parameter_rows _).2]
    refine ⟨?_, ?_⟩
    · simpa only [R0P.SemSource.circleSample0] using h0
    · change R0P.SemSource.circleSample0 _ = R0P.SemSource.circleSample1 _ at heq
      unfold R0P.SemSource.circleBad1Pred R0C.SemStatement.z1Bad
      exact Or.inr heq.symm

/-- Pointwise placement: any admitted, model-accepted submission of the padded
simulation where `CirclePointsCoincide` holds yields either a prefix collision
in its own log or a `classifier40` chain hit in the embedded campaign log. -/
theorem coincide_run_covered (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModel D d) id adv H k [] [] ≤ Q)
    (H : Bytes → State) (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ (eval H (simulate (paddedModel D d) id adv k [] [] [])).2)
    (hS : callerFilter r.context = false) (hrep : r.reply = true)
    (hcoinc : CirclePointsCoincide H (callerImage d r.context)) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) ∨
      R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
          (embed (paddedModel D d) adv (callerImage d)) k [] [])).1 := by
  obtain ⟨hruns, _⟩ := camp_embed_zero D AspisR33.dV_aspisR33 (paddedModel D d) adv
    (callerImage d) H (paddedModel_log D d H) k
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  have hcamp : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModel D d) adv (callerImage d)) k [] [])).2[i]? =
        some (toRun D AspisR33.dV_aspisR33 (callerImage d) H r) := by
    simp [hruns, hi]
  have hik : i < k := by
    by_contra hge
    have hle : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
        (embed (paddedModel D d) adv (callerImage d)) k [] [])).2.length ≤ i := by
      rw [AspisRR.RoundKS2.camp_length]; omega
    rw [List.getElem?_eq_none hle] at hcamp
    cases hcamp
  have heq := Option.some.inj (hcamp.symm.trans (AspisRR.RoundKS2.camp_get D AspisR33.dV_aspisR33
    (embed (paddedModel D d) adv (callerImage d)) H k [] [] i hik))
  let P := AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
    (embed (paddedModel D d) adv (callerImage d)) i [] []
  have hlog : r.log = (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 := by
    have h1 := congrArg Prod.fst heq
    simpa only [toRun, List.nil_append, P] using h1
  have himgP : callerImage d r.context = (eval H P).2 := by
    have h1 := congrArg (fun v : RunView => v.2.1) heq
    simpa only [toRun, AspisR33.HitMass.original_eval, P] using h1
  have hq : ∀ H' : Bytes → State, (eval H' P).1.length ≤ Q + i*1111 := by
    intro H'
    have h1 := AspisBlitzRustCampW3.model_prefix_reads D
      (embed (paddedModel D d) adv (callerImage d)) H' k [] [] i hik
    rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision] at h1
    have h2 := (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModel D d) adv
      (callerImage d) H' (paddedModel_log D d H') k).2
    have h3 := budget H'
    dsimp only [P]
    omega
  have spec := callerImage_spec d r.context hS
  rw [himgP] at spec hcoinc
  have hreply := submission_reply (paddedModel D d) adv H k [] [] [] r hr
  rw [paddedModel_admitted D d r.context hS] at hreply
  unfold modelOnImage at hreply
  rw [himgP] at hreply
  have hm : Transport.ModelAccepts D H (eval H P).2 := by
    unfold Transport.ModelAccepts
    rw [← hreply, hrep]
  have ha : (eval H (AspisR33.FailureBound.expE D P)).2.2 = true :=
    (Transport.experiment_acceptance D P H).mpr hm
  have hit := coincide_gives_hitFrom D X P r.context H spec hm hcoinc
  by_cases hc : RecordedBinaryExperimentBin.binaryCollision ((Q + i*1111) + 1111)
      (eval H (AspisR33.FailureBound.expE D P))
  · left
    change hitsBad _ emptyTable (eval H (AspisR33.exp D P)).1 at hc
    rw [AspisRR.Round190.exp_log, AspisRR.Round224.verifier_canonInput,
      AspisR33.HitMass.original_eval] at hc
    have hc' : BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
        ((Q + i*1111) + 1111) (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)) := by
      change hitsBad _ emptyTable (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1
      rw [AspisR33.HitMass.original_eval]
      exact AspisRR.RoundKS3.hitsBad_dup _ _ _ _ hc
    rw [hlog]
    exact coll_mono _ (by omega) _ _ hc'
  · right
    have hpf : AspisR33.HitMass.prefixHit (AspisCharge40.classifier40 AspisOneTx.decodePairS)
        D P (eval H (AspisR33.exp D P)) :=
      (AspisR33.CleanJoin.no_third_route D P (Q + i*1111) hq).1 H ha hc hit
    exact AspisRR.RoundKS3.hit_transport D (embed (paddedModel D d) adv (callerImage d)) k H i hik hpf

/-- Adaptive campaign mass of `CirclePointsCoincide` on admitted, model-accepted
submissions: bounded by `Q * capMax + k * verifierCharge40 + kappa(Q + 1111k)`. -/
theorem circlePointsCoincide_campaign_mass (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    badEventMass D d (circlePointsCoincideCtx d) adv k g ≤
      (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 +
      BinCombinedMerkleCollision.kappa (Q + k*1111) := by
  have hcoll : mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
      indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
        (eval (extendWith (embDomain D d adv k) h g)
          (simulate (paddedModel D d) id adv k [] [] [])).2)) ≤
      BinCombinedMerkleCollision.kappa (Q+k*1111) := by
    have hsup : support (simulate (paddedModel D d) id adv k [] [] []) ⊆ embDomain D d adv k := by
      simpa only [filtered_none] using support_sim_sub D d adv k
    rw [finite_support_extension_law _ _ hsup g
      (fun v => indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111) v.2))]
    exact shared_collision_mass (paddedModel D d) id adv k Q 1111
      SelectedTranscriptParams.params.iv (paddedModel_reads D d) (fun H => budget H _)
  have hhit : mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
      indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval (extendWith (embDomain D d adv k) h g)
          (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModel D d) adv (callerImage d)) k [] [])).1)) ≤
      (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 := by
    rw [finite_support_extension_law _ _ (support_camp_sub D d adv k) g
      (fun v => indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1))]
    rw [← AspisBlitzRustCamp.separatedDecision_eq_transportDecision]
    exact AspisRR.RoundKS16.nodeC_hit_mass D (embed (paddedModel D d) adv (callerImage d)) k Q
      (embed_reads D d adv k Q budget)
  have hstep : badEventMass D d (circlePointsCoincideCtx d) adv k g ≤
      mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
        indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
          (eval (extendWith (embDomain D d adv k) h g)
            (simulate (paddedModel D d) id adv k [] [] [])).2) +
        indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
          (eval (extendWith (embDomain D d adv k) h g)
            (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
              (embed (paddedModel D d) adv (callerImage d)) k [] [])).1)) := by
    unfold badEventMass
    apply mean_mono
    intro h
    refine (indicator_mono ?_).trans (indicator_or_le _ _)
    rintro ⟨r, hr, hS, hrep, hcoinc⟩
    rcases coincide_run_covered D X d adv k Q (fun H => budget H _)
        (extendWith (embDomain D d adv k) h g) r hr hS hrep hcoinc with hc | hh
    · exact Or.inl ⟨r, hr, hc⟩
    · exact Or.inr hh
  rw [mean_add] at hstep
  linarith

/-- INSTANTIATED CAMPAIGN THEOREM (direct instantiation of
`rust_campaign_soundness_conditional_bad` at `Bad' := CirclePointsCoincide`). -/
theorem rust_campaign_soundness_conditional_circle
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (box : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success)
    (conv : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success →
      ConverseOffFilter D X callerFilter (callerImage d) (circlePointsCoincideCtx d))
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    rustCampaignMass D d adv k g ≤
      ((Q:ℚ) + (k:ℚ))/(2:ℚ)^100 +
      (Q:ℚ) * AspisPerStep.RowStarts.capMax +
      (k:ℚ) * AspisRowStarts40.verifierCharge40 +
      2 * BinCombinedMerkleCollision.kappa (Q+k*1111) := by
  have h := rust_campaign_soundness_conditional_bad D X d (circlePointsCoincideCtx d)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    alloc box conv adv k Q hk budget g
    ((Q:ℚ) * AspisPerStep.RowStarts.capMax +
      (k:ℚ) * AspisRowStarts40.verifierCharge40 +
      BinCombinedMerkleCollision.kappa (Q+k*1111))
    (circlePointsCoincide_campaign_mass D X d adv k Q budget g)
  linarith

#check @circleCeiling_eq
#print axioms circleCeiling_eq
#check @absorb_25_ne_26
#print axioms absorb_25_ne_26
#check @independent_coincidence_mass
#print axioms independent_coincidence_mass
#check @circlePointsCoincide_campaign_mass
#print axioms circlePointsCoincide_campaign_mass
#check @rust_campaign_soundness_conditional_circle
#print axioms rust_campaign_soundness_conditional_circle

end AspisBlitzRustBad
end
