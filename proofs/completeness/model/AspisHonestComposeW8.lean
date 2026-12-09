import AspisHonestHelperColumnW8
import AspisHonestMaskRefinesW8
import AspisHonestWallet64W7

/-! W8, part 3 (1 December 2026): two `Writes` clauses, `HonestW6` from its remaining clauses,
and the composed statement.

`Writes`, challenge clause. Rows 0..24 of the honest transcript are answered by the duplex
sampler with `liftChallenge (sigma i b, x)` (row 0 by `DuplexSamplers.initial`, rows 1..24 by
`DuplexSamplers.plain`), and `SelectedChallengeMap.semantic_row` gives `sigma i = semChal` for
`i < 25`, which is the lift of `qm31Sample`. So every challenge of rows 0..24 is the lift of a
QM31 value (`row_lift`), and `chQOf` (that value) satisfies `ch i = lift (chQ i)` by
construction (`ch_clause`). This is the run's own QM31 challenge as the MODEL transcript draws
it. That the Rust `SemanticTranscript::semantic_scalar` returns the same value is the prover-side
transcript refinement; it is not proved here (retained, see RECORD-W8).

`Writes`, row-25 clause. host_semantic.rs `before_z0_values(claims, extras)` writes
`out[29 p + lane] = from_qm31(claims[p][lane])` and `out[87 + lane] = from_qm31(extras[lane])`;
`beforeZ0` is that array (each index is written once; the closed form is the loop's result). The
model reads `data.Y` through `SelectedOpeningClaims.Y`, `pointClaims row25 p l = row25 (29 p + l)`
and `extra row25 l = row25 (87 + l)`. `Y_row25`: if the row-25 payload of the run is
`beforeZ0 claims extras`, then `Y ⟨j⟩ l = lift (claims j l)` and `Y 3 l = lift (extras l)`.

`honestW6_of`: `HonestW6` from a `Holds` run and the clauses still open, with Refines (i), (ii),
(iii), (iv) discharged by W8 part 1, W8 part 2 and W7. `complete_w8`: the composed statement. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.ComposeW8
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open AspisV8R15.ExactTowerBase AspisWideTower
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5 HonestRunW5
open AspisRefine.IdentifyW6
attribute [local instance] Classical.propDecidable

/-! ### Challenge clause -/

theorem initial_sigma (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (r : State) (hm : LiteralTranscript.erase m = .initial r) :
    ∃ s s', (eval H (LiteralByteSampler.samp 0 P m).toProgram).2 =
      (TranscriptView.Value.ordinary (SelectedChallengeMap.sigma 0 s), s') := by
  rw [value_unified, hm, UnifiedSampler.row_zero, DuplexSamplers.initial_eval]
  exact ⟨_, _, rfl⟩

theorem plain_sigma (H : Bytes → State) (i : Nat) (h0 : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (b : SelectedTranscriptParams.Message) (hm : LiteralTranscript.erase m = .payload b) :
    ∃ s s', (eval H (LiteralByteSampler.samp i P m).toProgram).2 =
      (TranscriptView.Value.ordinary (SelectedChallengeMap.sigma i s), s') := by
  rw [value_unified, hm, UnifiedSampler.row_ordinary _ _ i h0 h26 h31, DuplexSamplers.plain_eval]
  exact ⟨_, _, rfl⟩

section Challenges
variable (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (step : Step)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)

/-- Every challenge of rows 0..24 of the honest transcript is the lift of a QM31 value. -/
theorem row_lift (hs : SemRows stored H pub step semRule root c1 c2) (i : Fin 25) :
    ∃ v : QM31Exact, chalVal (chalAt stored H pub step i.val) = IdentifyW6.lift v := by
  have hm := msg_sem stored H pub step semRule root c1 c2 hs i
  have hi := i.isLt
  have key : ∃ s s', chalAt stored H pub step i.val =
      (TranscriptView.Value.ordinary (SelectedChallengeMap.sigma i.val s), s') := by
    by_cases h0 : i.val = 0
    · have h := initial_sigma H (prefixOf stored H pub step i.val) (msgAt stored H pub step i.val)
        root (by rw [hm]; simp [HonestSemanticReader.rowMessage, HonestSemanticReader.message, h0,
          LiteralTranscript.erase])
      rw [h0] at h ⊢
      simpa only [h0] using h
    · obtain ⟨b, hb⟩ : ∃ b, LiteralTranscript.erase (msgAt stored H pub step i.val) = .payload b := by
        rw [hm]
        simp only [HonestSemanticReader.rowMessage, HonestSemanticReader.message, h0, ite_false]
        split <;> exact ⟨_, rfl⟩
      exact plain_sigma H i.val h0 (by omega) (by omega) _ _ b hb
  obtain ⟨s, s', hv⟩ := key
  refine ⟨R0P.SemSource.qm31Sample s, ?_⟩
  have hv' : chalAt stored H pub step i.val =
      (TranscriptView.Value.ordinary (SelectedChallengeMap.sigma i.val s), s') := hv
  rw [hv']
  show SelectedChallengeMap.sigma i.val s = _
  rw [SelectedChallengeMap.semantic_row i.val hi s]
  rfl

/-- The run's QM31 challenges of rows 0..24. -/
def chQOf (hs : SemRows stored H pub step semRule root c1 c2) (i : Fin 25) : QM31Exact :=
  Classical.choose (row_lift stored H pub step semRule root c1 c2 hs i)

theorem ch_clause (hs : SemRows stored H pub step semRule root c1 c2) (i : Fin 25) :
    chalVal (chalAt stored H pub step i.val) =
      IdentifyW6.lift (chQOf stored H pub step semRule root c1 c2 hs i) :=
  Classical.choose_spec (row_lift stored H pub step semRule root c1 c2 hs i)

end Challenges

/-! ### Row-25 clause -/

/-- `WideExact::from_qm31`, as a low wide value. -/
def lowOf (v : QM31Exact) : SemanticCoefficientCodec.LowWide := ⟨IdentifyW6.lift v, rfl⟩

/-- `before_z0_values(claims, extras)`: claims point-major, then the 29 extras. -/
def beforeZ0 (claims : Fin 3 → Fin 29 → QM31Exact) (extras : Fin 29 → QM31Exact) :
    CircleRecordCodec.Payload 0 := fun k =>
  if h : k.val < 87 then lowOf (claims ⟨k.val / 29, by omega⟩ ⟨k.val % 29, by omega⟩)
  else lowOf (extras ⟨k.val - 87, by have := k.isLt; change k.val < 116 at this; omega⟩)

theorem beforeZ0_point (claims : Fin 3 → Fin 29 → QM31Exact) (extras : Fin 29 → QM31Exact)
    (j : Fin 3) (l : Fin 29) :
    CircleRecordCodec.pointClaims (beforeZ0 claims extras) j l = lowOf (claims j l) := by
  have hj := j.isLt
  have hl := l.isLt
  unfold CircleRecordCodec.pointClaims beforeZ0
  rw [dif_pos (by show 29 * j.val + l.val < 87; omega)]
  congr 2
  · exact Fin.ext (by show (29 * j.val + l.val) / 29 = j.val; omega)
  · exact Fin.ext (by show (29 * j.val + l.val) % 29 = l.val; omega)

theorem beforeZ0_extra (claims : Fin 3 → Fin 29 → QM31Exact) (extras : Fin 29 → QM31Exact)
    (l : Fin 29) : CircleRecordCodec.extra (beforeZ0 claims extras) l = lowOf (extras l) := by
  have hl := l.isLt
  unfold CircleRecordCodec.extra beforeZ0
  rw [dif_neg (by show ¬ (87 + l.val < 87); omega)]
  congr 2
  exact Fin.ext (by show 87 + l.val - 87 = l.val; omega)

theorem Y_row25 (o : SelectedOpeningData.Payloads) (claims : Fin 3 → Fin 29 → QM31Exact)
    (extras : Fin 29 → QM31Exact) (h : o.row25 = beforeZ0 claims extras) :
    (∀ (j : Fin 3) l, SelectedOpeningClaims.Y o.row25 o.row26 o.row27 ⟨j.val, by omega⟩ l =
        IdentifyW6.lift (claims j l)) ∧
      ∀ l, SelectedOpeningClaims.Y o.row25 o.row26 o.row27 3 l = IdentifyW6.lift (extras l) := by
  refine ⟨fun j l => ?_, fun l => ?_⟩
  · rw [h]
    rcases j with ⟨_ | _ | _ | n, hj⟩
    · exact congrArg Subtype.val (beforeZ0_point claims extras 0 l)
    · exact congrArg Subtype.val (beforeZ0_point claims extras 1 l)
    · exact congrArg Subtype.val (beforeZ0_point claims extras 2 l)
    · omega
  · rw [h]
    exact congrArg Subtype.val (beforeZ0_extra claims extras l)

/-! ### `HonestW6` from its remaining clauses -/

section Assembly
variable (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (H : Bytes → State)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW)

/-- `HonestW6` for a `Holds` run, from:
- construction facts of the `RustSem` built from the run: `hchQ` (its challenges are the run's),
  `hrun`/`hpadE` (its `h1` and `pad` are the helper builder's output and the lifted padding),
  `hmask` (`maskFn` is `state_only_selected_mask_value`), `hc` (`claimsFn` is `point_claims`);
- the prover's payloads: `h14` (row 14 is `mask_sum`), `hcoef` (rows 15..24 are the round
  polynomials), `h25` (row 25 is `before_z0_values`);
- W7's `TermRun` (with the non-abort of `terminal_qm31`) and the two library contracts;
- `hreg`, `hact` (the helper reads the model trace `T`; the Rust active-row list);
- `hp` (the padding is a prover padding), `hM`, `hpole` and `htrace` (W4's `TraceOK`);
- `hmatch` (the matching identification). -/
theorem honestW6_of (c : Choices) (h : Holds c x H p q tr data) (r : RustSem)
    (hchQ : r.chQ = chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows)
    (h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) = IdentifyW6.lift r.maskSum)
    (hcoef : ∀ j k, (SemanticPayloadView.coeffAt (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val))
    (h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)))
    (T : R0P.Trace HonestSpend.M31) (reg : List (HelperColumnW8.RLink QM31Exact))
    (act : Fin 1024 → Prop) (padQ : Fin 1024 → QM31Exact)
    (hrun : (HelperColumnW8.helperRust (r.pre 0) (r.pre 1) reg).bind
      (HelperColumnW8.applyPad act padQ) = some r.h1)
    (hpadE : r.pad = fun b => IdentifyW6.lift (padQ b))
    (hp : HonestHelperW2.ProverPad padQ) (hact : ∀ b, act b ↔ R0P.CopyActiveRow b)
    (hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg)
    (hM : HonestMaskReads.Agree r.C T)
    (hpole : HonestCopyHelper.OffPole (r.pre 0) (r.pre 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T))
    (hmask : MaskRefinesW8.MaskDef r) (hc : r.claimsFn = PointClaimsW7.claimsRust r)
    (t : TerminalW7.TermRun r x) (htrace : TraceOK r x w)
    (hmatch : ∃ (m : AspisRefine.HonestOpeningClaims.Coeffs) (rr : AspisRefine.HonestOpeningClaims.Rows)
      (g k a0 a1 : WideExact) (root : AspisV8R19.SourceDuplexStep.State),
      data = AspisRefine.HonestOpeningMatches.matching m rr g k a0 a1 root ∧
      q0 = AspisRefine.HonestOpeningClaims.batch m g) :
    HonestW6 x w H p q tr data q0 := by
  have h26 := HelperColumnW8.refines_i r x T reg act padQ hrun hpadE hp hact hreg hM hpole
  have hR : Refines r x := TerminalW7.refines_of r x h26
    (MaskRefinesW8.refines_ii r hmask) hc t
  have hY := Y_row25 c.o (r.claimsFn r.alpha)
    (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) h25
  have eY := congrArg MatchingSupport.Data.Y h.data_eq
  have hW : Writes r (semAt (c.S H data q) H c.pub (c.st data q) c.semRule)
      (fun i => chalVal (chalAt (c.S H data q) H c.pub (c.st data q) i.val)) data := by
    refine ⟨fun i => ?_, h14, hcoef, fun j l => ?_, fun l => ?_⟩
    · rw [hchQ]
      exact ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows i
    · rw [eY]
      exact hY.1 j l
    · rw [eY]
      exact hY.2 l
  exact ⟨c, h, ⟨r, hW, hR, htrace⟩, hmatch⟩

end Assembly

/-- The composed statement. For a `WalletHonest64` payment and a run in `Holds` (W5's honest
run, which `honestW5_wallet64` provides at every oracle off the row-31 event, the first counted
event), with the clauses that are still open supplied as premises, the verifier's arithmetic
check accepts. Every premise after `h` is listed in RECORD-W8.md with its status. -/
theorem complete_w8 (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : Wallet64W7.WalletHonest64 x w) (H : Bytes → State)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW)
    (c : Choices) (h : Holds c x H p q tr data) (r : RustSem)
    (hchQ : r.chQ = chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows)
    (h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) = IdentifyW6.lift r.maskSum)
    (hcoef : ∀ j k, (SemanticPayloadView.coeffAt (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val))
    (h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)))
    (T : R0P.Trace HonestSpend.M31) (reg : List (HelperColumnW8.RLink QM31Exact))
    (act : Fin 1024 → Prop) (padQ : Fin 1024 → QM31Exact)
    (hrun : (HelperColumnW8.helperRust (r.pre 0) (r.pre 1) reg).bind
      (HelperColumnW8.applyPad act padQ) = some r.h1)
    (hpadE : r.pad = fun b => IdentifyW6.lift (padQ b))
    (hp : HonestHelperW2.ProverPad padQ) (hact : ∀ b, act b ↔ R0P.CopyActiveRow b)
    (hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg)
    (hM : HonestMaskReads.Agree r.C T)
    (hpole : HonestCopyHelper.OffPole (r.pre 0) (r.pre 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T))
    (hmask : MaskRefinesW8.MaskDef r) (hc : r.claimsFn = PointClaimsW7.claimsRust r)
    (t : TerminalW7.TermRun r x) (htrace : TraceOK r x w)
    (hmatch : ∃ (m : AspisRefine.HonestOpeningClaims.Coeffs) (rr : AspisRefine.HonestOpeningClaims.Rows)
      (g k a0 a1 : WideExact) (root : AspisV8R19.SourceDuplexStep.State),
      data = AspisRefine.HonestOpeningMatches.matching m rr g k a0 a1 root ∧
      q0 = AspisRefine.HonestOpeningClaims.batch m g) :
    AspisR33.arithmeticSR33 p q tr = true :=
  arithmetic_w6 x w H p q tr data q0 (HonestWallet.rspend_of hw.1)
    (honestW6_of x w H p q tr data q0 c h r hchQ h14 hcoef h25 T reg act
      padQ hrun hpadE hp hact hreg hM hpole hmask hc t htrace hmatch)
    h.queries_eq

#print axioms row_lift
#print axioms ch_clause
#print axioms beforeZ0_point
#print axioms beforeZ0_extra
#print axioms Y_row25
#print axioms honestW6_of
#print axioms complete_w8
end AspisRefine.ComposeW8
