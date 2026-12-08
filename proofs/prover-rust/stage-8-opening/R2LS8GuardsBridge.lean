import R2LS8Outcome
import QuickPin3RecordBridge

/-!
# Stage 8 Guards & Non-Degeneracy Bridge (`R2LS8GuardsBridge`)

Discharges Link 2 (`hguards_eq`) and the `NonDegenerateCheck` equality directly from
`Stage7To8Values`, `stage8_transcript_chain_eq`, and `QuickPin3RecordBridge`:
1. `absQ_eq_rep54_of_qm31EqQ4`: `qm31EqQ4 q m → absQ q = canonicalRep22 baseF words54 tower54 m`.
2. `absWide_eq_ext54_of_wideExactEqE5`: `wideExactEqE5 w e → absWide w = FieldInstanceVb.ext54 e`.
3. `wideExactEqE5_of_absWide_eq_ext54`: `CanonWideExact w → absWide w = FieldInstanceVb.ext54 e → wideExactEqE5 w e`.
4. `callSiteChallengesMatch_of_interface`: builds `PTOP.QuickPin3.CallSiteChallengesMatch`
   from `Stage7To8Values`, `stage8_transcript_chain_eq`, and sampler limb agreement.
5. `guards_and_nondeg_eq_of_callSiteMatch`: applies `QuickPin3RecordBridge.issuedGuardRecord2_eq_sourceIssued_except_node`
   + `guards_congr_node` to prove:
   - `decide (PTOP.GuardModel.traceGuard s) = decide (PTOP.GuardModel.traceGuard grec)`
   - `decide (PTOP.GuardModel.guard4Fixed s) = decide (PTOP.GuardModel.guard4Fixed grec)`
   - `decide (PTOP.GuardModel.NonDegenerate s) = decide (PTOP.GuardModel.NonDegenerateValues (absWide kappa) (absWide alpha0))`
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Asm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.X8 PTOP.R2L.Glue PTOP.QuickPin3
open FieldInstance54

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩

/-- Canonical `Q4 ≃ QM31` equivalence (definitionally equal to `ManySpend.Quick.realRep`). -/
abbrev s8Rep54 : _root_.Equiv Q4 FieldInstance54.QM31 :=
  PTOP.ComposeArithmetic22P.canonicalRep22 FieldInstanceVb.baseF
    FieldInstanceVb.words54 FieldInstanceVb.tower54

/-! ## 1. Limb-Equality ↔ Field-Equivalence Bridges (`s8Rep54`, `FieldInstanceVb.ext54`) -/

private theorem absM31_eq_m31Res (x : aspis_core.field.M31) (f : Fin 2147483647)
    (h : x.val = f.val) :
    absM31 x = FieldInstance54.m31Res f := by
  apply ZMod.val_injective
  unfold absM31
  rw [ZMod.val_natCast, h, Nat.mod_eq_of_lt f.isLt]
  rfl

theorem absQ_eq_rep54_of_qm31EqQ4 {q : aspis_core.field.QM31} {m : Q4}
    (h : qm31EqQ4 q m) :
    absQ q = s8Rep54 m := by
  rw [s8Rep54, FieldInstanceVb.rep54]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
  · exact absM31_eq_m31Res q.c0.a (m 0) h.1
  · exact absM31_eq_m31Res q.c0.b (m 1) h.2.1
  · exact absM31_eq_m31Res q.c1.a (m 2) h.2.2.1
  · exact absM31_eq_m31Res q.c1.b (m 3) h.2.2.2

theorem absWide_eq_ext54_of_wideExactEqE5 {w : aspis_core.field.wide_exact.WideExact} {e : E5}
    (h : wideExactEqE5 w e) :
    absWide w = FieldInstanceVb.ext54 e := by
  change absWide w = FieldInstance54.wideLimbEquiv e
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
  · exact absM31_eq_m31Res w.c0.c0.a (e 0) (h 0)
  · exact absM31_eq_m31Res w.c0.c0.b (e 1) (h 1)
  · exact absM31_eq_m31Res w.c0.c1.a (e 2) (h 2)
  · exact absM31_eq_m31Res w.c0.c1.b (e 3) (h 3)
  · exact absM31_eq_m31Res w.c1.c0.a (e 4) (h 4)
  · exact absM31_eq_m31Res w.c1.c0.b (e 5) (h 5)
  · exact absM31_eq_m31Res w.c1.c1.a (e 6) (h 6)
  · exact absM31_eq_m31Res w.c1.c1.b (e 7) (h 7)

private theorem m31_val_eq_of_absM31_eq_m31Res (x : aspis_core.field.M31)
    (hx : x.val < 2147483647) (f : Fin 2147483647)
    (heq : absM31 x = FieldInstance54.m31Res f) :
    x.val = f.val := by
  have h1 := congrArg ZMod.val heq
  unfold absM31 at h1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx] at h1
  exact h1

theorem wideExactEqE5_of_absWide_eq_ext54 {w : aspis_core.field.wide_exact.WideExact} {e : E5}
    (hw : CanonWideExact w) (heq : absWide w = FieldInstanceVb.ext54 e) :
    wideExactEqE5 w e := by
  change absWide w = FieldInstance54.wideLimbEquiv e at heq
  have hre := congrArg QuadraticAlgebra.re heq
  have him := congrArg QuadraticAlgebra.im heq
  have h00 := congrArg (fun z => z.re.re) hre
  have h01 := congrArg (fun z => z.re.im) hre
  have h02 := congrArg (fun z => z.im.re) hre
  have h03 := congrArg (fun z => z.im.im) hre
  have h10 := congrArg (fun z => z.re.re) him
  have h11 := congrArg (fun z => z.re.im) him
  have h12 := congrArg (fun z => z.im.re) him
  have h13 := congrArg (fun z => z.im.im) him
  intro k
  fin_cases k
  · exact m31_val_eq_of_absM31_eq_m31Res w.c0.c0.a hw.1.1.1 (e 0) h00
  · exact m31_val_eq_of_absM31_eq_m31Res w.c0.c0.b hw.1.1.2 (e 1) h01
  · exact m31_val_eq_of_absM31_eq_m31Res w.c0.c1.a hw.1.2.1 (e 2) h02
  · exact m31_val_eq_of_absM31_eq_m31Res w.c0.c1.b hw.1.2.2 (e 3) h03
  · exact m31_val_eq_of_absM31_eq_m31Res w.c1.c0.a hw.2.1.1 (e 4) h10
  · exact m31_val_eq_of_absM31_eq_m31Res w.c1.c0.b hw.2.1.2 (e 5) h11
  · exact m31_val_eq_of_absM31_eq_m31Res w.c1.c1.a hw.2.2.1 (e 6) h12
  · exact m31_val_eq_of_absM31_eq_m31Res w.c1.c1.b hw.2.2.2 (e 7) h13

/-! ## 2. `CallSiteChallengesMatch` from `Stage7To8Values` + `stage8_transcript_chain_eq` -/

theorem callSiteChallengesMatch_of_interface
    (_platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (H : Hash)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (w8 : Stage8PrefixWitness H backend built reserved context)
    (p27 p28 p29 p30 p31 : Bytes)
    (queries : Array U32 22#usize)
    (ch : PublicChallenges7)
    (hch_alpha : ch.alpha = m5.alpha)
    (hch_z0 : ch.z0 = m5.z0)
    (hch_z1 : ch.z1 = m5.z1)
    (hch_gamma : wideExactEqE5 w8.gamma ch.gamma)
    (hch_kappa : wideExactEqE5 w8.kappa ch.kappa)
    (hch_alpha0 : wideExactEqE5 w8.alpha0 ch.alpha0)
    (hch_alpha1 : wideExactEqE5 w8.alpha1 ch.alpha1)
    (hch_queries : ch.queries =
      (queryAnswers5 H
        (blockAnswers5 H
          (blockAnswers5 H
            (blockAnswers5 H
              (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced
              28 p28).advanced
            29 p29).advanced
          30 p30).advanced
        p31).outcome.positions)
    (hq_pos : queries.val.map UScalar.val =
      (queryAnswers5 H
        (blockAnswers5 H
          (blockAnswers5 H
            (blockAnswers5 H
              (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced
              28 p28).advanced
            29 p29).advanced
          30 p30).advanced
        p31).outcome.positions) :
    CallSiteChallengesMatch s8Rep54 FieldInstanceVb.ext54
      built w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries ch := by
  refine {
    halpha := fun i => by
      have hi : i.val < m5.alpha.length := by rw [hI.alpha_len]; exact i.isLt
      have hget : ch.alpha.getD i.val PVSim.Semantic.zero = m5.alpha[i.val]! := by
        rw [hch_alpha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            Option.getD_some, getElem!_pos m5.alpha i.val hi]
      rw [hget]
      exact absQ_eq_rep54_of_qm31EqQ4 (hI.alpha_eq i)
    hzx := fun i => by
      have hzlen : built.z.val.length = 2 :=
        built.z.property.trans (show (2#usize).val = 2 from rfl)
      fin_cases i
      · have h0 : built.z.val[0]'(by omega) = built.z.val[0]! := (getElem!_pos built.z.val 0 (by omega)).symm
        change absQ (built.z.val[0]'(by omega)).x = s8Rep54 ch.z0.1
        rw [h0, hch_z0]
        exact absQ_eq_rep54_of_qm31EqQ4 hI.z0_eq.1
      · have h1 : built.z.val[1]'(by omega) = built.z.val[1]! := (getElem!_pos built.z.val 1 (by omega)).symm
        change absQ (built.z.val[1]'(by omega)).x = s8Rep54 ch.z1.1
        rw [h1, hch_z1]
        exact absQ_eq_rep54_of_qm31EqQ4 hI.z1_eq.1
    hzy := fun i => by
      have hzlen : built.z.val.length = 2 :=
        built.z.property.trans (show (2#usize).val = 2 from rfl)
      fin_cases i
      · have h0 : built.z.val[0]'(by omega) = built.z.val[0]! := (getElem!_pos built.z.val 0 (by omega)).symm
        change absQ (built.z.val[0]'(by omega)).y = s8Rep54 ch.z0.2
        rw [h0, hch_z0]
        exact absQ_eq_rep54_of_qm31EqQ4 hI.z0_eq.2
      · have h1 : built.z.val[1]'(by omega) = built.z.val[1]! := (getElem!_pos built.z.val 1 (by omega)).symm
        change absQ (built.z.val[1]'(by omega)).y = s8Rep54 ch.z1.2
        rw [h1, hch_z1]
        exact absQ_eq_rep54_of_qm31EqQ4 hI.z1_eq.2
    hgamma := absWide_eq_ext54_of_wideExactEqE5 hch_gamma
    hkappa := absWide_eq_ext54_of_wideExactEqE5 hch_kappa
    halpha0 := absWide_eq_ext54_of_wideExactEqE5 hch_alpha0
    halpha1 := absWide_eq_ext54_of_wideExactEqE5 hch_alpha1
    hqueries := fun q => by
      have hlen : queries.val.length = 22 :=
        queries.property.trans (show (22#usize).val = 22 from rfl)
      have hqm : (queries.val.map UScalar.val)[q.val]? = some (queries.val[q.val]!).val := by
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
            getElem!_pos queries.val q.val (by omega)]
      rw [hch_queries, ← hq_pos, List.getD_eq_getElem?_getD, hqm, Option.getD_some]
  }

/-! ## 3. Discharge `hguards_eq` AND `NonDegenerateCheck` via `QuickPin3RecordBridge` -/

theorem guards_and_nondeg_eq_of_callSiteMatch
    (R : GuardLibraryRows2) (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (hg_inactive : g.inactive =
      (R0P.copyInactiveRows.image PTOP.GuardModel.physicalRow).erase
        (PTOP.GuardModel.physicalRow 0))
    (hg_shift : g.shift = nativeShiftPin3)
    (hg_node : ∀ idx, g.node idx =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        ((2 : FieldInstance54.QM31) *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re - 1))
    (foldPoint : Nat → FieldInstance54.WideE × FieldInstance54.WideE)
    (H : Hash)
    (built : host_semantic.BuiltSemantics Hash)
    (t4 t5 : transcript.Transcript Hash) (s22 : Slice U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize)
    (hqueries : transcript.Transcript.queries oracleDigest t4 31#u8 s22 = ok (.Ok queries, t5))
    (ch : PublicChallenges7)
    (hmatch : CallSiteChallengesMatch s8Rep54 FieldInstanceVb.ext54
      built gamma kappa alpha0 alpha1 queries ch) :
    let s := PTOP.GuardModel.sourceIssued g s8Rep54 FieldInstanceVb.ext54
      PTOP.Satisfier.Native.queryPoint foldPoint ch
    let grec := issuedGuardRecord2 R s built.alpha built.z
      gamma kappa alpha0 alpha1 queries
    decide (PTOP.GuardModel.traceGuard s) = decide (PTOP.GuardModel.traceGuard grec) ∧
    decide (PTOP.GuardModel.guard4Fixed s) = decide (PTOP.GuardModel.guard4Fixed grec) ∧
    decide (PTOP.GuardModel.NonDegenerate s) =
      decide (PTOP.GuardModel.NonDegenerateValues (absWide kappa) (absWide alpha0)) := by
  dsimp only
  let s := PTOP.GuardModel.sourceIssued g s8Rep54 FieldInstanceVb.ext54
    PTOP.Satisfier.Native.queryPoint foldPoint ch
  let c := issuedGuardRecord2 R s built.alpha built.z gamma kappa alpha0 alpha1 queries
  have hrec := issuedGuardRecord2_eq_sourceIssued_except_node R hRevSpec
    g hg_inactive hg_shift hg_node
    s8Rep54 FieldInstanceVb.ext54 foldPoint
    built gamma kappa alpha0 alpha1 queries ch hmatch
  have hqr : QueriesInRange queries :=
    transcript_queries_in_range2 R oracleDigest t4 t5 31#u8 s22 queries hqueries
  have hq_lt : ∀ q : Fin 22, s.queries q < 2 ^ 18 := by
    intro q
    change ch.queries.getD q.val 0 < 2 ^ 18
    rw [← hmatch.hqueries q]
    exact hqr q.val q.isLt
  have hcongr := guards_congr_node c s hrec.1 hrec.2 hq_lt
  refine ⟨?_, ?_, ?_⟩
  · exact decide_eq_decide.mpr hcongr.2.2.1.symm
  · exact decide_eq_decide.mpr hcongr.2.2.2.1.symm
  · have hnd : PTOP.GuardModel.NonDegenerate s ↔
        PTOP.GuardModel.NonDegenerateValues (absWide kappa) (absWide alpha0) := by
      unfold PTOP.GuardModel.NonDegenerate
      change PTOP.GuardModel.NonDegenerateValues (FieldInstanceVb.ext54 ch.kappa)
        (FieldInstanceVb.ext54 ch.alpha0) ↔ _
      rw [← hmatch.hkappa, ← hmatch.halpha0]
    exact decide_eq_decide.mpr hnd

#print axioms absQ_eq_rep54_of_qm31EqQ4
#print axioms absWide_eq_ext54_of_wideExactEqE5
#print axioms wideExactEqE5_of_absWide_eq_ext54
#print axioms callSiteChallengesMatch_of_interface
#print axioms guards_and_nondeg_eq_of_callSiteMatch

end PTOP.R2L.S8
end
