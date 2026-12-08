import R2LGuards2CallSites
import QuickPin3FibreBridge
import QuickPin3TableBridge
import QuickPin3StaticBridge
import GuardModelSourceIssued

/-! Call-site record equality and five-guard equivalence at `pin3`:
proves that `issuedGuardRecord2 R (sourceIssued g ...) sem.alpha sem.z gamma kappa alpha0 alpha1 queries`
agrees with `sourceIssued g rep ext Native.queryPoint foldPoint ch` on:
- ALL 21 non-`node` fields strictly (`order`, `first`, `inactive`, `alpha`, `shift`,
  `zx`, `zy`, `embedding`, `gamma`, `kappa`, `alpha0`, `alpha1`, `queries`,
  `cx`, `cy`, `lx`, `ly`, `nodes`, `w`, `challenge`, `eta`), and
- `node` on the entire 18-bit domain `idx < 2 ^ 18` (`lineNodeWide = interpolationNode`),
and therefore ALL FIVE emitted guards (`early16`, `earlySearch`, `traceGuard`, `guard4Fixed`,
plus `NonDegenerate`) evaluate on `sourceIssued` directly. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PTOP.QuickPin3

open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard PTOP.R2L PTOP.R2L.C
open PTOP.GuardModel PTOP.Satisfier AspisV8R15.ExactTowerBase

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

private theorem circlePowerPin3_eq_native (n : Nat) :
    TableArith.circlePowerPin3 n = Native.circlePower n := by
  have hrev : TableArith.rev18Pin3 n = Native.rev18 n := rfl
  exact congrArg (fun e => (⟨2, 1268011823⟩ : FieldInstance54.CM31) ^ (1024 + 4096 * e)) hrev

/-- Generic extensionality for `PTOP.GuardModel.Public` without unfolding record values. -/
private theorem public_eq_of_fields {Ch : Type} (a b : PTOP.GuardModel.Public Ch)
    (h1 : a.order = b.order) (h2 : a.first = b.first) (h3 : a.inactive = b.inactive)
    (h4 : a.alpha = b.alpha) (h5 : a.shift = b.shift) (h6 : a.zx = b.zx) (h7 : a.zy = b.zy)
    (h8 : a.embedding = b.embedding) (h9 : a.gamma = b.gamma) (h10 : a.kappa = b.kappa)
    (h11 : a.alpha0 = b.alpha0) (h12 : a.alpha1 = b.alpha1) (h13 : a.node = b.node)
    (h14 : a.queries = b.queries) (h15 : a.cx = b.cx) (h16 : a.cy = b.cy)
    (h17 : a.lx = b.lx) (h18 : a.ly = b.ly) (h19 : a.nodes = b.nodes)
    (h20 : a.w = b.w) (h21 : a.challenge = b.challenge) (h22 : a.eta = b.eta) :
    a = b := by
  cases a; cases b
  simp only [PTOP.SpecAttempt.Public.mk.injEq] at *
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩

/-- Dynamic challenge-value match between the emitted Rust call-site values and
the abstract model challenge tuple `ch : PublicChallenges7`. Since `rep` and `ext`
are equivalences, every Rust execution determines a unique matching `ch` on these fields. -/
structure CallSiteChallengesMatch {H : Type}
    (rep : _root_.Equiv PVSim.Causal.Q4 FieldInstance54.QM31)
    (ext : _root_.Equiv PVSim.Causal.E5 FieldInstance54.WideE)
    (sem : host_semantic.BuiltSemantics H)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize)
    (ch : PVSim.Causal.PublicChallenges7) : Prop where
  halpha : ∀ i : Fin 10,
    iota (absQM31 sem.alpha.val[i.val]!) = rep (ch.alpha.getD i.val PVSim.Semantic.zero)
  hzx : ∀ i : Fin 2,
    iota (absQM31 (sem.z.val[i.val]'(by simpa using i.isLt)).x) =
      if i = 0 then rep ch.z0.1 else rep ch.z1.1
  hzy : ∀ i : Fin 2,
    iota (absQM31 (sem.z.val[i.val]'(by simpa using i.isLt)).y) =
      if i = 0 then rep ch.z0.2 else rep ch.z1.2
  hgamma : absWide gamma = ext ch.gamma
  hkappa : absWide kappa = ext ch.kappa
  halpha0 : absWide alpha0 = ext ch.alpha0
  halpha1 : absWide alpha1 = ext ch.alpha1
  hqueries : ∀ q : Fin 22, (queries.val[q.val]!).val = ch.queries.getD q.val 0

/-- All 21 non-`node` fields of `issuedGuardRecord2` are strictly equal to `sourceIssued`,
and `node` agrees on every index `idx < 2 ^ 18`. -/
theorem issuedGuardRecord2_eq_sourceIssued_except_node {H : Type}
    (R : GuardLibraryRows2) (hRevSpec : StdU32ReverseBits)
    (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (hg_inactive : g.inactive =
      (R0P.copyInactiveRows.image PTOP.GuardModel.physicalRow).erase
        (PTOP.GuardModel.physicalRow 0))
    (hg_shift : g.shift = nativeShiftPin3)
    (hg_node : ∀ idx, g.node idx =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        ((2 : FieldInstance54.QM31) *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (Native.circlePower idx).re *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (Native.circlePower idx).re - 1))
    (rep : _root_.Equiv PVSim.Causal.Q4 FieldInstance54.QM31)
    (ext : _root_.Equiv PVSim.Causal.E5 FieldInstance54.WideE)
    (foldPoint : Nat → FieldInstance54.WideE × FieldInstance54.WideE)
    (sem : host_semantic.BuiltSemantics H)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize)
    (ch : PVSim.Causal.PublicChallenges7)
    (hmatch : CallSiteChallengesMatch rep ext sem gamma kappa alpha0 alpha1 queries ch) :
    let s := sourceIssued g rep ext Native.queryPoint foldPoint ch
    let c := issuedGuardRecord2 R s sem.alpha sem.z gamma kappa alpha0 alpha1 queries
    { c with node := s.node } = s ∧ ∀ idx < 2 ^ 18, c.node idx = s.node idx := by
  intro s c
  constructor
  · have horder : c.order = s.order :=
      Equiv.ext fun j => (source_issued_order g rep ext Native.queryPoint foldPoint ch j).symm
    have hfirst : c.first = s.first := rfl
    have hinactive : c.inactive = s.inactive := by
      change earlyInactive = g.inactive
      rw [hg_inactive, earlyInactive_eq_template]
    have halpha : c.alpha = s.alpha := funext hmatch.halpha
    have hshift : c.shift = s.shift := by
      change earlyShift = g.shift
      rw [hg_shift, earlyShift_eq_native]
    have hzx : c.zx = s.zx := funext hmatch.hzx
    have hzy : c.zy = s.zy := funext hmatch.hzy
    have hgamma : c.gamma = s.gamma := hmatch.hgamma
    have hkappa : c.kappa = s.kappa := hmatch.hkappa
    have halpha0 : c.alpha0 = s.alpha0 := hmatch.halpha0
    have halpha1 : c.alpha1 = s.alpha1 := hmatch.halpha1
    have hqueries : c.queries = s.queries := funext hmatch.hqueries
    have hcx : c.cx = s.cx := by
      funext q
      change iota (absQM31 (fibrePointOf R.toRevBits queries q).x) =
        (Native.queryPoint (ch.queries.getD q.val 0)).1
      rw [(fibrePointOf_eq_queryPoint R.toPlatform hRevSpec R.toRevBits queries q).1,
        hmatch.hqueries q]
    have hcy : c.cy = s.cy := by
      funext q
      change iota (absQM31 (fibrePointOf R.toRevBits queries q).y) =
        (Native.queryPoint (ch.queries.getD q.val 0)).2
      rw [(fibrePointOf_eq_queryPoint R.toPlatform hRevSpec R.toRevBits queries q).2,
        hmatch.hqueries q]
    exact public_eq_of_fields { c with node := s.node } s
      horder hfirst hinactive halpha hshift hzx hzy rfl
      hgamma hkappa halpha0 halpha1 rfl hqueries hcx hcy rfl rfl rfl rfl rfl rfl
  · intro idx hidx
    change lineNodeWide R.toPlatform idx = g.node idx
    rw [hg_node idx, lineNodeWide_eq_interpolationNode R.toPlatform idx hidx,
      circlePowerPin3_eq_native idx]

private theorem interpolation_node_congr {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (n' : Nat → FieldInstance54.WideE)
    (hnode : ∀ idx < 2 ^ 18, c.node idx = n' idx)
    (hq : ∀ q : Fin 22, c.queries q < 2 ^ 18)
    (family : Fin 2) (d : Nat) (q : Fin 22) :
    PTOP.GuardModel.interpolation c family d q =
      PTOP.GuardModel.interpolation { c with node := n' } family d q := by
  simp only [PTOP.GuardModel.interpolation]
  split_ifs with hf
  · rw [hnode _ (hq q)]
  · have hq4 : 4 * (c.queries q / 4) < 2 ^ 18 := by
      have := hq q; omega
    rw [hnode _ hq4]

/-- All five guards and `NonDegenerate` are invariant under changing `c.node` outside
`[0, 2^18)` whenever all 22 query indices lie in `[0, 2^18)`. -/
theorem guards_congr_node {Ch : Type} (c1 c2 : PTOP.GuardModel.Public Ch)
    (hother : { c1 with node := c2.node } = c2)
    (hnode : ∀ idx < 2 ^ 18, c1.node idx = c2.node idx)
    (hq : ∀ q : Fin 22, c2.queries q < 2 ^ 18) :
    (PTOP.GuardModel.early16 c1 ↔ PTOP.GuardModel.early16 c2) ∧
    (PTOP.GuardModel.earlySearch c1 ↔ PTOP.GuardModel.earlySearch c2) ∧
    (PTOP.GuardModel.traceGuard c1 ↔ PTOP.GuardModel.traceGuard c2) ∧
    (PTOP.GuardModel.guard4Fixed c1 ↔ PTOP.GuardModel.guard4Fixed c2) ∧
    (PTOP.GuardModel.NonDegenerate c1 ↔ PTOP.GuardModel.NonDegenerate c2) := by
  have hq1 : ∀ q : Fin 22, c1.queries q < 2 ^ 18 := by
    intro q
    have hqeq : ({ c1 with node := c2.node } : PTOP.GuardModel.Public Ch).queries q = c2.queries q :=
      congrArg (fun r : PTOP.GuardModel.Public Ch => r.queries q) hother
    have hc1q : c1.queries q = c2.queries q := hqeq
    rw [hc1q]; exact hq q
  rw [← hother]
  cases c1 with
  | mk o f i a sh zx zy emb gam kap a0 a1 n q cx cy lx ly ns w ch et =>
  let r1 : PTOP.GuardModel.Public Ch :=
    ⟨o, f, i, a, sh, zx, zy, emb, gam, kap, a0, a1, n, q, cx, cy, lx, ly, ns, w, ch, et⟩
  let r2 : PTOP.GuardModel.Public Ch :=
    ⟨o, f, i, a, sh, zx, zy, emb, gam, kap, a0, a1, c2.node, q, cx, cy, lx, ly, ns, w, ch, et⟩
  have hinact : ∀ r, PTOP.GuardModel.inactive r1 r = PTOP.GuardModel.inactive r2 r := fun _ => rfl
  have hwt : ∀ kind row, PTOP.GuardModel.weightAt r1 kind row = PTOP.GuardModel.weightAt r2 kind row :=
    fun _ _ => rfl
  have hrwt : ∀ kind r, PTOP.GuardModel.rawWeight r1 kind r = PTOP.GuardModel.rawWeight r2 kind r :=
    fun _ _ => rfl
  have hraw : ∀ r, PTOP.GuardModel.raw r1 r = PTOP.GuardModel.raw r2 r := by
    intro r; funext k; unfold PTOP.GuardModel.raw; dsimp only [r1, r2]; split_ifs <;> rfl
  have hbal : ∀ piv r, PTOP.GuardModel.balancedRaw r1 piv r = PTOP.GuardModel.balancedRaw r2 piv r := by
    intro piv r; unfold PTOP.GuardModel.balancedRaw; simp only [hinact, hraw]
  have hcov : ∀ m hm, PTOP.GuardModel.covered r1 m hm = PTOP.GuardModel.covered r2 m hm := by
    intro m hm; unfold PTOP.GuardModel.covered; simp only [hbal]
  have hsemLin : ∀ lane row round,
      PTOP.GuardModel.semanticLinear r1 lane row round = PTOP.GuardModel.semanticLinear r2 lane row round :=
    fun _ _ _ => rfl
  have hpoly : ∀ lane row round k,
      PTOP.GuardModel.polyCoefficient r1 lane row round k = PTOP.GuardModel.polyCoefficient r2 lane row round k := by
    intro lane row round k; unfold PTOP.GuardModel.polyCoefficient; simp only [hsemLin]
  have hsemPre : ∀ row round,
      PTOP.GuardModel.semanticPrefix r1 row round = PTOP.GuardModel.semanticPrefix r2 row round :=
    fun _ _ => rfl
  have hsem : ∀ lane row,
      PTOP.GuardModel.semantics r1 lane row = PTOP.GuardModel.semantics r2 lane row := by
    intro lane row; funext coord; unfold PTOP.GuardModel.semantics; simp only [hsemPre, hpoly]
  have hbalSem : ∀ lane row,
      PTOP.GuardModel.balancedSemantics r1 lane row = PTOP.GuardModel.balancedSemantics r2 lane row := by
    intro lane row; unfold PTOP.GuardModel.balancedSemantics; simp only [hinact, hsem]
  have hcovCol : PTOP.GuardModel.coverageColumn r1 = PTOP.GuardModel.coverageColumn r2 := by
    funext j coord; unfold PTOP.GuardModel.coverageColumn; simp only [hbalSem, hrwt, hinact]
  have hownK : ∀ row, PTOP.GuardModel.ownK r1 row = PTOP.GuardModel.ownK r2 row := by
    intro row; funext j; unfold PTOP.GuardModel.ownK; simp only [hbal]
  have hgam : r1.gamma = r2.gamma := rfl
  have hkap : r1.kappa = r2.kappa := rfl
  have ha0 : r1.alpha0 = r2.alpha0 := rfl
  have ha1 : r1.alpha1 = r2.alpha1 := rfl
  have hord : r1.order = r2.order := rfl
  have hcomp : ∀ lane row, PTOP.GuardModel.compensated r1 lane row = PTOP.GuardModel.compensated r2 lane row := by
    intro lane row; unfold PTOP.GuardModel.compensated PTOP.GuardModel.compensation PTOP.GuardModel.gammaDet
    funext k; simp only [hgam, hbalSem]
  have hownM : PTOP.GuardModel.ownMatrix r1 = PTOP.GuardModel.ownMatrix r2 := by
    funext j1 j2; unfold PTOP.GuardModel.ownMatrix; simp only [hbal]
  have hres : PTOP.GuardModel.semanticResidual r1 = PTOP.GuardModel.semanticResidual r2 := by
    funext j; unfold PTOP.GuardModel.semanticResidual; simp only [hownM, hbal, hcomp]
  have hallInact : PTOP.LinkModelPivot.allInactive (PTOP.GuardModel.physicalRow 0) r1 =
      PTOP.LinkModelPivot.allInactive (PTOP.GuardModel.physicalRow 0) r2 := rfl
  have hwtF : ∀ kind row, PTOP.GuardModel.weightAtFixed r1 kind row = PTOP.GuardModel.weightAtFixed r2 kind row := by
    intro kind row; unfold PTOP.GuardModel.weightAtFixed; simp only [hallInact, hwt]
  have hpwF : ∀ j, PTOP.GuardModel.publicWeightFixed r1 j = PTOP.GuardModel.publicWeightFixed r2 j := by
    intro j; unfold PTOP.GuardModel.publicWeightFixed; simp only [hkap, hord, hwtF]
  have hfwF : ∀ j, PTOP.GuardModel.foldedWeightFixed r1 j = PTOP.GuardModel.foldedWeightFixed r2 j := by
    intro j; unfold PTOP.GuardModel.foldedWeightFixed; simp only [hpwF, ha0]
  have htcF : ∀ j k, PTOP.GuardModel.tailColumnFixed r1 j k = PTOP.GuardModel.tailColumnFixed r2 j k := by
    intro j k; unfold PTOP.GuardModel.tailColumnFixed; simp only [hord, hwtF, hpwF, hfwF, ha0]
  have hftF : ∀ family ch d,
      PTOP.GuardModel.familyTailFixed r1 family ch d = PTOP.GuardModel.familyTailFixed r2 family ch d := by
    intro family ch d; unfold PTOP.GuardModel.familyTailFixed; funext k; simp only [ha0, ha1, htcF]
  have hi : ∀ family d qi,
      PTOP.GuardModel.interpolation r1 family d qi = PTOP.GuardModel.interpolation r2 family d qi :=
    interpolation_node_congr r1 c2.node hnode hq1
  have him : ∀ family,
      PTOP.GuardModel.interpolationMatrix r1 family = PTOP.GuardModel.interpolationMatrix r2 family := by
    intro family; funext qi d; exact hi family d.val qi
  have hrtF : ∀ family ch d,
      PTOP.GuardModel.reducedTailFixed r1 family ch d = PTOP.GuardModel.reducedTailFixed r2 family ch d := by
    intro family ch d; unfold PTOP.GuardModel.reducedTailFixed
    have hi_fun : PTOP.GuardModel.interpolation r1 family d = PTOP.GuardModel.interpolation r2 family d := by
      funext qi; exact hi family d qi
    have hft_all : PTOP.GuardModel.familyTailFixed r1 family ch = PTOP.GuardModel.familyTailFixed r2 family ch :=
      funext (hftF family ch)
    rw [him family, hi_fun, hft_all]
  have hmatF : PTOP.GuardModel.matricesFixed r1 = PTOP.GuardModel.matricesFixed r2 := by
    have hinact_fun : (PTOP.GuardModel.matricesFixed r1).inactive =
        (PTOP.GuardModel.matricesFixed r2).inactive := by
      funext r; change decide (PTOP.GuardModel.inactive r1 r) = decide (PTOP.GuardModel.inactive r2 r)
      simp only [hinact]
    have hpad_fun : (PTOP.GuardModel.matricesFixed r1).padding =
        (PTOP.GuardModel.matricesFixed r2).padding := by
      funext j; exact hownK _
    have hown_fun : (PTOP.GuardModel.matricesFixed r1).own =
        (PTOP.GuardModel.matricesFixed r2).own := by
      funext _ j; exact hbal 0 _
    have hg27 : (PTOP.GuardModel.matricesFixed r1).gamma27 =
        (PTOP.GuardModel.matricesFixed r2).gamma27 := by
      change PTOP.GuardModel.pair (r1.gamma ^ 27) = PTOP.GuardModel.pair (r2.gamma ^ 27)
      rw [hgam]
    have hg28 : (PTOP.GuardModel.matricesFixed r1).gamma28 =
        (PTOP.GuardModel.matricesFixed r2).gamma28 := by
      change PTOP.GuardModel.pair (r1.gamma ^ 28) = PTOP.GuardModel.pair (r2.gamma ^ 28)
      rw [hgam]
    have hi_fun : (PTOP.GuardModel.matricesFixed r1).interpolation =
        (PTOP.GuardModel.matricesFixed r2).interpolation := by
      funext family d qi; exact hi family d.val qi
    have ht0_fun : (PTOP.GuardModel.matricesFixed r1).tails0 =
        (PTOP.GuardModel.matricesFixed r2).tails0 := by
      dsimp only [PTOP.GuardModel.matricesFixed]
      funext c0 d; exact hrtF 0 c0 (22 + d.val)
    have ht1_fun : (PTOP.GuardModel.matricesFixed r1).tails1 =
        (PTOP.GuardModel.matricesFixed r2).tails1 := by
      dsimp only [PTOP.GuardModel.matricesFixed]
      funext c1 d; exact hrtF 1 c1 (22 + d.val)
    have hres_fun : (PTOP.GuardModel.matricesFixed r1).residuals =
        (PTOP.GuardModel.matricesFixed r2).residuals := by
      dsimp only [PTOP.GuardModel.matricesFixed, PTOP.GuardModel.matrices]
      exact hres
    have heq : ∀ (m1 m2 : PTOP.EndLink.GuardMatrices FieldInstance54.M31 FieldInstance54.QM31 FieldInstance54.WideE),
        m1.inactive = m2.inactive → m1.paddingRows = m2.paddingRows →
        m1.padding = m2.padding → m1.semanticLane = m2.semanticLane →
        m1.own = m2.own → m1.gamma27 = m2.gamma27 → m1.gamma28 = m2.gamma28 →
        m1.residuals = m2.residuals → m1.interpolation = m2.interpolation →
        m1.tails0 = m2.tails0 → m1.tails1 = m2.tails1 → m1 = m2 := by
      intro m1 m2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      cases m1; cases m2
      simp only [PTOP.EndLink.GuardMatrices.mk.injEq] at *
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact heq _ _ hinact_fun rfl hpad_fun rfl hown_fun hg27 hg28 hres_fun hi_fun ht0_fun ht1_fun
  change (PTOP.GuardModel.early16 r1 ↔ PTOP.GuardModel.early16 r2) ∧
    (PTOP.GuardModel.earlySearch r1 ↔ PTOP.GuardModel.earlySearch r2) ∧
    (PTOP.GuardModel.traceGuard r1 ↔ PTOP.GuardModel.traceGuard r2) ∧
    (PTOP.GuardModel.guard4Fixed r1 ↔ PTOP.GuardModel.guard4Fixed r2) ∧
    (PTOP.GuardModel.NonDegenerate r1 ↔ PTOP.GuardModel.NonDegenerate r2)
  refine ⟨?_, ?_, ?_, ?_, Iff.rfl⟩
  · unfold PTOP.GuardModel.early16; rw [hcov]
  · unfold PTOP.GuardModel.earlySearch; rw [hinact, hcovCol]
  · unfold PTOP.GuardModel.traceGuard; rw [hcov]
  · unfold PTOP.GuardModel.guard4Fixed; rw [hmatF]

/-- Emitted five-guard decision theorem directly on `sourceIssued` (no residual
`issuedGuardRecord2` indirection): both emitted call sites decide the exact
`GuardModel` predicates of `sourceIssued g rep ext Native.queryPoint foldPoint ch`,
and `NonDegenerate` matches as well. -/
theorem all_five_guards_decision2_on_sourceIssued {H : Type}
    (R : GuardLibraryRows2) (hRevSpec : StdU32ReverseBits)
    (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (hg_inactive : g.inactive =
      (R0P.copyInactiveRows.image PTOP.GuardModel.physicalRow).erase
        (PTOP.GuardModel.physicalRow 0))
    (hg_shift : g.shift = nativeShiftPin3)
    (hg_node : ∀ idx, g.node idx =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        ((2 : FieldInstance54.QM31) *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (Native.circlePower idx).re *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (Native.circlePower idx).re - 1))
    (rep : _root_.Equiv PVSim.Causal.Q4 FieldInstance54.QM31)
    (ext : _root_.Equiv PVSim.Causal.E5 FieldInstance54.WideE)
    (foldPoint : Nat → FieldInstance54.WideE × FieldInstance54.WideE)
    (inst : aspis_core.digest.Digest32 H)
    (sem : host_semantic.BuiltSemantics H) (hP3 : Package3SemanticInputsCanonical sem)
    (t t1 t2 t3 t4 t5 : transcript.Transcript H)
    (s2 s5 s9 s19 s22 : Slice U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (w : weights.Weights)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize)
    (ch : PVSim.Causal.PublicChallenges7)
    (hgamma : transcript.Transcript.scalar inst t 27#u8 s2 true = ok (gamma, t1))
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hkappa : transcript.Transcript.scalar inst t1 28#u8 s5 false = ok (kappa, t2))
    (hmat : weights.Weights.materialize w kappa = ok (.Ok val1))
    (halpha0 : transcript.Transcript.scalar inst t2 29#u8 s9 false = ok (alpha0, t3))
    (halpha1 : transcript.Transcript.scalar inst t3 30#u8 s19 false = ok (alpha1, t4))
    (hqueries : transcript.Transcript.queries inst t4 31#u8 s22 = ok (.Ok queries, t5))
    (hmatch : CallSiteChallengesMatch rep ext sem gamma kappa alpha0 alpha1 queries ch) :
    let s := sourceIssued g rep ext Native.queryPoint foldPoint ch
    (prover.check_extra_mask_challenges 9#u32 sem.alpha =
      ok (if decide (AspisRefine.CompleteV2Guard.ExtraFullRank
              (iota (absQM31 sem.alpha.val[8]!)) (iota (absQM31 sem.alpha.val[9]!)) ∧
            PTOP.GuardModel.early16 s ∧ PTOP.GuardModel.earlySearch s)
          then core.result.Result.Ok ()
          else core.result.Result.Err r1_wire.Error.ActivePole)) ∧
    (lateGuardsGate w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries =
      ok (if decide (PTOP.GuardModel.traceGuard s ∧ PTOP.GuardModel.guard4Fixed s)
          then core.result.Result.Ok ()
          else core.result.Result.Err verifier.Error.Rejected)) ∧
    (PTOP.GuardModel.NonDegenerate
        (issuedGuardRecord2 R s sem.alpha sem.z gamma kappa alpha0 alpha1 queries) ↔
      PTOP.GuardModel.NonDegenerate s) := by
  intro s
  let c := issuedGuardRecord2 R s sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  have hrec := issuedGuardRecord2_eq_sourceIssued_except_node R hRevSpec g
    hg_inactive hg_shift hg_node rep ext foldPoint sem gamma kappa alpha0 alpha1 queries ch hmatch
  have hqr : QueriesInRange queries :=
    transcript_queries_in_range2 R inst t4 t5 31#u8 s22 queries hqueries
  have hq_lt : ∀ q : Fin 22, s.queries q < 2 ^ 18 := by
    intro q
    change ch.queries.getD q.val 0 < 2 ^ 18
    rw [← hmatch.hqueries q]
    exact hqr q.val q.isLt
  have hcongr := guards_congr_node c s hrec.1 hrec.2 hq_lt
  have hfive := all_five_guards_decision2 R hAny hPair hactive_masks s inst sem hP3
    t t1 t2 t3 t4 t5 s2 s5 s9 s19 s22 gamma kappa alpha0 alpha1 w val1 queries
    hgamma hw_new hkappa hmat halpha0 halpha1 hqueries
  refine ⟨?_, ?_, hcongr.2.2.2.2⟩
  · have hiff : (AspisRefine.CompleteV2Guard.ExtraFullRank
        (iota (absQM31 sem.alpha.val[8]!)) (iota (absQM31 sem.alpha.val[9]!)) ∧
      PTOP.GuardModel.early16 c ∧ PTOP.GuardModel.earlySearch c) ↔
      (AspisRefine.CompleteV2Guard.ExtraFullRank
        (iota (absQM31 sem.alpha.val[8]!)) (iota (absQM31 sem.alpha.val[9]!)) ∧
      PTOP.GuardModel.early16 s ∧ PTOP.GuardModel.earlySearch s) := by
      rw [hcongr.1, hcongr.2.1]
    have h1 := hfive.1
    rw [decide_eq_decide.mpr hiff] at h1
    exact h1
  · have hiff : (PTOP.GuardModel.traceGuard c ∧ PTOP.GuardModel.guard4Fixed c) ↔
      (PTOP.GuardModel.traceGuard s ∧ PTOP.GuardModel.guard4Fixed s) := by
      rw [hcongr.2.2.1, hcongr.2.2.2.1]
    have h2 := hfive.2
    rw [decide_eq_decide.mpr hiff] at h2
    exact h2

#print axioms issuedGuardRecord2_eq_sourceIssued_except_node
#print axioms guards_congr_node
#print axioms all_five_guards_decision2_on_sourceIssued

end PTOP.QuickPin3
end
