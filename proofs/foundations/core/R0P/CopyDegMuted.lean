import R0P.CopyMuted
import R0P.SemVirtualDeg

/-! Part A (A4) & Obligation 1: degree audit for the muted copy lane and the full
muted terminal in `R0P.SemDegFamilies` / `R0P.SemVirtualDeg`.

Degree breakdown in each sumcheck variable `v_i` (`i : Fin 10`):
- `CopyDeg` accumulators (values and weights): degree ≤ 2
- `copyDenomProd`: 4 factors of degree ≤ 2 → degree ≤ 8
- `copyResidualUnmuted`: degree ≤ 9 (`R0P.SemDegree.vdeg_copyResidualUnmuted`)
- `copyResidualMuted = copyResidual = copyDenomProd * copyResidualUnmuted`: 8 + 9 = 17
- `copyEvaluateWithSelectorsMuted = active * copyResidualMuted`: 1 + 17 = 18 (was 10)
- `eqValue zc v * copyEvaluateWithSelectorsMuted`: 1 + 18 = 19 (was 11), ≤ 27
- Full 29-lane muted terminal (`R0P.SemDegree.vdeg_terminalValue`): degree ≤ 27 (unchanged). -/
set_option autoImplicit false
noncomputable section
namespace R0P.HvzkModel
open R0P R0P.SemDegree R0P.SemSource
variable {K : Type} [Field K]

/-- The four-denominator muting factor has individual degree ≤ 8 in each sumcheck variable. -/
theorem vdeg_copyDenomProd (r : (Fin 10 → K) → CopyRowExtension K) (hr : CopyDeg r) (chi : K) :
    VDeg 10 (fun _ => 8) (fun v => copyDenomProd (r v) chi) :=
  R0P.SemDegree.vdeg_copyDenomProd r hr chi

/-- The muted copy residual has individual degree ≤ 17 (8 from denominators + 9 from `copyResidualUnmuted`). -/
theorem vdeg_copyResidualMuted (r : (Fin 10 → K) → CopyRowExtension K) (hr : CopyDeg r)
    (h : (Fin 10 → K) → K) (hh : VDeg 10 (fun _ => 1) h) (chi : K) :
    VDeg 10 (fun _ => 17) (fun v => copyResidualMuted (r v) (h v) chi) :=
  R0P.SemDegree.vdeg_copyResidual r hr h hh chi

/-- With the active selector (degree 1), the muted copy lane has individual degree ≤ 18. -/
theorem vdeg_copyEvaluateMuted (pub : Public K) (t : Trace K) (lam chi : K) :
    VDeg 10 (fun _ => 18) (fun v =>
      (copyEvaluateWithSelectorsMuted (openingsOf (honestClaims t v)).z (honestClaims t v 0 26)
        (copySelectors (selAt v)) lam chi pub.nextPairIndex pub.variant).1) :=
  R0P.SemDegree.vdeg_copyEvaluate pub t lam chi

/-- With the zero-check `eqValue` (degree 1), the muted copy lane contributes degree ≤ 19. -/
theorem vdeg_eq_copyEvaluateMuted (pub : Public K) (t : Trace K) (lam chi : K) (zc : Fin 10 → K) :
    VDeg 10 (fun _ => 19) (fun v =>
      eqValue zc v *
        (copyEvaluateWithSelectorsMuted (openingsOf (honestClaims t v)).z (honestClaims t v 0 26)
          (copySelectors (selAt v)) lam chi pub.nextPairIndex pub.variant).1) :=
  vdeg_mul (vdeg_eqValue zc) (vdeg_copyEvaluateMuted pub t lam chi)

/-- In particular, the eq-weighted muted copy lane stays within the sumcheck degree bound 27. -/
theorem vdeg_eq_copyEvaluateMuted_le_27 (pub : Public K) (t : Trace K) (lam chi : K)
    (zc : Fin 10 → K) :
    VDeg 10 (fun _ => 27) (fun v =>
      eqValue zc v *
        (copyEvaluateWithSelectorsMuted (openingsOf (honestClaims t v)).z (honestClaims t v 0 26)
          (copySelectors (selAt v)) lam chi pub.nextPairIndex pub.variant).1) :=
  vdeg_mono (vdeg_eq_copyEvaluateMuted pub t lam chi zc) (fun _ => by omega)

/-- The muted copy family fits within the per-lane degree budget 26 of `SemDegFamilies`. -/
theorem ldeg_copyFamilyMuted (pub : Public K) (t : Trace K) (lam chi : K) :
    LDeg (fun _ => 26) (fun v => copyFamilyMuted.residuals pub lam chi
      (openingsOf (honestClaims t v)) (honestClaims t v 0 26) (selAt v)) :=
  R0P.SemDegree.ldeg_copyFamily pub t lam chi

/-- The 29 θ-lanes at `(openings, h1, sel)` (lane 28 is production muted `copyFamily`). -/
abbrev laneAtMuted (pub : Public K) (lam chi : K) {F : Subfield K} (B : PackBasis F)
    (o : Openings K) (h1 : K) (sel : Sel K) : Fin 29 → K :=
  laneAt pub lam chi B o h1 sel

/-- Every one of the 29 lanes with muted copy satisfies individual degree ≤ 26. -/
theorem vdeg_laneAtMuted (pub : Public K) (t : Trace K) (lam chi : K)
    {F : Subfield K} (B : PackBasis F) (i : Fin 29) :
    VDeg 10 (fun _ => 26) (fun v => laneAtMuted pub lam chi B (openingsOf (honestClaims t v))
      (honestClaims t v 0 26) (selAt v) i) :=
  R0P.SemDegree.vdeg_laneAt pub t lam chi B i

/-- Terminal value with lane 28 muted (identical to production `terminalValue`). -/
abbrev terminalValueMuted (pub : Public K) (lam chi θ μ : K) (zc : Fin 10 → K) {F : Subfield K}
    (B : PackBasis F) (y : Fin 3 → Fin 29 → K) (α : Fin 10 → K) : K :=
  terminalValue pub lam chi θ μ zc B y α

/-- The full muted terminal has individual degree ≤ 27 in every sumcheck variable. -/
theorem vdeg_terminalValueMuted (pub : Public K) (t : Trace K) (lam chi θ μ : K)
    (zc : Fin 10 → K) {F : Subfield K} (B : PackBasis F) :
    VDeg 10 (fun _ => 27) (fun v => terminalValueMuted pub lam chi θ μ zc B (honestClaims t v) v) :=
  R0P.SemDegree.vdeg_terminalValue pub t lam chi θ μ zc B

set_option pp.fullNames true in
#print axioms vdeg_copyDenomProd
set_option pp.fullNames true in
#print axioms vdeg_copyResidualMuted
set_option pp.fullNames true in
#print axioms vdeg_copyEvaluateMuted
set_option pp.fullNames true in
#print axioms vdeg_eq_copyEvaluateMuted
set_option pp.fullNames true in
#print axioms vdeg_eq_copyEvaluateMuted_le_27
set_option pp.fullNames true in
#print axioms ldeg_copyFamilyMuted
set_option pp.fullNames true in
#print axioms vdeg_laneAtMuted
set_option pp.fullNames true in
#print axioms vdeg_terminalValueMuted
end R0P.HvzkModel
end
