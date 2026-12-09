import AspisHonestHelperArithW2
import AspisCompleteV2ArithTerminal

/-! W4, part 1: the semantic sumcheck of the honest trace accepts with the mask-only claim at
EVERY eta and EVERY alpha, from W1-shaped facts (production families and copy balance at the
run's lam, chi) and the W2 helper (column 26 = `withHelper` with a prover padding).

Chain: ArithHelper `lanes_zero` (from `ProductionHolds`, base typing, public base typing) gives
`A_lanes`; W2 gives `A_H1` and `A_H1inactive`; ArithTerminal `semantic_accept_any_eta` concludes.
No pole premise appears here: `OffPole` is consumed earlier, by the copy family inside
`ProductionHolds` (W1).

What this does NOT give, and why `A_semantic` itself is still open:
* The field. `lanes_zero` needs a `PackBasis F` (four elements independent over the base
  subfield), so `K` must be the extension (`WideExact`), with the trace base-typed. W1 and W2 are
  proved over `HonestSpend.M31` with M31 challenges. The lift (`ExactBaseProjection.embed`, a ring
  hom; trace `fun c r => embed (traceOf .. c r)`, public `SpendDataMap.mapPublic embed x`, lam
  and chi in `WideExact`) is not proved: the copy family and the W2 sums are generic in `K` and
  re-apply directly at `WideExact`, but the seven residual families' `Holds` and
  `CopyLinkBalance` must be transported along `embed` (W4 lift, not started).
* The transcript. `EquationEndpoint x rows data` (ArithSemantic `semantic_of_sumcheck`) reads the
  ten round polynomials, the claim and the terminal from transcript rows; identifying them with
  `HonestSemanticSumcheck.polys` at this trace and with the run's challenges is W5.
* The masks. `t` here is the unmasked trace with helper; the relation-free mask cells are W3. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestHelperW2
open R0P R0P.SemSource R0P.Mask R0P.Sumcheck AspisRefine.HonestCopyHelper
open AspisRefine.CompleteV2.Arith

variable {K : Type} [Field K] {F : Subfield K}

theorem baseTyped_withHelper (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hA : BaseTyped F A) : BaseTyped F (withHelper pub lam chi pad A) := by
  intro c hc b
  rw [withHelper_low pub lam chi pad A c b (by omega)]
  exact hA c hc b

/-- The honest semantic sumcheck accepts, for every eta and alpha, on the trace with the Rust
helper column, given the production families and copy balance at the run's lam = pre 0,
chi = pre 1, base typing and a prover padding. -/
theorem semantic_accept_helper (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024) (pub : Public K)
    (A : Trace K) (pre : Fin 14 → K) (eta : K) (alpha : Fin 10 → K) (pad : Fin 1024 → K)
    (hp : ProverPad pad) (hA : BaseTyped F A) (hpub : PublicBase F pub)
    (hprod : ProductionHolds pub (pre 0) (pre 1) (withHelper pub (pre 0) (pre 1) pad A))
    (hbal : CopyLinkBalance pub A) :
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi pub B (withHelper pub (pre 0) (pre 1) pad A) pre eta)
      (maskTotal (maskClaimsR0 B) pi (withHelper pub (pre 0) (pre 1) pad A))
      (HonestSemanticSumcheck.polys B pi pub (withHelper pub (pre 0) (pre 1) pad A) pre eta alpha)
      alpha :=
  semantic_accept_any_eta B pi pub (withHelper pub (pre 0) (pre 1) pad A) pre eta alpha
    (lanes_zero F B pub (pre 0) (pre 1) _ (baseTyped_withHelper pub _ _ pad A hA) hpub hprod)
    (A_H1 pub (pre 0) (pre 1) pad A hp hbal)
    (A_H1inactive pub (pre 0) (pre 1) pad A hp)

/-- The terminal Boolean sum of the honest trace is zero at the run's challenges (the fact the
constructed spend avoided by taking eta = 0). -/
theorem originalTotal_helper (B : PackBasis F) (pub : Public K) (A : Trace K) (pre : Fin 14 → K)
    (pad : Fin 1024 → K) (hp : ProverPad pad) (hA : BaseTyped F A) (hpub : PublicBase F pub)
    (hprod : ProductionHolds pub (pre 0) (pre 1) (withHelper pub (pre 0) (pre 1) pad A))
    (hbal : CopyLinkBalance pub A) :
    originalTotal pub B (withHelper pub (pre 0) (pre 1) pad A) pre = 0 :=
  originalTotal_zero pub B _ pre
    (lanes_zero F B pub (pre 0) (pre 1) _ (baseTyped_withHelper pub _ _ pad A hA) hpub hprod)
    (A_H1 pub (pre 0) (pre 1) pad A hp hbal)
    (A_H1inactive pub (pre 0) (pre 1) pad A hp)

#print axioms baseTyped_withHelper
#print axioms semantic_accept_helper
#print axioms originalTotal_helper
end AspisRefine.HonestHelperW2
