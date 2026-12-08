import CompilerRowInactive26e
import Lean
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_prover.state_only_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Copy summand at every Boolean row, final form of the copy branch.  Adopted rows: `StdVecTryReserveExactContents`,
sort_unstable, dedup, trailing_zeros (all 16 November adopted).  Named exclusion: allocation failure.
Per-execution antecedents: `hcomp` (the compilation succeeded), `hhelper`, `hag`, `hz`, `hph`, the padding-step
wiring `hs4 hap hh1 hsem`, and the variant wiring `hsp`, `hsame` (the compiler's public statement and the
terminal's semantic public statement agree on the recipient commitment's presence, i.e. come from the same typed
public statement).  Not derived: those wirings, `hs`/`hl` (BankShape, I1 canonical compilation), canonical
`lambda`, `chi`. -/
theorem copy_summand_zero_final26 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents) (sortRow : StdSortUnstableU16Adopted16Nov)
    (dedupRow : StdVecDedupU16Adopted16Nov) (trailing : StdU16TrailingZerosAdopted16Nov)
    input out rec chg pub anchor snapshot (c : I1.Compilation)
    (hcomp : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (sp : SemanticPublic)
    (hsp : (∃ p t, private_public p t = ok sp) ∨ (∃ p t, withdrawal_public p t = ok sp))
    (hsame : core.option.Option.is_some pub.recipient_commitment = core.option.Option.is_some sp.recipient)
    (append : U64) (lambda chi : aspis_core.field.QM31)
    (hs : I1.BankShape c.trace.stable.c1) (hl : I1.BankShape c.trace.late)
    (hlam : CanonQM31 lambda) (hc : CanonQM31 chi) (helper : alloc.vec.Vec aspis_core.field.QM31)
    (hhelper : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      c.trace append lambda chi = ok (.Ok helper))
    (columns : QColumns) (hag : CopyColumnsAgree26 columns c)
    (s4 padding s6 : Slice aspis_core.field.QM31) (hs4 : s4.val = helper.val)
    (hap : apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 padding = ok (core.result.Result.Ok (), s6))
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize) (hh1 : h1.val = s6.val)
    (hsem : host_semantic.semantic_columns c1 h1 g d = ok columns)
    (point z : Nat → Polynomial QM31Exact) (ph : Polynomial QM31Exact) (x : QM31Exact)
    (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2^(9-i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hph : ph = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 26) :
    (copyOraclePolynomial lambda (absQM31 chi) (pointHighPolynomial point) (pointLowPolynomial point) z ph
      append (copyVariantModel sp.variant)).eval x = 0 :=
  copy_summand_zero_all26 platform contents sortRow dedupRow trailing c append lambda chi hs hl hlam hc helper hhelper
    (copyVariantModel sp.variant) (hvar26 input out rec chg pub anchor snapshot c hcomp sp hsp hsame) columns hag
    s4 padding s6 hs4 hap c1 h1 g d hh1 hsem point z ph x r0 hr0 hp hz hph

open Lean Elab Command in
/-- Fails if the named declaration's type mentions the rejected row. -/
elab "#no_rows72b " ids:ident* : command => do
  for id in ids do
    let n := id.getId
    let env ← getEnv
    let some ci := env.find? n | throwError "unknown {n}"
    if (ci.type.find? fun e => e.isConstOf `I2.StdVecTryReserveExactRows72Success).isSome then
      throwError "{n} mentions StdVecTryReserveExactRows72Success"
    logInfo m!"{n}: no StdVecTryReserveExactRows72Success in the statement"
#no_rows72b I3.copy_summand_zero_final26 I3.copy_summand_zero_all26 I3.hcolhelp_endpoint26 I3.h1_padding_active26 I3.copy_active_rows_cover26 I3.hvar26 I3.active_zero_of_not_endpoint26

#print axioms copy_active_rows_cover26
#print axioms h1_padding_active26
#print axioms copy_helper_canon26
#print axioms hcolhelp_endpoint26
#print axioms active_zero_of_not_endpoint26
#print axioms hvar26
#print axioms copy_summand_zero_all26
#print axioms copy_summand_zero_final26
end I3
