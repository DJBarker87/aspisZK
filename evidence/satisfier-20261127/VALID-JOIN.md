Supplier inspection only; no validity compile was spent before deciding the
material cube. The unconditional material decision needs the lead's native
standard-library semantics ruling. The independent validity join is stated
here so that this dependency does not conceal a second unfinished item.

I3.validCov_join49_literal takes these six supplier contracts, in order:
I2.StdRangeInclusiveContains, I2.StdVecReserveContents,
I2.StdArrayMapIdentityM31, I1.StdOptionEqU32,
I3.StdU16TrailingZerosAdopted16Nov, and I1.PlatformWord64.
None is discharged by the existing real-payment composition. The first
three declarations permit alternative function parameters; their model
satisfiability theorems do not establish their default native functions.
The Option equality row is explicitly marked DRAFT in its source. The
trailing-zero row is called ADOPTED but is a definition of a proposition,
not a theorem of that proposition. PlatformWord64 is numBits = 64.
No replacement model function is chosen to satisfy a native contract.

The public shape is already Native.terminal_shape. The length-ten shift
antecedent follows by restricting Native.shift_coordinates to length-ten
points; its body does not need that length antecedent. Field/base/rep/ext,
queryPoint, foldPoint, store, terminal and every coin-replaced call are the
fixed values already used by Payment.real_payment_eighteen. No coverage or
clearance proof is needed as an extra supplier argument: the supplier
retains them in its conclusion's validCov quantifiers.

The genuinely absent source-compilation-to-model binding is this ONE Lean
statement, with names fully qualified. It is stated, not proved or compiled.
The standard-library contracts above would still be required after this
join; this report does not claim a reduction to the join alone.

```lean
def RealPaymentCompilationJoin : Prop :=
  ∃ (payment : I3.Payment32) (compiled : I1.Compilation),
    I3.CompileReturn32 payment compiled ∧
    I3.preOf39 (I3.canonicalEmbedding42 PTOP.Satisfier.base) compiled =
      PTOP.Satisfier.Payment.pre ∧
    I3.indexOf47 compiled = 0 ∧
    I3.modelVariantOf48 payment = R0P.Variant.privateTransfer ∧
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (I3.publicOf32 payment compiled) =
        Aeneas.Std.Result.ok PTOP.Satisfier.Payment.semanticPublic
```

CompileReturn32 requires the successful native compile entry for the actual
payment constructor, on some native witness/context/live snapshot. The
retained binary columns, their hash, and the exported semantic JSON are not
that Lean execution proof. The index/variant equations and equality with the
original pre and semanticPublic are required together. Exporting those
objects or constructing a second array with the same hash is insufficient.

Given the six explicit contracts and this join, the intended application is
I3.validCov_join49_literal at Native.pivot, Native.g, base, Payment.rep, ext,
that payment and compiled, Native.queryPoint, Native.foldPoint,
withCoins50 Payment.call pc.2, Payment.initialStore and Payment.semanticPublic,
with Native.terminal_shape and the restricted Native.shift_coordinates.
Its CompileReturn32 conclusion antecedent is supplied by the join. The
pre/index/variant equalities rewrite the conclusion to the target's data.
The target's ComposeFinalW.validCov and the supplier's Consumer46.validCov
have the same displayed quantifiers; no honest-run validity is substituted.
This is source inspection, not a compiled application. valid remains open.
