# Diagnostic dry run — FAIL

Source commit: `49c0432bbb56524949b3946ec35b2cdec7ce020c`. No Lean compilation or host access was performed. The strict stage stops on the disagreement below; `--diagnostic` staged the selected variants only to collect further diagnostics. This order is not an approved build input.

Manifest project modules: 3,120. Staged and hash-verified: 3,120. Stage errors: 0. Ordered: 3120. Cyclic nodes: 0. Direct distinct base imports: 164. Unresolved import occurrences: 0. Host-identifier lines matching `/home/`, `/Users/`, `/private/tmp/`, `hostname`, `host-name`, or `localhost`: 0.

## Manifest versus selection disagreements

- `AspisX1.Funs`: manifest `evidence/aspis-extraction-20261112/x20-disc/host-record/joint-sources/AspisX1/Funs.lean` SHA-256 `7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3`; selection `evidence/node-tag-20261123/x20pack/item29/src/AspisX1/Funs.lean` SHA-256 `8f4741019fe1e02425bfc58b35831f13faec0c88bc4939e2eb55281b9af9b7bc`.

## Unresolved imports

None against the manifest base inventory. Actual BASE_ROOT availability is unverified.

## Host identifier locations

None matched the stated search patterns.

## What phase 2 still needs

Reconcile the disagreement and pin a new source commit before any build. Validate that BASE_ROOT actually contains every direct import below and its transitive package closure; a prefix alone is not proof that an object exists. The manifest base inventory also includes the toolchain and packages (Aeneas, Mathlib, Std, Lean, Init, Batteries, Aesop, Qq, Plausible, ProofWidgets, LeanSearchClient, ImportGraph, Cli); any other package module must be resolved by exact manifest membership, not accepted by prefix.

Prior lane commands use `-j1 -M7000 -DElab.async=false`; the inspected Aeneas emission sets `maxHeartbeats 1000000` and `maxRecDepth 4096` in the source. An additional required command-line emission option has not been established; identify it before attempting the build.

Rough estimate: 469 historical scope intervals in `refine/rebuild-x20/validation.json` total 1,587.46 s, mean 3.385 s. Multiplying that mean by 3,120 gives about 2.93 hours, excluding scheduling, base preparation and axioms audit. This mixed historical sample is not a prediction for this closure; large modules, cache conditions, and failures can dominate.

### Exact direct base imports

- `Aeneas`
- `Aesop`
- `Init.Data.List.Monadic`
- `Init.Data.Nat.Log2`
- `Init.Data.Range.Lemmas`
- `Init.Data.Vector.OfFn`
- `Lean.Elab.Tactic`
- `Lean.Elab.Tactic.Omega`
- `Mathlib.Algebra.BigOperators.Field`
- `Mathlib.Algebra.BigOperators.Fin`
- `Mathlib.Algebra.BigOperators.Group.Finset.Basic`
- `Mathlib.Algebra.BigOperators.Group.List.Basic`
- `Mathlib.Algebra.BigOperators.Intervals`
- `Mathlib.Algebra.BigOperators.Ring.Finset`
- `Mathlib.Algebra.CharP.Algebra`
- `Mathlib.Algebra.CharP.Basic`
- `Mathlib.Algebra.CharP.Defs`
- `Mathlib.Algebra.Field.Basic`
- `Mathlib.Algebra.Field.Defs`
- `Mathlib.Algebra.Field.GeomSum`
- `Mathlib.Algebra.Field.Subfield.Basic`
- `Mathlib.Algebra.Field.ZMod`
- `Mathlib.Algebra.Group.Subgroup.Finite`
- `Mathlib.Algebra.GroupWithZero.Nat`
- `Mathlib.Algebra.GroupWithZero.NeZero`
- `Mathlib.Algebra.MvPolynomial.SchwartzZippel`
- `Mathlib.Algebra.Order.BigOperators.Group.Finset`
- `Mathlib.Algebra.Order.Chebyshev`
- `Mathlib.Algebra.Order.Field.Basic`
- `Mathlib.Algebra.Order.Field.Rat`
- `Mathlib.Algebra.Order.Floor.Semiring`
- `Mathlib.Algebra.Order.Monoid.WithTop`
- `Mathlib.Algebra.Order.Ring.Nat`
- `Mathlib.Algebra.Order.Ring.Star`
- `Mathlib.Algebra.Order.Star.Basic`
- `Mathlib.Algebra.Polynomial.BigOperators`
- `Mathlib.Algebra.Polynomial.Bivariate`
- `Mathlib.Algebra.Polynomial.Coeff`
- `Mathlib.Algebra.Polynomial.Degree.Defs`
- `Mathlib.Algebra.Polynomial.Degree.Domain`
- `Mathlib.Algebra.Polynomial.Degree.Lemmas`
- `Mathlib.Algebra.Polynomial.Degree.Operations`
- `Mathlib.Algebra.Polynomial.Degree.Support`
- `Mathlib.Algebra.Polynomial.Derivative`
- `Mathlib.Algebra.Polynomial.Div`
- `Mathlib.Algebra.Polynomial.Eval.Coeff`
- `Mathlib.Algebra.Polynomial.Eval.Defs`
- `Mathlib.Algebra.Polynomial.Expand`
- `Mathlib.Algebra.Polynomial.FieldDivision`
- `Mathlib.Algebra.Polynomial.Inductions`
- `Mathlib.Algebra.Polynomial.Monomial`
- `Mathlib.Algebra.Polynomial.Reverse`
- `Mathlib.Algebra.Polynomial.RingDivision`
- `Mathlib.Algebra.Polynomial.Roots`
- `Mathlib.Algebra.Polynomial.Splits`
- `Mathlib.Algebra.Polynomial.Taylor`
- `Mathlib.Algebra.QuadraticAlgebra.Basic`
- `Mathlib.Algebra.Ring.Regular`
- `Mathlib.Algebra.Ring.TransferInstance`
- `Mathlib.Algebra.Tropical.Basic`
- `Mathlib.AlgebraicTopology.SimplexCategory.Basic`
- `Mathlib.Analysis.SpecialFunctions.Sqrt`
- `Mathlib.Combinatorics.Colex`
- `Mathlib.Combinatorics.Pigeonhole`
- `Mathlib.Data.ENNReal.Inv`
- `Mathlib.Data.ENat.Basic`
- `Mathlib.Data.ENat.Defs`
- `Mathlib.Data.Fin.Basic`
- `Mathlib.Data.Fin.Tuple.Finset`
- `Mathlib.Data.Fin.VecNotation`
- `Mathlib.Data.Finset.Basic`
- `Mathlib.Data.Finset.Card`
- `Mathlib.Data.Finset.Image`
- `Mathlib.Data.Finset.Powerset`
- `Mathlib.Data.Finset.Prod`
- `Mathlib.Data.Finset.Sort`
- `Mathlib.Data.Finsupp.Basic`
- `Mathlib.Data.Fintype.BigOperators`
- `Mathlib.Data.Fintype.Card`
- `Mathlib.Data.Fintype.CardEmbedding`
- `Mathlib.Data.Fintype.EquivFin`
- `Mathlib.Data.Fintype.Fin`
- `Mathlib.Data.Fintype.Option`
- `Mathlib.Data.Fintype.Pi`
- `Mathlib.Data.Fintype.Prod`
- `Mathlib.Data.Fintype.Sigma`
- `Mathlib.Data.Int.ModEq`
- `Mathlib.Data.List.Basic`
- `Mathlib.Data.List.Chain`
- `Mathlib.Data.List.Dedup`
- `Mathlib.Data.List.Enum`
- `Mathlib.Data.List.GetD`
- `Mathlib.Data.List.Infix`
- `Mathlib.Data.List.OfFn`
- `Mathlib.Data.List.Perm.Basic`
- `Mathlib.Data.List.Range`
- `Mathlib.Data.List.Sort`
- `Mathlib.Data.List.TakeDrop`
- `Mathlib.Data.NNReal.Basic`
- `Mathlib.Data.NNReal.Defs`
- `Mathlib.Data.Nat.Basic`
- `Mathlib.Data.Nat.BinaryRec`
- `Mathlib.Data.Nat.BitIndices`
- `Mathlib.Data.Nat.Bitwise`
- `Mathlib.Data.Nat.Cast.Order.Field`
- `Mathlib.Data.Nat.Choose.Basic`
- `Mathlib.Data.Nat.Digits.Defs`
- `Mathlib.Data.Nat.GCD.Basic`
- `Mathlib.Data.Nat.Init`
- `Mathlib.Data.Nat.Log`
- `Mathlib.Data.Option.Basic`
- `Mathlib.Data.Rat.Cast.Defs`
- `Mathlib.Data.Rat.Defs`
- `Mathlib.Data.Rat.Floor`
- `Mathlib.Data.Real.Basic`
- `Mathlib.Data.ZMod.Basic`
- `Mathlib.FieldTheory.Finite.Basic`
- `Mathlib.FieldTheory.Finite.GaloisField`
- `Mathlib.FieldTheory.Separable`
- `Mathlib.GroupTheory.Coset.Card`
- `Mathlib.GroupTheory.OrderOfElement`
- `Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic`
- `Mathlib.LinearAlgebra.Lagrange`
- `Mathlib.LinearAlgebra.Matrix.Block`
- `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`
- `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`
- `Mathlib.LinearAlgebra.Pi`
- `Mathlib.Logic.Equiv.Basic`
- `Mathlib.Logic.Equiv.Fin.Basic`
- `Mathlib.Logic.Equiv.Fintype`
- `Mathlib.NumberTheory.LegendreSymbol.Basic`
- `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic`
- `Mathlib.NumberTheory.LucasLehmer`
- `Mathlib.Order.Interval.Finset.Fin`
- `Mathlib.Order.Interval.Finset.Nat`
- `Mathlib.Order.Lattice.Nat`
- `Mathlib.RingTheory.AdicCompletion.Completeness`
- `Mathlib.RingTheory.AdjoinRoot`
- `Mathlib.RingTheory.Henselian`
- `Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous`
- `Mathlib.RingTheory.Polynomial.Basic`
- `Mathlib.RingTheory.Polynomial.Chebyshev`
- `Mathlib.RingTheory.Polynomial.GaussLemma`
- `Mathlib.RingTheory.Polynomial.IntegralNormalization`
- `Mathlib.RingTheory.Polynomial.Resultant.Basic`
- `Mathlib.RingTheory.Polynomial.UniqueFactorization`
- `Mathlib.RingTheory.PowerSeries.Basic`
- `Mathlib.RingTheory.PowerSeries.Inverse`
- `Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots`
- `Mathlib.SetTheory.Cardinal.Finite`
- `Mathlib.Tactic`
- `Mathlib.Tactic.Cases`
- `Mathlib.Tactic.FieldSimp`
- `Mathlib.Tactic.FinCases`
- `Mathlib.Tactic.Group`
- `Mathlib.Tactic.IntervalCases`
- `Mathlib.Tactic.Linarith`
- `Mathlib.Tactic.LinearCombination`
- `Mathlib.Tactic.NormNum`
- `Mathlib.Tactic.NormNum.Prime`
- `Mathlib.Tactic.Positivity`
- `Mathlib.Tactic.Push`
- `Mathlib.Tactic.Ring`
- `Std`

## Landing review

The local landing review of commit `6a98ca49635` against `origin/future-version`
exited 0. It reported no added Lean files, no personal identifiers, and no
changes outside the permitted refine directories. This review does not validate
the blocked build procedure.
