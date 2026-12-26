# COUPLE12: funds12 headlines restored in the unified (balanced) environment

## What was proved

Unify10 compiles `compose.Live` against the balanced simulator (`Wire.interact12`, which calls
`Online.simulate12`, whose retry guard is `StrictRank.check12`).  `funds12/VariableRedirect` still
used the privacy-coupled transport `Close_interact_coupled` over the unbalanced `Wire.interact`
(guard `StrictRank.check`), so `funds12.ComposedSoundness` and `funds12.Step3Discharge` and the
funds12 headlines were outside the unified cone.  We ported the transport.

`interact12` does not factor as `interact` composed with a balancing map: `check12` accepts every
pool that `check` accepts (`inclusion12`) but also some pools `check` rejects (`rank12` is weaker
than the rank equality of `check`), so `simulate12` and `simulate` are different laws.  The
unified cone does contain `runningPrivacy` over `interact12` (`B12RunningPrivacy`), which `funds12`
already used for the privacy step; what was missing was the step from `interact12` to the
simulator world `simWorldLaw` that the extraction argument runs in.

All declarations of the coupling argument use the simulator core law `simCoreLaw` only as an opaque
`PMF SimCore` that is bound over (`Close.bind_right (simCoreLaw e)`, `yes_bind_le (simCoreLaw e)`).
`gen_simoracle12.py` therefore copies the pinned declarations verbatim and applies one fixed
renaming (`simCoreLaw` to `simCoreLaw12`, retry on `check12`; `Wire.interact` to `Wire.interact12`;
`simulate` to `simulate12`; `coupledInteract`, `simStepLaw`, `simTapeLaw`, `simWorldLaw` to their
`12` forms).  No proof was rewritten; `SimOracle12.lean` is that generator's output
(`check.sh` regenerates and `cmp`s it).

New declarations (`couple12/SimOracle12.lean`, `couple12/World12.lean`), all with axioms
`[propext, Classical.choice, Quot.sound]`:

* `V2.SimSound3.simCoreLaw12 e : PMF SimCore`, the retry on `StrictRank.check12`;
  `generate12_eq_map_simCore12`, `simulate12_eq_bind_simCore12`.
* `V2.SimSound3.Close_interact12_coupled`: for `e : Fin orderF ≃ F`, `family : I → PublicPayment`,
  `t : Client I V n r`, `tr_pure tr_ask : Exchange.Trace`, `P_tx : Store`, `qs : List I`,
  `txParents : List Digest`, `DisjointDom (traceStore tr_pure) P_tx`, `TxOnly family P_tx qs
  txParents`:
  `Close ((Wire.interact12 e family (record t tr_ask qs) (combineStore (traceStore tr_pure) P_tx)).map
  projectView) ((coupledInteract12 e family t tr_pure P_tx tr_ask qs txParents).map fun st =>
  (st.tr_ask, st.qs)) (1124 * n * (tr_pure.length + r + 1124 * n) / radix)`.
  Same statement and loss as `Close_interact_coupled`; only `interact`, `coupledInteract` changed.
* `prob_txDigestHit12_le`: `yes ((coupledInteract12 e family t [] start [] [] []).map fun st =>
  decide (TxDigestHit st)) ≤ 245 * n * (r + 1124 * n) / radix` (same bound).
* `coupledInteract12_eq_simTape_exec`: `coupledInteract12 e family t [] start [] [] [] =
  (simTapeLaw12 e n).bind fun ω => (uniformOfFintype (Words (r + 1124 * n))).map fun w =>
  (execSim e family t ω (r + 1124 * n) le_rfl w [] start [] [] []).toSimState`.
* `V2.SimSound3.simWorldLaw12` and `V2Model.Live.missingMass12`:
  `mass (simWorldLaw12 e₀ n Q) (missing family client) ≤ oracleCost (Q + 1124 * n)`.
  `execSim`, `Live.sim`, `seen`, `missing`, `batchOK`, `allBatches`, `algorithm`, `allSlots`,
  `SimTraceInv` are quantified over arbitrary tapes and do not mention the core law, so they are
  reused unchanged.

## Changes to `funds12` (before and after)

`VariableRedirect.lean` and `ComposedSoundness.lean` start from the unify10 seed-aware versions
(commit b30b76dd93b: `overheadPriv = overheadSim + seedCollisionLoss`, the `C.marginal` step as a
`Close` at `seedCollisionLoss`, B6 privacy conjunct `privacyLimitWithSeed`).  Unify10 then removed
the funds12 modules from the cone and reverted these two files to the pre-seed text; we restore
the seed-aware text and apply the renaming `Wire.interact` to `Wire.interact12`,
`Close_interact_coupled` to `Close_interact12_coupled`, `coupledInteract` to `coupledInteract12`,
`coupledInteract_eq_simTape_exec` to its `12` form, `prob_txDigestHit_le` to `prob_txDigestHit12_le`,
`Live.missingMass` to `Live.missingMass12`, `simWorldLaw` to `simWorldLaw12`, plus `import
couple12.World12`.  Nothing else in the two files changed.  `CpiContext`, `CanonicalOffer`,
`Step3Discharge`, `Isolation` are unchanged.

| Item | Before (unify10 HEAD, outside cone) | After |
|---|---|---|
| `simulate_view_of_privacyLimit`, hypothesis | `Close realDist (Wire.interact e family (record client [] []) start) privacyLimit` | same with `Wire.interact12` |
| world law in `wireAccounted`, `within`, `pre`, `cr` applications | `simWorldLaw v2EquivF_comp Npriv Qpriv` | `simWorldLaw12 v2EquivF_comp Npriv Qpriv` |
| `overheadPriv` | `overheadSim + seedCollisionLoss` if seed version, else `overheadSim` | `overheadSim + seedCollisionLoss` (value unchanged from b30b76dd93b) |
| B6 / B6_level `privacy` conjunct | `Close E.observed E.simulated privacyLimit` with `620900/10^45 < privacyLimit < 620901/10^45 < dy 130` (HEAD) | `Close E.observed E.simulated privacyLimitWithSeed`, `620900/10^45 < privacyLimitWithSeed < 620902/10^45`, `privacyLimitWithSeed < dy 130` |

Premise changes: the external work premise `wireAccounted d build meter U` is
`meter d (simWorldLaw12 ..) (wireAlgorithm build) (fun p sw => U + wireBatchSteps build p sw)`; its
law argument is now the balanced simulator world.  `Meter` is an abstract predicate, so this is a
different premise (the extractor's cost judgment is about the world sampled by the balanced
simulator), not a weaker one.  `OwnerNfPre meter` and `NullifierCR meter` quantify over every law
`μ`, so they are unchanged.  No other premise, quantifier or conclusion changed; the redirect
bound is the same expression (`overheadPriv + openingBound ..`), with the same constants.

Headline theorems (`V2.Funds12.`): `v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`,
`v2_theoremB6_pin5`, `v2_theoremB6_pin5_level`, with `variable_redirectOn_le`,
`variable_redirectOn_level_le`.

## Validation that ran

Fresh object directory layered on the unify10 shared object directory through `LEAN_PATH`
(read-only; our two upstream objects `funds12.CanonicalOffer`, `funds12.CpiContext` are symlinked
because a module root resolves to the first search-path directory that holds it), one capped scope
per job (`MemoryHigh=6G MemoryMax=8G MemorySwapMax=0`, `-j1`), against unify10 objects as of
23 Dec 2026 (the unify10 build was still compiling `compose6` while we ran; we imported only
finished objects).  Per target, see `couple12/runs.tsv`: `SimOracle12` 6.5 s, `World12` 2.0 s,
`VariableRedirect` 10.5 s, `ComposedSoundness` 2.3 s, `Step3Discharge` 7.5 s, `Isolation` 7.2 s, all
exit 0, peak RSS about 4.7 to 5.2 GB (of which almost all is mapped `.olean` files), swap 0.
No `sorry`.  This is a focused compile against cached objects; it is not a coherent replay of the
unified cone, and the cone driver `clientproof10/cone_build10.py` still excludes
`funds12.ComposedSoundness` and `funds12.Step3Discharge` (it is unify10's file; the line to restore
is the target list entry it commented out, and `couple12` must be added to its module set).

Axioms (`couple12/axioms.txt`, `couple12/evidence/Audit12.log`): the same 74-element set for
`v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, `v2_theoremB6_pin5_level`,
`variable_redirectOn_le`, `variable_redirectOn_level_le`, and for unify10's funds11 headlines
`v2_theoremA5_pin5`, `v2_theoremB6_pin5`, `v2_theoremB6_pin5_of_opening`: the three logical axioms
plus the opaque Rust-extern constants of the pinned translation.  Nothing is added over the funds11
list.  `Close_interact12_coupled` uses only `[propext, Classical.choice, Quot.sound]`.

Update (AUDITFIX F12): the driver `clientproof10/cone_build10.py` in this tree lists `funds12.ComposedSoundness`, `funds12.Step3Discharge` and `funds12.Isolation` as targets and `couple12` among the repository lineage directories, so the exclusion described in the paragraph above no longer applies; the coherent replay is still outstanding.

## Open obligations

* The funds12 headlines are checked against the unify10 objects, not in a rebuilt unified cone
  that includes `couple12` and `funds12.{VariableRedirect,ComposedSoundness,Step3Discharge}` as
  targets; adding them to `cone_build10.py` and one final replay is the remaining integration step.
* Overall security above 128 bits is not claimed here; this change is a source-level port of a
  transport theorem and does not alter any bound.

Sources of the validated build: commit 188b3cf4f74f593f76cded7783aec0691bedfbe1 (base 07f6da40625).
