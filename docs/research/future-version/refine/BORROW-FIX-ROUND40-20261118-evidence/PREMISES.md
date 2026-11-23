# Round 40 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.
Classes: ADOPTED row (adopted by the owner, quoted by name); PROJECTION (a stated consequence of an
adopted row); CANDIDATE (not adopted); OCCURRENCE (source-supplied occurrence, as in
`AtSuccessfulSites26`); OBS (observation of an emitted or SDK function at the tuple's own arguments);
DOMAIN (a condition on the tuple's data, with its satisfiability noted); DERIVED (proved from the
others in this round).

## `Antecedent40` (genesis: AspisGenesisSysLink40.lean:122; rollover: AspisRolloverLink40.lean:125)

| Conjunct | Class |
|---|---|
| `Antecedent26 .genesis ...` (resp. `.rollover`) | unchanged: ADOPTED rows (`Fixed10`, `EntryData`, `EntryLamports`, `EntryOwner`, `poolAccountInfoClone`, borrow, copy and amount rows), `ModeEntry26` (entry-image guards), OCCURRENCE `AtSuccessfulSites26`, the emitted handler success |
| `pool ≠ system` | DOMAIN |
| the page is System-owned at the entry state (`PageSystemOwned38`, resp. `PageSystemOwned30`) | DOMAIN (guard of the helper path) |
| `HelperLink40` | CANDIDATE, identification 4(c) of the join statement, now on the canonical decomposition (not an adopted row) |
| `LastSystemCopyRow40` | PROJECTION of the adopted copy-out row (`copyOneStateAt`) at the occurrence's own seeds and index, now on the canonical decomposition |

Statements `deposit_layer1_40_genesis`, `deposit_layer1_40_rollover` also take: `poolSystemTokenDistinct`
(ADOPTED), `systemMetas33` (PROJECTION of the adopted `SdkInstructionBuilders` row), `CpiFrames26 root`
(ADOPTED unpassed-account clause at each child call), `SystemBodies26 system root` (CANDIDATE row S, not adopted).
`antecedentB40_of40` derives `token ≠ system` (DERIVED, from `poolSystemTokenDistinct` and the System and Token
id equations inside `Antecedent26`); it is a conjunct of the internal `AntecedentB40`, not of `Antecedent40`.

## Canonical decomposition (AspisCanonDecomp40.lean)

`body_unique40`: premises `Body26 sys tok rest = Body26 sys' tok' rest'`, `CanonicalSplit40 system sys tok`,
`CanonicalSplit40 system sys' tok'`; conclusion `sys = sys' ∧ tok = tok' ∧ rest = rest'`. No row.
`canonical_of_shape40`: `PrefixShape26 ... .CreateOrAllocateSystemOwned sys` and `¬ IsSystemCall40 system tok`
give `CanonicalSplit40 system sys tok`. `notSystem_call40`: `program ≠ system` and
`ix.program_id = program` give `¬ IsSystemCall40 system (.call ix ...)`.

## Witnesses (`genesis_system_witness40t`, `40a`, `40c`; `rollover_system_witness40rt`, `40ra`, `40rc`)

| Hypothesis | Class |
|---|---|
| `fixed : Fixed10`, `keyReturnTotality`, `chunks` (`poolChunksM31_12`), `separation` (`poolAccountsAt28`/`30`), `systemTokenRow` | ADOPTED |
| `transferRow` (`poolTransfer`), `allocateRow` (`poolAllocate`), `assignRow` (`poolAssign`), `builderRow` (`poolCreateAccount`, create branch) | ADOPTED (builder addresses the System program) |
| `boundRow` (`systemMetas33`), `existRow` (`systemMetasExist33`) | PROJECTIONS of the adopted builder row (bound and existence of the metas) |
| `bT`, `bA`, `bG` (resp. `builderEq` on the create branch): the emitted builder results at the tuple's own arguments | OBS |
| `distinct`, `tokenKey`, `systemKey`, `nonzeroKeys`, `nonzeroBindings`, `programsDifferent`, `poolNotSystem` | DOMAIN (key table; the round 28/30/38 conditions) |
| `pageLamports : lamports (page).lamports = L`, `nonzero : L ≠ 0`, `below` (transfer branch) or `enough` (allocate branch), `lamEq` | DOMAIN: the pre-funded balance; `numeric_domains_satisfiable40` exhibits values; `transfer_balance40`: `lam = L + deficit` on the transfer branch |
| `zeroLamports` (create branch) | DOMAIN, as round 33/38 |
| the observation list `Obs40` / `Obs40R` (`Obs38`, `Obs30` on the create branch) | OBS at the tuple's own arguments; made only in the antecedent of the implication |

`pageLamports` and `lamEq` are not used by the proofs; they make the observation list satisfiable
(`ObsCreateT39`/`ObsCreateA39` and `Obs40` state the page's lamports twice: once as `L`, once as the table value).

## Leg lemmas (`stepsGood_T40`, `stepsGood_A40`, `legfT40`, `legfA40`, `legfT40r`, `legfA40r`)

Premises: the three (two) builder equations (OBS), the adopted builder rows (ADOPTED), `systemMetas33` and
`systemMetasExist33` (PROJECTIONS), `system_program.id = .ok system` (OBS). The states after each call are
definitions (`tState40`, `aState40`, `gState40`): the transfer debits the payer by the deficit and credits the
page to `lam`; `allocate` replaces the page data by 8256 zero bytes; `assign` yields `CreatedPage30 pool lam`.
They satisfy candidate row S by construction (`StepGood39`, frame clause); they are model choices of the
witness, not a claim about the System program beyond row S.
