Code bindings recorded; no declarations renamed. Composition record, target not established.

# Same names, different claims (F2; bz-rows, 2 December 2026)

The common full names are `PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps` and `PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100`. Their source module/import environment determines the binding. Matching the name or axiom list does not transfer a conclusion between them.

The tables below give the exact source theorem headers, including every local binder and the complete conclusion, side by side. Proofs are omitted. The left binding is the carry's OneSpend form at job-start commit c52c7aa84e6; the right is the published Sat form at immutable MAIN 42a8e723157. In both final_eps files the surrounding namespace is `PTOP.AspisPrivacyCertificate62`, with `variable (pivot : Fin 10 → Bool)` generalized into the theorem. Both use the same local notation below (and the opens/instances in the cited source files):

```lean
local infix:25 " ≃ₑ " => _root_.Equiv
local notation "R52e" => canonicalRep22 base words tower
local notation "L52e" => layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)
local notation "T52e" => I52 pivot g base L52e words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
```

## Final comparison statements

OneSpendFinalEpsS5 takes `epsChk` and a per-PC/per-attempt checked-cut mass bound `hChk`; its conclusion retains `8*epsChk`. SatEpsFinal instead takes six clear-validity premises and two allocation-totality premises, constructs checked-cut mass zero in its proof, and takes nonnegative `epsPole`, which may therefore be zero. These are different hypotheses and claims. The common `degree`, `valid`, protocol/shape/geometry, public guard, and wallet-product premises remain explicit in both. Neither theorem alone supplies a public-only simulator: that additionally uses the V1 chain.

<table>
<thead><tr><th>OneSpendFinalEpsS5 — symbolic self-check charge</th><th>SatEpsFinal — clear cut zero, pole allowance</th></tr></thead>
<tbody><tr><td><pre>theorem privacy_one_spend_final_eps {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52e is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (Code : Finset (Fin 10 → Bool)) (hfacts : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810)
    (store : Store) (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10))
    (instance_added : s = T52e)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    -- (I) input validity of the public input
    (guard : sourcePublicCheck publicInput = true)
    -- (X) public-record transcriptions of g
    (w26 : ∀ x, g.w 26 x = 0)
    -- (X) the base-valued trace (witness) columns
    (hpre : pre ∈ typedColumns base)
    -- (X) fixed-domain statements (linking lane), stage-free
    (geometry : GeoPoint52 g base queryPoint) (chart : ChartPoint52 domain queryPoint)
    -- (X) prover-correctness statements
    (degree : ∀ pc : (↥(AD57 s store) → State) × PC50, ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store c))
    (valid : ∀ pc : (↥(AD57 s store) → State) × PC50, PTOP.ComposeFinalW.validCov pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store)
      (CovPrefix37 (withCoins50 s pc.2) store) (fun tc =&gt; ¬ poleTC45 (withCoins50 s pc.2) store R52e pre index variant tc)
      (W42 pivot g R52e ext pre index variant queryPoint foldPoint (withCoins50 s pc.2) store))
    (epsChk : ℚ)
    (hChk : ∀ pc : (↥(AD57 s store) → State) × PC50, ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 (withCoins50 s pc.2) store) (JIndex33 (guarded33 (withCoins50 s pc.2) store) → State)
        (TRIndex33 (guarded33 (withCoins50 s pc.2) store) → State) → ℚ) (fun x =&gt; CheckedCut45 (withCoins50 s pc.2) store (fun _ =&gt; pc.1 (anchor57 s store)) j.val x) ≤ epsChk)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)

    -- ADDED wallet key-generation premise, retained explicitly.
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
 :
    |mass (weightK51 (A := ↥(AD57 s store)) (B := State) (N := 28423216) mu)
      (fun v =&gt; nativeG063 s store publish0 d v = true) -
      ∑ pc : (↥(AD57 s store) → State) × PC50,
        (uniform pc.1 * mu pc.2) * ((fun pc : (↥(AD57 s store) → State) × PC50 =&gt; baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s pc publish0
        (fun o =&gt; PrivacyGame.Chain.G4 (detFinite62 s store publish0) d (pc.1, encodeObs62 s store publish0 o) = true))) pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190</pre></td><td><pre>theorem privacy_one_spend_final_eps {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52e is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (Code : Finset (Fin 10 → Bool)) (hfacts : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810)
    (store : Store) (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10))
    (instance_added : s = T52e)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    -- (I) input validity of the public input
    (guard : sourcePublicCheck publicInput = true)
    -- (X) public-record transcriptions of g
    (w26 : ∀ x, g.w 26 x = 0)
    -- (X) the base-valued trace (witness) columns
    (hpre : pre ∈ typedColumns base)
    -- (X) fixed-domain statements (linking lane), stage-free
    (geometry : GeoPoint52 g base queryPoint) (chart : ChartPoint52 domain queryPoint)
    -- (X) prover-correctness statements
    (degree : ∀ pc : (↥(AD57 s store) → State) × PC50, ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store c))
    (valid : ∀ pc : (↥(AD57 s store) → State) × PC50, PTOP.ComposeFinalW.validCov pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store)
      (CovPrefix37 (withCoins50 s pc.2) store) (fun tc =&gt; ¬ poleTC45 (withCoins50 s pc.2) store R52e pre index variant tc)
      (W42 pivot g R52e ext pre index variant queryPoint foldPoint (withCoins50 s pc.2) store))
    (nodes_distinct_added : Function.Injective g.nodes)
    (helper_balance_added : ∀ lambda chi, helperClear23 pre index variant lambda chi →
    ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0)
    (material_degree_added : ∀ (mat : Material4) alpha,
    Degree27 10 alpha (oracle23 g (canonicalRep22 base words tower) terminal
      (arithmeticColumns23 pivot g base L52e words tower (canonicalRep22 base words tower)
        pre index variant (restrictMaterial21 mat))))
    (material_cube_clear_added : ∀ mat : Material4,
    let z := arithmeticColumns23 pivot g base L52e words tower (canonicalRep22 base words tower)
      pre index variant (restrictMaterial21 mat)
    helperClear23 pre index variant (canonicalRep22 base words tower z.2.lambda)
      (canonicalRep22 base words tower z.2.chi) →
    row14 g.w (LateRowsPivot.extraCoefficients g.order g.first) z.1 =
      cube 10 (oracle23 g (canonicalRep22 base words tower) terminal z))
    (padding_support_added : ∀ (ready : Ready21) i,
    (padding23 pivot g base L52e words tower (canonicalRep22 base words tower) ready).active i = true →
    canonicalRep22 base words tower
      ((padding23 pivot g base L52e words tower (canonicalRep22 base words tower) ready).values i) = 0)
    (padding_total_added : ∀ ready : Ready21,
    (∑ i, canonicalRep22 base words tower
      ((padding23 pivot g base L52e words tower (canonicalRep22 base words tower) ready).values i)) = 0)
    (weights_total : ∀ m k, allocateWeights m k = true)
    (evaluation_total : ∀ q, allocateEvaluation q = true)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)

    -- ADDED wallet key-generation premise, retained explicitly.
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    -- ADDED pole charge, any nonnegative rational; the checked-cut mass is proved zero below
    (epsPole : ℚ) (hEps : 0 ≤ epsPole)
 :
    |mass (weightK51 (A := ↥(AD57 s store)) (B := State) (N := 28427056) mu)
      (fun v =&gt; nativeG063 s store publish0 d v = true) -
      ∑ pc : (↥(AD57 s store) → State) × PC50,
        (uniform pc.1 * mu pc.2) * ((fun pc : (↥(AD57 s store) → State) × PC50 =&gt; baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s pc publish0
        (fun o =&gt; PrivacyGame.Chain.G4 (detFinite62 s store publish0) d (pc.1, encodeObs62 s store publish0 o) = true))) pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190</pre></td></tr></tbody>
</table>

- OneSpendFinalEpsS5 — symbolic self-check charge: `c52c7aa84e68e2ed183f66b96e54f16b7e43a462:evidence/v2carry-20261127/lean/OneSpendFinalEpsS5.lean:68`; source SHA-256 `e8aea464a7fe9e339e2740398935e63f24130ce2aae5831724b1340d86d8313c`.
- SatEpsFinal — clear cut zero, pole allowance: `42a8e723157e11185766b18060aeef06c79d5bb6:evidence/satisfier-20261127/lean/SatEpsFinal.lean:66`; source SHA-256 `8000c0ce19efe185c64179328f7acc328921ec15e94a2729d4ad4ed1b7f5ad21`.

The eight Sat-specific hypotheses are `nodes_distinct_added`, `helper_balance_added`, `material_degree_added`, `material_cube_clear_added`, `padding_support_added`, `padding_total_added`, `weights_total`, and `evaluation_total`. They are not replaced by a proof that every fee-paying payment meets them. Sat's proof uses `checked_cut_mass_zero_clear`, not the unrestricted cube premise rejected at degenerate challenges. The carry's `v1-s7/lean/SatEpsFinal.lean` retains this Sat signature with only N=28427056 replaced by N=28423216; it is not the OneSpend signature despite sharing the name and new tape numeral.

## Arithmetic statements

OneSpendBoundEpsS5 carries the self-check term into the rounded result. SatEpsBound absorbs its pole term only under the displayed rational budget hypothesis. The latter budget may not be silently applied to `epsChk`.

<table>
<thead><tr><th>OneSpendBoundEpsS5 — rounded base plus self-check</th><th>SatEpsBound — rounded bound under pole budget</th></tr></thead>
<tbody><tr><td><pre>theorem privacy_one_spend_eps_100 (Q1 Q2 : Nat) (epsChk : ℚ) :
    ((Q1 : ℚ) / 2^186 + ((Q2 : ℚ) + 1256) / 2^159 +
      1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190 ≤
      ((Q1 : ℚ) + Q2 + 1) / 2^100 + 8*epsChk</pre></td><td><pre>theorem privacy_one_spend_eps_100 (Q1 Q2 : ℕ) (epsPole : ℚ)
    (h : 8 * epsPole ≤ 1/2^109 + 1/2^137) :
    ((Q1 : ℚ) / 2^186 + ((Q2 : ℚ) + 1256) / 2^159 +
      1/2^108 + 1/2^200 + 8 * epsPole) + 56/(2 : ℚ)^190 ≤
      ((Q1 : ℚ) + Q2 + 1) / 2^100</pre></td></tr></tbody>
</table>

- OneSpendBoundEpsS5 — rounded base plus self-check: `c52c7aa84e68e2ed183f66b96e54f16b7e43a462:evidence/v2carry-20261127/lean/OneSpendBoundEpsS5.lean:6`; source SHA-256 `c46bf0297b660070309e5112754849561ee0a7b482e8b80161b70512ad410b83`.
- SatEpsBound — rounded bound under pole budget: `42a8e723157e11185766b18060aeef06c79d5bb6:evidence/satisfier-20261127/lean/SatEpsBound.lean:9`; source SHA-256 `117ce55391fb1dc04eeda06027234ec9ba7182b300d31cef4e4a329ff888ece5`.

## Binding and proposed next-pin names

`lean/AuditMainHeadlinesS5.lean` imports OneSpendFinalEpsS5 and OneSpendBoundEpsS5. `v1-s7/lean/V1OriginalHypotheses.lean` imports SatEpsFinal, and the V1 arithmetic chain uses SatEpsBound. No examined module imports both conflicting final bindings together. Import context, not a prose headline, fixes which theorem is meant.

Proposed names for the next pin step, all under `PTOP.AspisPrivacyCertificate62`:

| Current source | Current short name | Proposed short name |
|---|---|---|
| OneSpendFinalEpsS5 | privacy_one_spend_final_eps | privacy_one_spend_checked_cut_charged |
| SatEpsFinal (including carried Sat) | privacy_one_spend_final_eps | privacy_one_spend_clear_cut_zero_eps |
| OneSpendBoundEpsS5 | privacy_one_spend_eps_100 | privacy_one_spend_100_plus_checked_cut |
| SatEpsBound | privacy_one_spend_eps_100 | privacy_one_spend_100_of_pole_budget |

**LEAD TO CONFIRM naming** for that future pin. The binding is already determined by code, so recording it needs no ruling. No rename, alias, source statement edit, or new proof is made in this job. A future rename must update imports/call sites, manifests and quotations while preserving these statements and their applicability limits.

Existing receipts are reused, with their original scope: `MAIN-HEADLINE-AUDIT-S7.tsv` records the OneSpend audit at 550aaba9809 (exit0 in its ledger, wall3.64s, peak4578424KiB, swap0, standard three axioms); `v1-s7/AUDIT-LEDGER-V1S7.tsv`, `V1-AUDIT-COMPARISON.txt`, and `CLEAN-REPLAY-LEDGER-V1S7.tsv` record the carried Sat/V1 environment. MAIN's unchanged Sat evidence is also indexed by the hostile audit's `REUSED-RECEIPTS.json`. These records are not new compiles or a fee-payment instantiation. No compilation or axioms audit was repeated for this documentation-only comparison. `tools/record_naming.py --check` regenerates the four signatures directly from the immutable commits and compares this file exactly.
