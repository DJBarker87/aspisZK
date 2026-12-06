Done (1), (2), (3), (4); hypotheses before/after 21/20 propositional (29/28 including unchanged typeclasses and law-bearing data); final theorem compiled yes; 100 corollary yes; axioms [propext, Classical.choice, Quot.sound]; compiles used 8/60 (6 successful, 2 failed); tip is this report commit, with headline source at 70dfb2fa4d9 and audit source at 8e3448ea38a.

`PTOP.AspisPrivacyCertificate62.privacy_one_spend_final` is in `lean/OneSpendFinal.lean` relative to this evidence directory. Every remaining condition is a top-level argument. Its explicit conclusion is the original charged native wallet experiment with right-hand side

```text
(Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 56/(2 : ℚ)^190.
```

The experiment, baseline, wallet law and all original remaining quantifiers are retained. No key law, public-record fact or implementation fact is silently discharged. FINAL-HYPOTHESES.tsv classifies all 20 propositional premises, five typeclass premises and three law-bearing data arguments; unconstrained experiment data are parameters, not additional hypotheses. The table names `I3.composeFinalV_degree42` and `I3.validCov_join49_literal`, the code-attached suppliers addressing the retained degree and validity facts, and states their scope. This theorem does not instantiate or discharge those suppliers' own implementation premises.

(1) `guard_added` follows from `instance_added` and `guard`; `precheck_added` follows from `precheck52`; `c2width_added` follows from `c2width52` at the displayed canonical representation. (2) Coin replacement leaves the C2 encoder unchanged, so the same width fact supplies every `pc`. The additional removable premise `hvar` follows from the variant field of `I52`.

(3) `oneSpendNK` and `oneSpendNR` are exactly the non-nonce and nonce filters of all coin coordinates. The new helpers supply membership, exhaustive partition, disjointness, and cardinalities 256 and 8, hence the required 264 and 8 upper bounds. NK, NR, hNK, hNR and hall are no longer arguments of the final theorem. The starting wallet theorem has no explicit count arguments: its internal count derivations are retained and the actual partition counts are separately checked in OneSpendModel.

(4) `epsChk` and `hChk` are replaced by the six individually exposed fields of `witnessValid_added` and the two individually exposed allocation-total facts requested in the brief. This is the authorized replacement contract, not a claim that witness arithmetic or callback totality holds without premises. The mass-zero supplier is `PTOP.ComposeCheckZero.checked_cut_mass_zero`, the named lemma used inside `compose_finalW_self_check_zero` and its witness wrapper. `witnessValid_implies_validSpend` consumes the same `valid pc`. `instance_withCoins62` identifies each privacy coin instance with I52 at the corresponding coin-replaced attempt data; the witness fields and allocations do not depend on that data. `oneSpend_cut_transport` carries the same constant oracle state, for every `pc` and every attempt. `oneSpend_uniform_enum` reconciles only finite-enumeration instances. There is no unresolved instance or quantifier mismatch, and no extra transport assumption. The proof supplies epsChk = 0 and removes the resulting zero summand.

`privacy_one_spend_100`, in `lean/OneSpendBound.lean`, is the pure rational inequality bounding that expression by `((Q1 : ℚ) + Q2 + 1)/2^100` for all natural query counts Q1 and Q2. Its proof uses norm_num on the displayed constants and linarith with the nonnegativity of natural casts. It makes no campaign or release-security claim.

The final theorem compiled in 4.46 s at 4,832,840 KiB peak RSS; the arithmetic corollary in 2.32 s at 3,450,284 KiB. The standalone import/check/axiom audit compiled in 2.86 s at 4,802,588 KiB. All swaps were zero. LEDGER.tsv records all eight Lean invocations, exact targets, exits, wall time, RSS, swap, source revision and source hash. The largest peak, including the failed attempts, was 5,057,784 KiB. ATTEMPTS.tsv records both failed residual goals and the isolated replacements; the earlier directory-admission failure did not invoke Lean and is not counted. AUDIT-CHECKS.txt contains successful #check output and axiom results, including the complete before/after statements from the standalone audit. Both headline axiom lists contain only propext, Classical.choice and Quot.sound; neither contains sorryAx or a project-specific axiom.

MANIFEST-ADD-CLEAN-66.tsv lists all six new modules in dependency order; each source hash matches a successful compile. The selected import closure has 3,054 modules including the audit, missing 0 and ambiguous 0. Every selected source exists in the same commit; no existing Lean file was edited or copied. BUILD-RECORD.md records the headline files, compile commits, root list, exact runner command and object search order. Objects from the carried and self-check lanes and their pinned predecessors were used by reference, read-only. These are focused compiles; no unchanged complete replay or runtime suite was repeated.

The required generic source checker, on source commit 8e3448ea38a and the two headline files, exited 3 with these three summary lines:

```text
commit 8e3448ea38a: roots 2, closure modules found 3053
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 2
```

Its two inherited ambiguities are BinMerkle32Path and BinMerkleNodeCodec. The selected-binding closure follows the unified manifests and resolves each to one source; it has no ambiguous binding. The generic check has one fewer root module because it excludes OneSpendAudit. The report commit changes no Lean source or selected source binding after this check. No missing source or lead ruling remains for this deliverable. The report is mirrored as CLEAN-RESULT.md in the infra directory. The implementation security target is not established by this conditional composition record.

CHAIN: DONE
