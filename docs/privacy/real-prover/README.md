# Real-prover browser-page privacy documentation (`real-prover`)

This folder holds the owner-facing assumption inventory, its mechanical quote checker, and the plain-English scope statement for the browser-page privacy release theorem `PTOP.R2L.Rel2.privacy_browser_page_release`:

- `OWNER-APPROVAL-LIST.md` — full catalogue of the 34 explicit hypotheses that bind after the prover pin step (14 Class A, 8 Class A7 adopted 7 Dec 2026, 0 Class B, 6 allocation-success, 5 store/per-payment, 1 budget; 33 of them `Prop`-sorted plus the structure hypothesis `wc`), the 9 library rows that no longer bind, external model assumptions, and the allowlisted `ProverAspis` externals, with cited `.lean` paths in the current repository layout.
- `check_owner_approval_quotes.py` — mechanical verifier checking that every quoted Lean block (`26/26`) and every cross-version historical citation (`22/22`) matches its cited source file and line range (`python3 docs/privacy/real-prover/check_owner_approval_quotes.py --check`).
- `SCOPE-PAGE-PRIVACY.md` — plain-English statement of what the theorem covers, what it assumes, what is `not covered`, the form of record for post-processing read lists, the sources it applies to (the wallet and page at this tree, the prover pin `141b8f6681f`), and the page that has run on devnet since 7 December 2026, built from those sources.

- `CHANGES-PIN-STEP.md` — before/after of the hypotheses of the two page theorems across the prover pin step, in plain words.

- **Status**: closed pending the release rebuild.
