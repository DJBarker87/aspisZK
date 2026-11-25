Tool record, nothing proved. Module source selection for artefact/aspis-20261124: one source per Lean module.

`SELECTION.tsv` lists every project module reached by the soundness and privacy environments, the rule applied to it, and the single source chosen. Columns: module, rule, source path, commit, sha256, and the environment that supplied the row. `tools/make_selection.py` regenerates it from git objects alone, so the file is reproducible from origin.

Inputs:
- Soundness: the four resolution manifests at b91c1d3933f, under docs/research/future-version/refine/manifest-soundness/ (X20 RR-LEAN, X20 RR-KS, X20 with the item-29 package, X21 fund).
- Privacy: the code-level environment at 84d7fb237ab and the composition environment at 47a33a7680e, evidence/repro-20261124/{code,compose}/MANIFEST.tsv.
- The specification environment (9c0df5bf43e) and the certificate environment are not yet included.

Rules, agreed by the soundness and privacy leads on 25 November 2026:

| rule | modules | source |
|---|---|---|
| shared | 1,605 | in both trees: the soundness canonical source (x6-ported or future-version at 64ad7991862) |
| sound-only | 2,638 | its soundness canonical source |
| privacy-only | 1,733 | its privacy selected source |
| library | 5,934 | Aeneas (the x20 build, carrying the 16 November Discriminant joint-import hunk), Mathlib and its dependencies, Lake: by reference |
| emission | 12 | ProverAspis.*, AspisX1.*, AspisX2.*: per environment, as each recipe pins them; not unified here |
| conflict | 6 | two sources inside the privacy trees, both listed; to be settled by the privacy lead |

Of the 1,605 shared modules, 140 have bytes that differ between the two trees; the privacy environments switch to the soundness copy for these. The privacy environments then recompile once against this selection on the x20 Aeneas. Before and after that recompile, the full statement and the `#print axioms` output of every privacy headline are recorded. A compile failure, or any change to a headline statement or to its axioms, is a fork, recorded with its diff. The soundness objects are already built from these sources and are not recompiled.

The six conflicts (CausalInterface14mP, CausalOneTxEncoderFacts12c, ComposeInstance43P, MaskValidity2Pivot, TypedCall, TypedCallPivot) each have a copy at lean/ in the composition environment and a different copy at lean/vendor-pv-compose-20261118/ in the code-level environment.

The comparison of the 37 repaired foundation modules is at codex/milestone-replay-20261124, evidence/milestone-replay-20261124/overlap37/.
