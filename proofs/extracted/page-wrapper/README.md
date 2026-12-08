# Translated browser page wrapper (`WrapD`)

This folder holds the unmodified Charon and Aeneas Lean translation of the `aspis-wallet` browser wrapper (`WrapD.Types`, `WrapD.Funs`), the Aeneas template outputs (`*_Template.lean`), and the hand-wired external declarations (`WrapD.TypesExternal`, `WrapD.FunsExternal`, 0 axioms, 0 `core.sync.atomic.*` constants).

It replaces the retired `WrapAspis` package (which carried the removed progress callback and atomic counter).

- **Status**: closed pending the release rebuild. First emitted from `archive wip/demo-wallet-wrap` at `cf78a80c7ce892a0ef0187e4b1ecf644d1e76844`; the four emitted files were regenerated in place from the unified release tree (`332138433a2`) with the same recipe, so a fresh run of the recipe at this tree reproduces them byte for byte (the change from the first emission is 14 `Source:` comment lines, no code). Recipe and receipts, including the re-run, in `build/proofs/emission/page-wrapper/`.
- **Selection**: quick environment only (`build/proofs/selection/SELECTION-QUICK.tsv`).
