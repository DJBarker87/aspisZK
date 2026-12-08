# Whole-attempt bridge and retry repair (`attempt-bridge`)

This folder holds the 24 modules (`R2LJoin*` and `R2LRepair*`) that join every stage of a single translated-Rust payment attempt across all 8 retry slots, including the degenerate-pole split and non-degenerate check bridge (`PTOP.R2L.Repair.attempt_outcome_target_quick_allSlots`).

- **Status**: closed pending audit.
- **Selection**: default and quick environments (`build/proofs/selection/SELECTION-RELEASE-DELTA.tsv`).
