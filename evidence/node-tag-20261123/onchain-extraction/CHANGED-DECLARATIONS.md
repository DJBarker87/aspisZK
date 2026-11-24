Tool record, nothing proved. Verifier declaration delta, X7-d634ff96a62 → c88da9f6fbd.

Names below use the `aspis_r1_cost_probe::multiproof` prefix. Comparisons normalize only source-tree prefixes on `Source:` lines; the second pass suppresses those lines to classify line-only changes. No declaration was removed; common declaration order and all four preambles are unchanged.

Real changes in Funs.lean:
- Added `BINARY_NODE_SEP` (255); `BINARY_NODE_TAG` remains 18.
- `merged_level`: loop body 0 (five binary hash branches insert the separator), loop 0 (passes separator), and main declaration (constructs and passes separator).

Source-line-only changes:
- Types.lean: `Counted`.
- Funs.lean: `MAX_MERGED`; `well_formed_merged` loop body 0, loop 0, and main; `verify_counting_merged` loop body 0, loop 0, and main.

The comparator's `added_count` also counts replacements of changed declarations; its 12 added chunks are 11 replacements and the one new separator. The complete machine-readable lists and counts are in [verifier-comparison.json](verifier-comparison.json); [pool-comparison.json](pool-comparison.json) records the Pool control.
