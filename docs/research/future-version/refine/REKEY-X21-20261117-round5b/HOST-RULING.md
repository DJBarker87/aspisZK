
LEAD NOTE (the other lead GRANTED in-place proof-only repairs, binding conditions; for round 3):
(1) every declaration statement and signature is byte-identical before and after; check by signature extraction and COMMIT that output;
(2) each repaired file AND every importer gets a clean X21 compile receipt in the same landing;
(3) the record lists each repaired file with old and new sha256, marked "proof-only re-key repair for the 25693841f3e Pool emission"; the pre-R3A version stays in history with its X20 receipts;
(4) no new hypothesis, no statement weakening, no raised limits beyond the existing scoped ones.
A statement that cannot survive unchanged is a FINDING, not a repair: report it and stop for that file.

LEAD NOTE (RULING from the other lead on round 5, binding):
(a) the contract must state EXACTLY: the search runs 255 down to 1 and never tries 0; exhaustion is FAILURE (a panic for find, None for try_find or the SBF syscall), modelled as the handler failing (an error result or abort), never as a value.
(c) EXCEPTION, narrow: exactly ONE added binder per affected declaration, of type the SdkAddressDerivation find/create contract, propagated ONLY to the declarations that actually need it. Everything else byte-identical. Conditions (2) and (3) unchanged. Instead of (1): commit a signature diff showing ONLY that binder added; record it as a STATEMENT CHANGE ("added premise: contract of the adopted SdkAddressDerivation row (find/create), forced by R3A's canonical bump derivation"); list before and after signatures per declaration; cite the contract satisfier as the non-vacuity witness. Instead of (4): no other binder, no weakening, no raised limits. If propagation needs ANY other binder, STOP.
