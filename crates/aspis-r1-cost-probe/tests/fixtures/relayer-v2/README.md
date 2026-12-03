These are explicitly insecure, deterministic v2 verifier regression fixtures.
They cover transfer and withdrawal at output pair indices 13, 255 and 1023,
with zero-filled output prefixes and canonical zero fees and a fixed non-zero delivery digest (stage 5; 1,948-byte ASF8). They are separate
from the retained v1/PIN2 fixtures, which remain unchanged.

Generate on the capped build host with:

```
cargo +1.94.1 run --release --offline --locked -p aspis-r1-cost-probe --features r1p-check --example relayer_v2_fixtures -- OUTPUT
```

The generator uses fixed, public fixture witnesses and domain-separated seeds.
It runs the full P_R1 check and verifies each output through native split,
strict, authenticated, dense and packed verifier entries before writing it.
SHA256SUMS pins the twelve binary files. These fixtures establish no privacy
or soundness theorem. Tool record, nothing proved.
