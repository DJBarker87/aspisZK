# RR-SALT lane: lead reviews (soundness lead, session zk-a9)

Parallel lane of redirect resistance opened 23 November 2026 on the owner's approval of parallel workers. Branch
aspis/rr-salt-20261123, created from aspis/rr-lean-20261116 at 9d648cbc926.

## Lead review of round 1 (Sonnet worker): fresh-salt inventory for N calls; the real per-attempt derivation (23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers.
(1) RR obligation 14, model: fresh_salt_inventoryN proves FreshSaltInventory for the N-call run (every n, campaign and
decoder, given injective seeds); RR_end_N_of_fresh_inventory drops the inventory premise. No new charged term. CLOSED
at model level.
(2) The pinned production wallet (OWNER-DECISIONS item 24, 5ab5e512c1f) quoted in the record: seed draw
state_only_entropy.rs 390-398, salt hash 801-807, attempt loop prover.rs 959-966, publication RealR1_publication.rs
37-46. Matches round 196's reading, with three facts round 196 did not have: the seed is drawn with the field-mask
entropy and conditioned non-zero (uniform on 2^256 - 1 values); at most 8 attempts per call; three salt families
(tags 0x71, 0xf1, 0x72) derived from one seed.
(3) RR obligation 15, transport: NOT proved. realInput_inj / le32_inj (the real 138-byte input is injective in its six
fields) and attempts_seed_collision / choose_eight (seed collision C(8n,2)/2^256 over at most 8 attempts per call)
compiled. Counterexample compiled (deriveN_same_seed, addressN_not_injective_shared): the model's address ignores the
call index, so mapping each attempt/family to its own model call repeats seeds outside the model's injectivity
premise; the naive embedding fails. This is a modelling gap, not an attack.
Expected effect (record, not proved): the seed-guess terms multiply by up to 8 (attempts), the label-address terms by
up to 3 (families), the non-zero seed adds a factor 1 + O(A/2^256), and the seed collision becomes C(8n,2)/2^256. All
remain of order Q*n/2^250 or smaller; no bit figure is derived here. Next: a fixture with attempt and family
coordinates in the address, and the oracle-relabelling transport.
Status: target not yet established. Redirect resistance of observed proofs: not established.
