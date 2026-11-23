# RR-SALT round 1: fresh-salt inventory for N calls, and the real per-attempt salt derivation

Status: target not yet established. Redirect resistance of observed proofs: not established.

Obligation note. This round advances RR obligation 14 (fresh-salt inventory for N calls: discharged) and obligation 15 (the real per-attempt derivation against the model's address: source quoted, transport NOT proved; the exact gap and a compiled counterexample to the naive embedding are given). It does not touch obligation 13.

Source revision of the branch at compile time: 9d648cbc9264d5ac2e8c56b2b8742d33c23da0ca (round 210 of the RR-LEAN chain). Production wallet read with `git show` at the pin `aspis/wallet-20261117` = 5ab5e512c1f; nothing checked out or modified. New files only; no earlier file, premise or theorem changed. Nothing constrains what the adversary submits or queries (the two query budgets of round 207 remain). No bit figure is derived. Out of scope: the real program.

## What was proved

1. `fresh_salt_inventoryN` (`AspisRRSaltInventory.lean`): for every `n`, campaign `C : CampN n`, decoder `D` and injective seed vector `t : Fin n → State`, `Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (addressN t) coordN`, with `addressN t = addrFin (extTape t)` (the pair `(call m, position p)` goes to `deriveN (extTape t) m p`) and `coordN i = ((baseN m).instanceId, Tree.C1, p)`. Injectivity of the address map is `addressN_injective`, from round 196's `deriveN_inj` through `addrFin_inj` and `goodTape_extTape`. Each honest save is traced to its call and position by `saved_exactN` and `saved_block` (rounds 193 and 195); its salt equals the oracle answer at the derivation address by the history-table lemma `canon_table` (round 195); the read is a sampler entry of that call's block of the log. The number of calls enters only through `seeds_not_injective` (`C(n,2)/2^256`), already charged once by `RR_end_collision_partition_N_average_term`. No new charged term.
2. `RR_end_N_of_fresh_inventory` (same file): round 207's `RR_end_N_of_fresh` with the `inventory` premise removed. Before: premises `viewBudget`, `advBudget`, `inventory` (a function from injective seed vectors to `FreshSaltInventory`, with arbitrary `address`, `coord`), `FreshChainBound C D eps`. After: premises `viewBudget`, `advBudget`, `FreshChainBound C D eps`; the conclusion is unchanged. The premises `viewBudget` and `advBudget` are query-count budgets. `FreshChainBound` (the fresh-chain average, round 207) is NOT discharged here; FreshKS at the N-call trace length is not discharged here.
3. `AspisRRSaltTransport.lean` (item 3, see below): `realInput_inj`, `le32_inj`, `realInput_length`, `model_width`, `deriveN_same_seed`, `addressN_not_injective_shared`, `attempts_seed_collision`, `choose_eight`.

Hypotheses of the new theorems: only those named above (injective seed vector for `fresh_salt_inventoryN`; the budgets and `FreshChainBound` for the composition; width and length hypotheses for `realInput_inj`; `i, j < 2^32` for `le32_inj`). No axiom, no sorry, no `native_decide`.

## Item 2: the real derivation at the pinned wallet (5ab5e512c1f)

Production path: `crates/aspis-wallet/src/spend.rs:115` calls `RealR1_client::prove_for_publication_os(public, &self.compiled, path, keys)`; `crates/aspis-r1-cost-probe/src/RealR1_publication.rs:37-46`:

```
impl<E: EntropySource> prover::AttemptSecretsProvider for PublicationSecrets<E> {
    fn attempt_secrets(&mut self, k: usize) -> Result<StateOnlyAttemptSecrets, Error> {
        assert_eq!(k, self.entered, "selected adapter callback order changed");
        let nonce = self.keys[k];
        self.entered += 1;
        match StateOnlyAttemptSecrets::generate_for_mask_nonce_with_entropy(nonce, &mut self.entropy) {
```

The seed draw, `crates/aspis-prover/src/state_only_entropy.rs:390-398`:

```
        for _ in 0..ENTROPY_RETRY_LIMIT {
            let mut bytes = Zeroizing::new([0u8; 64]);
            entropy.fill(bytes.as_mut())?;
            let mut field_mask_entropy = Zeroizing::new([0u8; 32]);
            let mut leaf_salt_seed = Zeroizing::new([0u8; 32]);
            field_mask_entropy.copy_from_slice(&bytes[..32]);
            leaf_salt_seed.copy_from_slice(&bytes[32..]);
            if *field_mask_entropy != [0; 32] && *leaf_salt_seed != [0; 32] {
```

(`ENTROPY_RETRY_LIMIT` is 16, line 71; the public mask nonce is the preselected proof-account key, line 387 rejects zero.) The salt hash used by the production prover (`crates/aspis-r1-cost-probe/src/prover.rs:1057-1058`, `reserved.derive_pool_v1_leaf_salt_with_digest(hash,context,tag,index)`), `state_only_entropy.rs:801-807`:

```
        Ok(hash.digest(&[
            LEAF_SALT_DOMAIN,
            &attempt_binding,
            &self.mask_nonce,
            &[tree_tag],
            &leaf_index.to_le_bytes(),
            self.leaf_salt_seed.as_ref(),
        ]))
```

(`LEAF_SALT_DOMAIN` = `aspis:state-only:private-leaf-salt:v1`, 37 bytes, line 69; `attempt_binding` is the 32-byte `pool_v1_private_attempt_binding_with_digest`, line 799-800.) The per-attempt loop, `prover.rs:959-966` (`retry_attempt`):

```
    if k>=ATTEMPT_CAP { return Err(Error::AttemptsExhausted); }
    let attempt=provider.attempt_secrets(k)?;
    ...
        Ok((proof,audit))=>Ok(RetriedProof{proof,audit,attempts:k+1}),
        Err(Error::Rejected)=>retry_attempt(public,compiled,variant,hash,nonce_store,provider,k+1,check),
```

with `ATTEMPT_CAP: usize = 8` at `prover.rs:695`. The salts of one attempt are derived in three families from the one seed: `prover.rs:321` (`merkle::C1_TAG` and `merkle::C2_TAG`, values 0x71 and 0xf1 at `crates/aspis-core/src/r0/merkle.rs:15-16`) and `prover.rs:456` (tag `0x72`, the folded tree), each over `FIBRE_COUNT = 1 << 18` indices (`crates/aspis-core/src/r0/mod.rs:34`, `prover.rs:411-421`). The eight proof-account keys of a call (the public mask nonces) are drawn at `crates/aspis-wallet/src/upload.rs:46-68` (`CallKeys::draw`); they carry no secret.

Match with round 196's reading (from the older client pin, `state_only_entropy.rs` lines 392, 397 and 802-807): the same structure. A fresh 32-byte leaf-salt seed per attempt from the operating-system entropy source (here lines 391-397); the salt hash binds domain, attempt binding, mask nonce, tree tag, leaf index and that seed (here lines 801-807, shifted by one line); there is no call counter. Facts at this pin that round 196's lead review does not state: (a) the seed is drawn in one 64-byte fill with the field-mask entropy and conditioned on being non-zero (at most 16 redraws), so it is uniform on the 2^256 - 1 non-zero values, not on 2^256; (b) at most 8 attempts per call (`ATTEMPT_CAP`), each with its own seed and its own public mask nonce; (c) three salt families (tags 0x71, 0xf1, 0x72) per attempt from the same seed.

## Item 3: transport from the real derivation to the model's address

The map. A real salt input is the 138-byte string `dom ++ attempt_binding ++ mask_nonce ++ [tag] ++ le32 idx ++ seed` (37+32+32+1+4+32). Proved: it is injective in all six fields (`realInput_inj`, `le32_inj`), so across attempts, trees and indices real derivation inputs are distinct unless all fields agree, and its width equals the model's private-tag frame width `Round84.privateTotal 6 = 138` (`model_width`). The model's address `deriveN tape a i` (`privateTag 6` = the same domain bytes, then position bytes, the seed, the pool binding, padding) is the same width and carries position and seed only.

Proved, as stated: the seed-collision term for `A` independent uniform attempt seeds is `C(A,2)/2^256` (`attempts_seed_collision`, the round 196 theorem at `A`); with at most 8 attempts per call, `A <= 8n` and `C(8n,2) = 4n(8n-1)` (`choose_eight`).

Counterexample to the naive embedding (compiled). `deriveN_same_seed`: the model's derivation address does not depend on the call index; `addressN_not_injective_shared`: for two calls with one seed `s`, `addressN (fun _ => s)` is not injective. The real wallet derives three families from one seed; sending each (attempt, tree) family to its own model call gives a seed vector with repeated entries, which is outside the hypothesis `Function.Injective t` of `fresh_salt_inventoryN` and of every N-call theorem of rounds 196 to 210 (and the seed-collision event of `seeds_not_injective` would then have mass 1, not `C(n,2)/2^256`). The statement "the model's events bound the real ones" is therefore NOT proved, and the nearby true statement needs a structural change to the model's address: a family coordinate (tree tag) beside the seed, with seeds indexed by attempt and addresses by (attempt, family, position). Rounds 196 to 210 use the address only through `deriveN_inj`, `deriveN_frame`, `sampleN`'s reads and the dictionary `dict_derivation`; the change is a re-keying of that interface.

Exact missing items, each with its term (stated, not proved):
1. Several attempts per call. Each real attempt is one model call with its own seed. A campaign of the real game with at most 8 attempts per call is a campaign in `CampN (8n)` that ignores the replies of attempts before the last one; the model's bound at `A <= 8n` applies. Seed-collision: `C(8n,2)/2^256` replaces `C(n,2)/2^256`. Seed-guess arm of TouchLab and Outside: `Q_m/2^256` per attempt, at most `8 Q_m/2^256` per call. That a real call with `k < 8` attempts is the campaign with `k` calls, and that the model's published reply of a rejected attempt is not more informative than the real (unpublished) one, is an argument here, not a compiled statement.
2. Three families per attempt from one seed (tags 0x71, 0xf1, 0x72). The model's honest saves are `Tree.C1` only (`saved_exactN`, conclusion `t = Tree.C1`). The two other families add salted leaf addresses and derivation addresses: the label-address arm per attempt grows from `262,142 Q/2^256` to at most `3 * 262,142 Q/2^256` if all three families hide leaf addresses, and the derivation-address count per attempt triples. Whether the C2 and folded-tree leaves are opened to the verifier with their salts is not read in this round. The shared seed makes the three families' events dependent; a union bound over families is available at the level of one event but the model's N-call theorems are stated for the independent-seed experiment, so they do not transfer by inclusion.
3. Non-zero conditioning of the seed (point (a) above). For one pair of seeds the collision mass is `1/(2^256 - 1)` instead of `1/2^256`; for a vector of `A` seeds every event of the uniform experiment has mass at most `(2^256/(2^256 - 1))^A` times its uniform mass. The factor is `1 + O(A/2^256)`; not formalised.
4. The oracle relabelling. Real inputs and the model's addresses use different field orders (real: binding, nonce, tag, index, seed; model: position bytes, seed, pool binding, padding). Transport of an adaptive-oracle experiment along an injective renaming of oracle inputs needs a permutation of the whole input space that exchanges the two sets of derivation addresses and fixes every other honest or verifier input; the domain tag and the fixed width make the real derivation inputs disjoint from the model's other frames, but the permutation and the carrying of the adversary through it are not written down in Lean.

Next deliverable: add the family coordinate to the model's address (a new fixture, new files), re-prove `deriveN_inj`, `seeds` over attempts, and the address-dependent steps of rounds 195 to 210 for it; then items 1 and 2 above become instances of the model's own theorems.

## Landing check

`review_landing.py HEAD origin/future-version` run once after the merge; result recorded in the handoff (exit status 0 required).

## Receipts

`RR-SALT-ROUND1-RECEIPTS.json` (module path, source sha256, git revision, attempt name, exit, wall time, peak RSS, swap, cgroup cap, `#print axioms`, path-list sha256, search path as an ordered list under LEAN_PATH). Path-list file `RR-SALT-ROUND1-LEAN-PATH.txt`, sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSaltInventory | b9f2dd75ec6aed0fae5483e90b4e2052be9de1b0fc29401da4ed6172d5f6aac1 | rr-salt-inv-a3 | 0 | 0:02.06 | 4737004 | 0 |
| AspisRRSaltTransport | af1c3c490db67b7fa95ebd6b8267e83ee388c37678a9ddb51981bc1a441b0eda | rr-salt-tr-a4 | 0 | 0:03.70 | 4746168 | 0 |

Earlier attempts of the same modules (rr-salt-inv-a1/a2, rr-salt-tr-a1/a2/a3) failed on missing opens or a tactic step and were repaired in the next attempt; each ran a changed or first-time source except inv-a2, which re-ran an unchanged source after a failed edit (not repeated). Every theorem of both modules depends only on `propext`, `Classical.choice`, `Quot.sound` (`realInput_inj`: `propext`; `le32_inj`, `deriveN_same_seed`: `propext`, `Quot.sound`).
