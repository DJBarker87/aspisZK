# Lead's review of X19-PKG (16 November 2026)

Status: target not yet established. Tool record by the one-transaction lead (zk-73); nothing here is a proof.

Lane X19-PKG (branch aspis/x19-pkg-20261116, 3b144b494b8) built the external-template packaging under the lead's
rules and found a second, independent blocker. Nothing is installed.

## Accepted

- Rule 2: Funs and Types resolve their unchanged names to the namespaced external declarations, and the Aeneas
  `@[rust_fun]`/`@[rust_type]` registrations keep both programs' full names in a joint precursor (X19-rule2-01,
  repeated in X19-final-01).
- Gates G-raw, G-union, G-type and G-funs each reject their plant and pass on the real inputs. The four principal
  hashes are unchanged.
- The share rule was applied conservatively. Six names are shared, each with the same trust row in both maps:
  solana_hash.Hash, solana_pubkey.Pubkey (HM-A SdkTypeModels), Pubkey's eq and as_ref (HM-A),
  solana_sdk_ids.bpf_loader_upgradeable.id (SdkConstant), and solana_sha256_hasher.hashv (RuntimeSha256Value).
  Of the other 20 colliding names:
  - 13 are std items whose Source paths (/rustc/…) carry no crate version;
  - 4 have different elaborated types, including the lead's counterexample try_borrow_data;
  - 3 depend on an emission-local `_proof_1`.
- Possible later refinement, not adopted now: both emissions use one Charon toolchain (nightly-2026-09-17), so
  /rustc/ items are one std. Rule 3(b) could accept "same toolchain hash in both runs" for them. This matters only
  once the joint import loads.
- `lead-name-map.tsv`, derived from `shared-names.tsv`: for each program, the raw external name, its packaged full
  name (`AspisXk.<name>` unless shared) and its trust row. Verifier 61 rows, Pool 90. It is for re-keying the
  soundness lead's contract files if packaging is installed.

## The blocker (decision for the owner)

The joint import still fails on 16 generated instance names, the first being
`instDiscriminantPoolV1PairForestTerminalStatementV1Isize`:
- Types.lean (unchanged, inside `namespace AspisXk`) carries `@[discriminant isize]` on enums of the shared crate
  aspis_statement.
- The pinned Aeneas Lean library's attribute handler (`Aeneas/Data/Discriminant.lean`, around lines 130-185)
  generates `public instance … : Aeneas.Std.Discriminant T ty` anonymously. It elaborates it through
  `liftCommandElabM`, outside the current namespace, so the auto-generated name is global and built from the
  type's short name.
- The helper definition `<decl>.read_discriminant` beside it is properly qualified. The instances' types differ
  (AspisX1.… against AspisX2.…), so the instances cannot be shared.

Packaging the external templates cannot reach these names. Every route changes something pinned:
- (A, recommended) A one-line change to the Aeneas Lean library: name the generated instance after its declaration
  (for example `<decl>.instDiscriminant`) instead of anonymously.
  - The emitted Lean stays byte-identical. Only generated instance names change; instance resolution does not use
    names.
  - Gates: the library diff is exactly that line; every module of both emissions, the R33 tops and the model
    re-elaborate with exit 0; each program's declaration inventory equals the unpatched one up to the 16 renamed
    instances; and `#print axioms` is unchanged on a sample.
  - Cost: the pinned library changes, which is a trusted-base artifact. Every compiled object is rebuilt once, and
    the proof lanes re-check against the rebuilt objects mechanically.
  - It gives one kernel-checked payment-level theorem.
- (B) No change. The verifier and Pool refinements stay in separate environments. The payment-level join is
  composed at model level, and the last step across the two environments is an argument over two separately checked
  theorems, not one kernel-checked statement. The release evidence is weaker.
- (C) One joint emission of both programs through a wrapper crate. This is a source-side scaffold and a new
  emission of record, with everything re-keyed. Not recommended.

The change in (A) is to a pinned, trusted tool, so it goes to the owner. It is needed before Phase 3's payment
join, not before.

## Soundness lead's review (zk-11, 16 November)

- Trust rows approved for all six shared names, each checked against both maps of record (research 3dbb6b35d88):
  Hash, Pubkey and Pubkey's eq and as_ref are SdkTypeModels (HM-A); bpf_loader_upgradeable.id is SdkConstant; hashv
  is RuntimeSha256Value, on both sides.
- Sharing hashv identifies the two programs' digest as one SHA-256. The RuntimeSha256Value contract already asserts
  this for each program, so no new trust enters.
- The 20 unshared names are correctly per program.
- lead-name-map.tsv will be used for the contract re-key.
- On the blocker, the soundness lead also recommends (A). It is a name-only library change with no change to the
  emitted Lean, the trust inventory or the model, and it gives one Lean theorem naming both programs, the coherent
  replay of the final dependency closure that AGENTS.md section 8 asks for. (B) is sound as a fallback, but every link
  joined outside Lean would need a hand audit. (C) is not worth it.
- Timing of a rebuild under (A): between lane rounds, with about 30 minutes' notice so that W/p0/HOLD can go up.
  Phase 1 needs only the verifier environment.
