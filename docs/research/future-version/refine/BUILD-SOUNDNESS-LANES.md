# Build environments of the soundness lanes (RR-LEAN, RR-SALT, RR-KS, BORROW-FIX)

These are the ordered `LEAN_PATH`s that the committed compile receipts of these lanes actually use, copied from the receipts named below. `W` is the build workspace root. Paths are relative to the lane overlay directory `W/p0/<lane>`, exactly as the receipts give them.

Each entry is a directory of compiled objects, not of sources. A fresh-clone rebuild has to regenerate every directory, in this order, from committed sources. The source of each lane overlay is stated where it is known. Where a directory is another lane's overlay or a base environment, its sources belong to that lane or environment.

## X20, as used by the RR-KS and RR-SALT lanes

Receipts: RR-KS-ROUND88-RECEIPTS.json, RR-SALT-ROUND97-RECEIPTS.json.

1. `objs-x20`: this lane's overlay, built from `docs/research/future-version/lean/refine/` on the lane branch.
2. `../rr/objs-x20`: the RR-LEAN overlay, built from the same directory on the rr-lean branch. It is used read-only.
3. `../rebuild-x20/round8/out`, `../rebuild-x20/round7/bound/out` and `../rebuild-x20/round6/bound/out`: the X20 rebuild outputs. RR-SALT's receipts spell these `../../p0/rebuild-x20/...`, which is the same directory.
4. `../../x20/joint/out`: the X20 joint base.
5. `../../x20/aeneas-objs`: the Aeneas library objects.
6. The `../../x3/aeneas-src/backends/lean/.lake/packages/*/.lake/build/lib/lean` package objects, in this order: LeanSearchClient, Qq, aesop, batteries, importGraph, mathlib, plausible, proofwidgets.

## X20, as used by the RR-LEAN lane

Receipt: RR-LEAN-ROUND276-RECEIPTS.json.

The order is: `objs-x20` (RR-LEAN), then `../rr-ks/objs-x20`, then `../rr-salt/objs-x20`, then entries 3 to 6 as above.

RR-LEAN results therefore resolve some imports through the RR-KS and RR-SALT overlays. For a fresh clone, those lanes' sources must be present at the same commit, which they are after landing on future-version.

## X20 plus the item-29 package (on-chain verifier statements)

Receipt: RR-KS-ROUND40-RECEIPTS.json.

1. `../../../node-tag-20261123/x20pack/item29/out`: the X20-packaged item-29 emission, pin of record `14bd4af052e`. It comes FIRST.
2. Then the RR-KS X20 order above.
3. This order also adds the Aeneas `Cli` package, before LeanSearchClient.

## X21, as used by the BORROW-FIX lane

Receipt: BORROW-FIX-ROUND111-20261118-evidence/COMPILES.json.

1. `objs-x21`: the BORROW-FIX overlay, built from `docs/research/future-version/lean/refine/` on the borrow-fix branch.
2. `../../state-rekey/objs-x21`, `../rekey/objs-x21`, `../vault/objs-x21`, `../vcons/objs-x21` and `../sraw/objs-x21`: OTHER lanes' X21 overlays, in this order.
3. `../../x21env/joint/out`: the X21 joint base.
4. `../../x20/aeneas-objs`, then the same Aeneas package list as X20, without `Cli`.

## Consequence for the owner's fresh-clone rule

A fresh clone rebuilds these results only if every overlay in the order is regenerated from committed sources at one pinned commit. That includes the other lanes' overlays listed above: rr-ks and rr-salt for RR-LEAN, and state-rekey, rekey, vault, vcons and sraw for BORROW-FIX. About 1,460 modules exist in more than one copy in the tree, so this ORDER decides which copy is compiled. The replay manifest must record it, together with the resolved source path and sha256 of each module.
