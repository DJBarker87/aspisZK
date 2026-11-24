# RR-SALT round 18: installed oracle and charge transport

Proved: the complete oracle obtained by installing the derivation answers equals `ovAll` for injective seeds; the round 16 charge sheet is equal pointwise after installation, including the non-injective branch; and the installed charge obeys the round 16 bound for every finite family of background oracles. Open: identifying that charge with an observable lazy END score, the full lazy-oracle average, the quantitative terminal arm, `RR_end_R3`, and the endpoint size table. These are model theorems, not source refinements. No earlier premise or theorem was changed.

Obligation note: this advances RR obligation 15 through the installed-oracle transport, without closing it. The terminal arm and its attachment remain part of obligation 13; they are not proved here. Obligation 14 is not closed here.

## Statements

* `installed_eq_ovAll` (`lean/refine/AspisRRSalt18Score.lean:21`): for every `n`, `D`, nonzero-seed vector `t`, complete background `H`, and derivation-answer array `w`, if `Function.Injective t` then `complete (Round102.install (derivAddress D t) (indexedValues w) emptyTable) H = ovAll D (tapeOf t) H w`. `indexedValues` uses the canonical finite enumeration to reindex all call, stage and leaf coordinates. Seed injectivity provides distinct derivation addresses; its complement is separately charged by round 16. This is an equality of complete functions, covering all addresses, not a distributional claim.
* `installed_charge_eq` (`lean/refine/AspisRRSalt18Charge.lean:29`): for every `D`, campaign `C`, seed vector `t`, background `H` and answer array `w`, `charge D C t (complete (Round102.install (derivAddress D t) (indexedValues w) emptyTable) H) = TotR3 D C H t w`. `charge` is precisely the round 16 touch/NodeHit charge on a complete oracle with the non-injective-seed branch equal to one. This establishes a pointwise equality, including that branch; it does not establish that `charge` is a score of the lazy END observation.
* `installed_finite_background` (`lean/refine/AspisRRSalt18Average.lean:19`): for each finite nonempty type `B`, background family `Hs : B → Bytes → State`, `D`, `C`, tag `D.tag ≠ 16`, and view-length budget `Qv` valid for every complete oracle and seed vector, `mean_t mean_b mean_w charge D C t (complete (Round102.install (derivAddress D t) (indexedValues w) emptyTable) (Hs b)) ≤ choose (8*n) 2/(2^256-1) + ∑ m, 8*Qv m/(2^256-1) + ∑ m, nhCall (Qv m+6291457)`. The finite-type and nonempty assumptions define the averaging domain; the tag is the tree grammar condition, and the budget is a query-count/view-length bound. No premise constrains adversary submissions or query values. This is not a whole-oracle lazy average.

## Stop and next step

Stopped in item 1 at the passage from the complete-oracle charge to a score observable on the installed-table lazy execution. The charge inspects the pre-call view and `NodeHitCall`, whose cache and history must be related to the lazy run; the pointwise oracle identity does not prove that observation-level relation or supply an infinite-oracle uniform distribution. Prove a supported-evaluation or finite adaptive transcript law for that score, then combine it with the existing finite-background bound. Item 2 and item 3 were not reached, so no quantitative terminal theorem, `RR_end_R3`, or size table is claimed.

For the endpoint, the existing genN-specific ingredients requiring a genR3-shaped proof or a verified generic replacement are `proverFirstPaid_prodNM`, `freshKS_N_mean_G` and `mean_freshKS_N_G`, `genN_entry_class_vis`, `honest_read_forged_binding_vis`, `exp_prodN`, `reused_transport`, and `refBudget_of_comp`. The label-window kernel and the stored-arm issued-read attachment also need the corresponding genR3 experiment transport. This inventory identifies pending work; it is not a proof that the listed names alone suffice.

## Validation receipts

Revision `c3dfde21d0f68902f8e913ffc77954bd52320fb9` plus the new sources. LEAN_PATH: `objs-x20`, `../rr/objs-x20`, followed in order by the entries in `RR-SALT-ROUND16-LEAN-PATH.txt` beginning with `../../p0/rebuild-x20/round8/out`. The committed path-list SHA-256 is `ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2`. Each scope had MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Earlier dependency objects were reused.

| module path | source_sha256 | attempt | exit | wall | peak RSS KiB | swap | #print axioms |
|---|---|---|---:|---:|---:|---:|---|
| `lean/refine/AspisRRSalt18Score.lean` | `cc674c53db2951f3a0f791597a184fc6e0a92da3a8b5b06dba3ffe6cdec0f7a4` | `rr-salt-r18-score-a1` | 1 | 2.19 s | 4773776 | 0 | unavailable |
| `lean/refine/AspisRRSalt18Score.lean` | `39ca44002a9cb201cac96ca2edcde3d307606f7225b3e9a59d8662ebf73d4b3b` | `rr-salt-r18-score-a2` | 1 | 2.17 s | 4779340 | 0 | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| `lean/refine/AspisRRSalt18Score.lean` | `09c232d63eb5824f8726ca15ff6f31f5e5c11c08bd0cf26e8e457b51d059063f` | `rr-salt-r18-score-a3` | 0 | 2.10 s | 4789356 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/refine/AspisRRSalt18Charge.lean` | `737710c0a18f59867ebee2c3b66779b048225a20983c5c0c2242a0ea4f61fc25` | `rr-salt-r18-charge-a1` | 1 | 2.02 s | 4772992 | 0 | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| `lean/refine/AspisRRSalt18Charge.lean` | `55b55376839f55ed20b40013d6479183b743165cddd2d0f379154e4ed2d2cb87` | `rr-salt-r18-charge-a2` | 0 | 1.93 s | 4789648 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/refine/AspisRRSalt18Average.lean` | `3944381bed4e87156ef6aa877d46903410376a892a20a91ed6e17477de78d1d9` | `rr-salt-r18-average-a1` | 0 | 1.81 s | 4787136 | 0 | `[propext, Classical.choice, Quot.sound]` |

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
