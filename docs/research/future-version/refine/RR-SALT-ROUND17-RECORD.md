# RR-SALT round 17: finite product and genR3 pre-sampling

Proved: finite-oracle product decomposition, a finite-background average of the round 16 bound, exact pre-sampling of all derivation addresses on the chronological `genR3` END experiment for distinct seeds, and pointwise terminal-preimage inclusion on that experiment. Open: equality of the installed-table lazy score with `TotR3`, the uniform-oracle bound for that score, the quantitative terminal-arm bound, the `genR3` END endpoint, and its complete size table. These are model theorems, not source refinements. No earlier premise or theorem was changed.

Obligation note: advances RR obligation 15 by instantiating pre-sampling on the `genR3` END experiment. The terminal inclusion is a step toward obligation 13's endpoint attachment; neither obligation is closed. Obligation 14 is not closed here.

## Statements and scope

* `finite_oracle_product` (`AspisRRSalt17Product.lean:28`): for finite address and answer types `I`, `A`, nonempty `A`, any finite set `reserved` and any rational score `f : (I → A) → ℚ`,
  `mean f = mean (fun H => mean (fun v => f (splice reserved H v)))`.
  The `Fintype`, `DecidableEq I`, and `Nonempty A` instances support the finite uniform distributions. The unrestricted score can inspect every coordinate. This does not make the infinite byte-string oracle a finite type.
* `combined_finite_background` (`AspisRRSalt17Product.lean:39`): for every finite nonempty type `B`, every family `Hs : B → Bytes → State`, `D`, `C`, tag `D.tag ≠ 16`, and view budget `Qv` valid for every oracle and tape,
  `mean_t mean_b mean_w TotR3 D C (Hs b) t w ≤ choose (8*n) 2/(2^256-1) + ∑ m, 8*Qv m/(2^256-1) + ∑ m, nhCall (Qv m+6291457)`.
  The tag is the tree-grammar condition from round 16; the only campaign premise is the stated query-count/view-length budget. This is an arbitrary finite mixture, not the full lazy oracle law.
* `genR3_event_presampling` (`AspisRRSalt17Lazy.lean:27`): for every `D`, `C`, decoder `dec`, seed vector `t`, and observation event `E`, if `Function.Injective t` then
  `Round154.mass (genR3 D (tapeOf t) C dec) E = mean (fun values => lazyMean (Round104.materialize (genR3 D (tapeOf t) C dec)) (Round102.install (derivAddress D t) values emptyTable) (fun r => if E r.2 then 1 else 0))`.
  `derivAddress` enumerates all call, stage, leaf derivation addresses via `Fintype.equivFin`. Seed injectivity proves their distinctness; it is a condition on this equality, not an adversary restriction. Its complement is charged by round 16's seed-collision term. The equality covers every event including publication and verifier observations, without claiming post-publication independence. It instantiates round 164's event law, generalizing round 160's duplicate-event law. It does not identify this installed-table score with `TotR3`.
* `genR3_terminal_inclusion` (`AspisRRSalt17Terminal.lean:19`): for every `D`, `C`, decoder, tape and oracle, writing `z = run H (genR3 D tape C dec)`, `Round56.Semantic dec z (fun p _ kind v id tree => Round64.PreimageAt dec z p kind v id tree)` implies `∃ id, Round133.HiddenLabelQuery (Round133.terminalReads dec z) (fun _ => Round133.honestFor z id) (fun _ => Round132.shownFor z.2.2.2 id)`.
  The premise is the terminal arm event, not a constraint on the adversary. The result is pointwise inclusion, with same-instance inventory and visibility; it is not the missing quantitative terminal-arm bound. The stored arm of `MissingLabelSHA2` is distinct and is not routed by this theorem.

## Endpoint attachment and stop

In `RR_end_N_comp_G`, the `threeTermN` term prices the fresh-label window kernel. The following per-call sum carries the terminal-chain freshness costs including NodeHit, salt duplicate and alias terms. The later `∑ m, (Qv m + KK * Qv m)/2^256` is the `genN` outside/seed-touch bound, and `choose n 2 / 2^256` is its seed-collision charge. These are `genN` quantities; replacing them mechanically by the round 16 charge sheet has not been proved to cover the consumer's events. Round 16's seed, touch and NodeHit bounds are not by themselves a replacement for the label-window kernel, salt-duplicate and alias charges.

The next concrete step is a score-level law relating `Round102.install` and `ovAll` for `genR3`, including the log, view and `NodeHitCall`, with the non-injective seed branch accounted for. Then prove the label-window and terminal domination on `genR3` and establish its census and `FreshSaltInventory`. The `genN`-specific `proverFirstPaid_prodNM`, `freshKS_N_mean_G` / `mean_freshKS_N_G`, `genN_entry_class_vis`, `honest_read_forged_binding_vis`, `exp_prodN`, `reused_transport`, and `refBudget_of_comp` require corresponding `genR3`-shape proofs or verified generic replacements; the verifier-charge substitution must be carried through that FreshKS proof. No `RR_end_R3` theorem is claimed. The requested full endpoint size table is therefore not established; round 16's separately proved seed, touch and NodeHit figures remain in its record and must not be presented as the full endpoint.

## Validation receipts

Source revision `e80e203c50f37b6a09073cd109c59f8e80388fb4` plus the new sources. LEAN_PATH ordered relative to the lane workspace: `objs-x20`, `../rr/objs-x20`, followed by the ordered entries in `RR-SALT-ROUND16-LEAN-PATH.txt` starting with `../../p0/rebuild-x20/round8/out`. The committed path-list file SHA-256 is `ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2`. Cap for each: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. All listed `#print axioms`: `[propext, Classical.choice, Quot.sound]`.

| module path | source_sha256 | attempt | exit | wall | peak RSS KiB | swap |
|---|---|---|---|---|---:|---:|
| `lean/refine/AspisRRSalt17Product.lean` | `2aa3e4411f402c0339b978de4e6b7c3cca9b154e766ffb8b829717b020a4767e` | `rr-salt-r17-product-a2` | 0 | 1.81 s | 4789192 | 0 |
| `lean/refine/AspisRRSalt17Lazy.lean` | `26395e764758ea7c66bb24aa0638f16efe781594d415269265618836355bac58` | `rr-salt-r17-lazy-a1` | 0 | 1.76 s | 4785168 | 0 |
| `lean/refine/AspisRRSalt17Terminal.lean` | `040b28833b91ad7c4ee7e474d08c2bba75c7a57cda8e34afad688c05e420e80e` | `rr-salt-r17-terminal-a1` | 0 | 1.73 s | 4782108 | 0 |

The first product development attempt failed on missing namespace opens; the corrected source compiled. Existing dependency objects were reused.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
