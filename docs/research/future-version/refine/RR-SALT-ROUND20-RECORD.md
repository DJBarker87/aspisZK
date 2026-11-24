# RR-SALT round 20: END-observed charge and whole-oracle average

Proved: round 18's charge is determined by the END observation, and its seed-averaged lazy END score has the round 16 bound. The terminal mass is reduced to a hidden-label window event on the same observation. Open: a numerical terminal-arm bound, RR_end_R3, and the endpoint size table. These are model theorems, not source refinements.

Obligation note: advances RR obligations 13 and 15 through the END score transport and terminal-event reduction; neither is closed. Obligation 14 is not closed here.

## Statements and scope

* `charge_agrees_on_end_log` (lean/refine/AspisRRSalt20Replay.lean:17): for any `n`, `D`, `C`, decoder `dec`, seed vector `t`, and oracles `H`, `J`, if every pair `e` in `(run H (genR3 D (tapeOf t) C dec)).1` satisfies `J e.1 = e.2`, then `charge D C t J = charge D C t H`. The sole hypothesis is agreement on the actual END log; it is a replay condition, not a restriction on adversary behavior. The separate `NodeHitCall` lazy computation depends only on the reconstructed view, history and cache.
* `observedCharge_run` (lean/refine/AspisRRSalt20Average.lean:22): for all `D`, `C`, `dec`, `t`, and `H`, `observedCharge D C t (run H (genR3 D (tapeOf t) C dec)) = charge D C t H`. There are no hypotheses; `observedCharge` evaluates charge at the oracle reconstructed from the observation's log. It establishes the observation-level representation and does not assert that individual stage outcomes are observed.
* `whole_oracle_average` (lean/refine/AspisRRSalt20Whole.lean:24): for all `D`, `C`, `dec`, `Qv`, if `D.tag ≠ 16` and every oracle and seed vector gives the view before call `m` length at most `Qv m`, then
  `mean (fun t => lazyMean (Round104.materialize (genR3 D (tapeOf t) C dec)) emptyTable (fun r => observedCharge D C t r.2)) ≤ choose (8*n) 2/(2^256-1) + ∑ m, 8*Qv m/(2^256-1) + ∑ m, nhCall (Qv m+6291457)`.
  The tag is the existing tree-grammar condition and the view bound is a query-count budget. The non-injective seed branch is included and charged; seed injectivity is used only within the pre-sampling proof. This is a whole lazy-oracle average of the round 18 charge, not yet a bound on the full endpoint.
* `terminal_mass_window` (lean/refine/AspisRRSalt20Terminal.lean:16): for all `D`, `C`, `dec`, `tape`, `Round154.mass (genR3 D tape C dec) (Round164.TerminalArm dec)` is at most `Round154.mass (genR3 D tape C dec) (fun z => ∃ id, Round153.HonestLabelWindow Round153.byteCandidates (fun _ _ => Round132.shownFor z.2.2.2 id) (Round164.terminalView dec z))`. There are no hypotheses. It uses the actual END observation and does not restrict submitted or queried bytes. It is a mass reduction, not a numerical estimate.

## Endpoint and stopping point

The quantitative terminal arm remains open: the window event needs an adaptive hidden-label law and publication/cache transport for the variable stopping attempt and all three families, together with a genR3 hidden-label census and compression-window budget. Round 160's `salt_log_law` pre-samples fixed derivation addresses; hidden-label addresses depend on the salt answers, so it does not itself supply that adaptive law. The stored arm of `MissingLabelSHA2` is distinct; the terminal-only endpoint avoids its unproved routing condition.

For the round 224 endpoint the genN-specific ingredients needing genR3 shape proofs or verified generic replacements are `freshChainBound_of_budget`, `refBudget_of_comp`, `proverFirstPaid_prodNM`, `freshKS_N_mean_G` and `mean_freshKS_N_G`, `genN_entry_class_vis`, `honest_read_forged_binding_vis`, `exp_prodN`, and `reused_transport`; the fresh-salt inventory, outside/seed-touch accounting, collision and duplicate censuses, sampler/read budgets, and endpoint composition must also be connected to genR3. Round 20 does not establish those connections. The requested quantitative terminal bound, RR_end_R3 and four-point size table therefore remain open; no partial charge sheet is presented as the endpoint table.

## Validation

The four successful focused compiles, their source hashes, source revision, timing, peak RSS, swap, caps, ordered LEAN_PATH and axiom audits are in `RR-SALT-ROUND20-RECEIPTS.json`. The committed path-list is `RR-SALT-ROUND16-LEAN-PATH.txt`. Existing dependency objects were reused. Earlier failed development attempts had source errors or an unavailable executable; the successful attempts used corrected sources or environment.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
