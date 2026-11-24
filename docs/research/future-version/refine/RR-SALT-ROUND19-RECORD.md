# RR-SALT round 19: receipt recovery and open transport

Proved in this round: no new theorem. Recovered the three round 18 clean compile receipts and recorded them in `RR-SALT-ROUND18-RECEIPTS.json`; their source hashes match the committed modules. The lazy-score transport, quantitative terminal arm, `RR_end_R3`, and size table remain open.

Obligation note: the intended score transport advances RR obligation 15, and the terminal arm advances obligation 13. Neither is closed here; obligation 14 is not closed here.

The stopping point is item 1. `installed_charge_eq` is a pointwise equality on a completed oracle and `genR3_event_presampling` is an equality for a score of the END observation. The definition of `NodeHitCall` contains a separate lazy stage computation from the pre-call history and cache. An explicit construction and proof connecting that charge to a score of the same lazy END execution is still needed. `salt_log_law` establishes pre-sampling for the duplicate event on the END experiment; it does not establish this score attachment. The finite-background bound therefore is not claimed as the whole-oracle lazy bound. No new hypothesis on submissions or query values is introduced.

Item 2 was not reached. The endpoint ingredients needing genR3-shaped proofs or verified generic replacements include `proverFirstPaid_prodNM`, `freshKS_N_mean_G`, `mean_freshKS_N_G`, `genN_entry_class_vis`, `honest_read_forged_binding_vis`, `exp_prodN`, `reused_transport`, and `refBudget_of_comp`. The label-window kernel and stored-arm issued-read attachment also need the corresponding experiment transport. This is an inventory of identified work, not a claim that the list is exhaustive. `MissingLabelSHA2` has both the stored-label and terminal-preimage arms; the existing terminal inclusion alone is not a quantitative bound.

Item 3 was not reached. No endpoint size table is claimed. Out of scope: the real program; any bit figure.

No compile was launched in this round. The recovered round 18 evidence uses the existing host receipts, with no unchanged replay. Landing check exits 0.

Status: target not yet established.
