# BORROW-FIX round 81 — checkpoint join remains open

Status: target not yet established. No new theorem or compile is claimed in this round.

The latest handoff is [round 80](BORROW-FIX-ROUND80-20261118.md). Its `checkpoint_lane_sequence80` proves the individual lane check under master binding, lane order, and capacity conditions. It does not establish the eight-lane planner, the encoders, or a successful handler. Its source-matching compile and axiom output are recorded in [round 80's receipts](BORROW-FIX-ROUND80-20261118-evidence/COMPILES.json).

Inspection of the emitted pure planner identifies the remaining control-flow obligations: initial master validation, the full lane mask and root canonicality; eight ordered lane checks; the lane-progress test when a previous checkpoint exists; the checked increment; and validation of the updated master. On the first-checkpoint branch the progress test is skipped, but the updated master is still validated. `plan_checkpoint57` and `plan_value60` extract properties from a successful plan; they do not prove success. The checkpoint address, fresh-PDA selection and both encoders must also succeed on the same table before the handler pieces can be joined. No counterexample is asserted.

## Item 31 scope

`checkpoint_run_success77` is not established. The wire, table gates, payer, decoder, master, planning, reuse, zeroed validation and writes have not been joined. `joint_load64` consequently still requires a successful checkpoint run and its remaining observations; the later withdrawal stages have not been composed over the same table. Item 31 remains suspended. Owner item 32 adopts row R, and item 33 adopts the array rows; no new use of either is claimed here.

The next deliverable is positive planning and encoding on the table premises, followed by the handler join, and only then the composed withdrawal witness. The X21 ordered reference path from round 80 is preserved in [LEAN-PATH.txt](BORROW-FIX-ROUND81-20261118-evidence/LEAN-PATH.txt); no compile was launched in this round. No background job was started.

landing check exits 0.

Status: target not yet established.
