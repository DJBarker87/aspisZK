# Gate (v) with cross-program calls as path steps, on the pin's gate-run emission

Status: target not yet established. A tool record.

- The consolidated driver (`host-final/`) now includes Y3's patch `g5-calls-on-g5.patch`
  (`y3-writeorder/patches/`). The patch applied cleanly. The driver's note line now reads "calls as path steps".
- It is installed on the host as `W/x7/bin` by rename. The driver without calls is kept as
  `W/x7/bin.pre-calls-20261115`, and the earlier one as `W/x7/bin.pre-final-20261115`.
- `run.sh`: the patched gate (v) on the pin's gate-run emission (`W/y1/final/runs/pin-677d4b17d78`, aspis-next
  677d4b17d78, verifier Funs.lean 69cebbeb…, Pool 0d92e6ef…). Host scope LEAD-g5calls-pin-1, 2 GiB cap: exit 0, wall
  2:03, peak RSS 209,604 kB.
- Result: pass for both programs (`v-writeorder-seq-calls-{verifier,pool}.txt`). Lane Y3's own host run Y3C-calls-1
  gave the same on the byte-identical 80a44547ef4 emission and on four earlier emissions. Its plants (call moves CI,
  CC, CD and CS; write reorderings M1 to M5 and V1 to V5) are detected, and the rename controls pass.
- Limits, recorded with the lead's answers in `y3-writeorder/README.md` section 10.7: call amounts and the verifier
  call's full account list are compared dynamically only (lane F2's fixtures, Stream C's handler tests).
