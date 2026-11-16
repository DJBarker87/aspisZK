Status: target not yet established. Tool record, nothing proved.

Proposed addition to ASPIS-PIN-RULES section 3 (proposal only; pin documents unchanged):

After the existing X7 emission and raw-emission gates, and before using a joint
verifier/Pool environment, run `W/x7/bin/fv_package_joint.sh W/x7/runs/<label>`
with a fresh `X21-…` attempt prefix. Require its successful completion record in
`<label>/joint/gates.json`: packaged-source reconstruction/coverage/type gates,
raw-input preservation, and a joint import of AspisX1.Funs and AspisX2.Funs with
exit 0 and zero errors. Compile the joint modules against `W/x20/aeneas-objs`
using the recorded package paths and the per-module recipe
`lean -j1 -M7000 -DElab.async=false`, each through `fv_slot.sh`; never use lake
or mix proof objects built against the old x3 library cache into this environment.
Retain raw emission files unchanged and record the input, source and object
hashes and all scope receipts. This packaging step does not replace any existing
emission gate or authorize a proof-lane switchover.

This installed version admits only the exact raw Lean files and externals tables
covered by X19's retained type/provenance audit, checked by SHA-256 before packaging.
Any changed raw file or externals table requires a new reviewed audit and an
explicit update to this gate's input record before packaging can be accepted.
An existing joint directory is refused; use a fresh run copy for a diagnostic
rerun. A `--package-only` invocation is diagnostic and never gate completion.
