# Fresh soundness run — in progress

The manifest at source commit `49c0432bbb56524949b3946ec35b2cdec7ce020c`
contains 3,120 project modules. They were staged from Git objects, each
SHA-256 verified locally, and the generated order has no unresolved imports
or cycles. The archive was copied to an initially absent WORK; the runner
verifies every source hash again on the host before compilation.

The manifest's rows for `AspisX1.Funs` (SHA-256
`7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3`)
and `AspisX1.Types` (`83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40`)
select the previous pin's verifier emission, the one against which the landed
theorem was compiled. This does not check the newer item-29 emission.

The only non-repository proof dependency is BASE_ROOT, built from public pins
by the landing lead's base recipe; the specified Lean toolchain and shared host
slot wrapper provide execution. The Lean version is `Lean (version
4.36.0-rc2, x86_64-unknown-linux-gnu, commit
b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, Release)`. The ordered search path
is `WORK/objs`, `BASE_ROOT/.lake/build/lib/lean`, then
`BASE_ROOT/.lake/packages/<name>/.lake/build/lib/lean` for `mathlib`,
`batteries`, `aesop`, `Qq`, `plausible`, `proofwidgets`, `importGraph`, and
`LeanSearchClient`, in that order. Lean's own toolchain sysroot is implicit.
No lane overlay is on the search path.

At launch the host had approximately 71 GiB free. The detached driver starts
with the first 25 modules and the dependency cone of `AspisX1.Types`; it starts
the full order only if smoke succeeds. It stops on the first failure or below
64 GiB at a disk check. Smoke passed, including `AspisX1.Types`, and the full run started. At the
latest observed checkpoint, 138 modules had succeeded and none had failed;
the sum of their recorded compile times was 337.764 seconds and maximum
process RSS was 4,194,896 KiB. `RECEIPTS-SNAPSHOT.json` contains the short
receipts available at that checkpoint; the host retains the live ledger. The five axiom and statement queries remain
pending until the run finishes. No axioms result is claimed yet.

This run cannot establish the base recipe's provenance or correctness, a
newer verifier emission, runtime behavior, or soundness beyond the statements
and dependencies actually checked by Lean. It is a tooling record, not a new
proof.
