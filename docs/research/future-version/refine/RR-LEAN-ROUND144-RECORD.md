# Round 144 — STOP at the arbitrary-prefix suffix statement

The literal request to re-prove round142.suffix_oracle on the revised events
is false with that theorem's existing arbitrary-D quantifier and unchanged
conclusion. AspisRR144SharedObstruction.lean compiles the counterexample and
the negation of the full universal statement. This is the requested STOP
at item (1), not completion of the revised chain. Obligation 12 stays OPEN.
Status: target not yet established.

## Scope of the finding

Round142.suffix_oracle accepts EVERY prefix table D, not only tables obtained
from eval H pre. Its conclusion retains D's value on the entire domain of D.
The round142 record explicitly permits D to disagree with H. Its old no-PreAny
premise prevents the honest program from reading even a shared D address.
After excluding shared asks, this prevention is gone. Both honest interpreters
read H on a shared RENEW, and replay writes H over D. Thus the old conclusion
is false if the overwritten shared D entry disagrees with H.

The smallest compiled instance has Unit addresses, Bool answers, a single
RENEW ask, shared everywhere, H()=false and D()=some true. Revised Alias and
PreAny are both false. Both honest views are ([((),false)],some false).
Completing replay D honestLog H returns false at (). The unchanged claimed
suffix oracle returns true at (). Failure mass over an independent uniform
one-cell tape is exactly 1; revised Bad mass is exactly 0. The counterexample
has no Prop hypotheses. It already uses the existing renew-only special case,
so adding MEMO or transcript-dependent modes cannot repair that universal claim.

This DOES NOT refute the actual-prefix experiment or the accepted round143
sampling law. For D = cache (eval H pre).log, every populated entry equals H.
The same one-read genuine-prefix fixture compiles with arbitrary H and tape:
old Bad mass 1, revised Bad mass 0, honest interpreters equal, and the suffix
formula equal. The two fixtures intentionally distinguish an arbitrary table
from a realizable baseline prefix; they are not incompatible satisfiers used
to claim one joint theorem.

A repair can either (a) state suffix_oracle for an actual retained prefix,
proving its consistency from eval, or (b) correct its shared-coordinate branch
for arbitrary D, or (c) explicitly add shared-prefix consistency. None of these
repairs is silently substituted for the arbitrary-D statement here. In
particular a new consistency premise would be a real quantifier restriction,
although it is derivable in the actual game. The next deliverable should use
(a), or prove (b) and specialize it to the actual prefix, then finish (1)/(4)
before MEMO and adaptive modes. No actual-game probability bound is claimed.

## Provenance and required reading

Initial branch aspis/rr-lean-20261116; merged origin/future-version FIRST:
merge 81da63459add209529dfa9b0f05ce79745fddee8,
target de8df42e39c96efe08361bdff1cff545074d6838. No conflict.
Read /Users/dominic/ZK/AGENTS.md completely, including security sections 1–8;
the full lead reviews of rounds142 and143 at the end of RR-LEAN-ROUND21.md;
all five round142 and all six round143 Lean files and their full records.
Read the privacy lead's external RR-FRESHTAPE-NOTES.txt read-only. It was
neither edited nor copied into git. Read with git show, never import,
codex/pv-ptheory-20261118:lean/PrivacyGame5.lean: the per-node Tree mode,
fresh, and the adjoining cached/shared semantics. Its cached_fresh_safe has
explicit completed-cache/shared consistency invariants; it does not justify
the false arbitrary-D suffix conclusion without them.

The initial merge commit was made before the first df check, contrary to the
requested before-EVERY-commit ordering. This procedural miss is recorded.
The first subsequent check and every source/record commit check showed
164 GiB available, well above 5 GiB. No key, wallet, account, funds or authority
was deleted or otherwise changed. Client, Rust, pinned emission and libraries
are unchanged. No concrete source-refinement claim is made.

## Statements and hypotheses

RR-LEAN-ROUND144-STATEMENTS.md preserves the FULL source, including every
binder, definition and statement, with file:line references and SHA256.
All statements are MODEL theorems. No source-helper, refinement or composed
security result is established. The new candidate event/Alias/PreAny exclude
shared renewing asks and supersede round142's events only within this STOP's
statements. No old definition or theorem has been edited or withdrawn.
The interpreter remains exactly round142's fixed RENEW/CACHE interpreter.

- Shared.suffix_counterexample (:65): the conjunction of both revised
  excluded events, whole honest-view equality, actual suffix=false and
  claimed suffix=true. No hypotheses.
- Shared.suffix_statement_false (:74): negation of ArbitraryPrefixSuffix
  specialized to Unit/Bool/Bool. This definition (:35) copies ALL binders,
  the two no-event premises and the exact conclusion of round142.suffix_oracle,
  changing only its events. No hypotheses in the negation theorem.
- Shared.counterexample_masses (:85): failure mass1 and Bad mass0 on the
  same finite independent tape space. No hypotheses.
- Shared.genuine_prefix_point (:99): arbitrary baseline/tape are DATA;
  D is DEFINED as the full cache of eval base ask, not supplied as a premise.
  Old Bad holds, new Bad does not, and honest/suffix equalities both hold.
- Shared.genuine_prefix_masses (:112): old Bad mass1, revised Bad mass0,
  averaging independently over a uniform baseline and a one-cell tape.
  No hypotheses.
- round140_collision (:128): literal Round140.honest and tape0 still satisfy
  the revised non-shared Alias. No hypotheses.
- round143_violators (:135): reuses by APPLICATION the three accepted
  diagnostics, with their full masses: independent suffix 0 versus 1/4;
  dropped prefix 1 versus 1/2; unnormalized weight2 gives 2 > 0+1.
  No hypotheses. This is reuse of the old statements, not a claimed mode lift.

Typeclasses on the generic candidate definitions are only decidable address
equality. All diagnostic instances are finite/nonempty Unit and Bool.
No structure, contract, new axiom, conclusion-bearing hypothesis or probability
assumption was introduced. Seven public #print axioms audits show exactly
propext, Classical.choice, Quot.sound. Full output is in the receipt.

## Validation and receipts

One smallest changed module, one compile, no failed attempt and no unchanged
rerun. Exact-source revision 610b4c66d6713ccd5cc3d9f523f9a2996d27d657;
SHA256 5479469f94382a2d9717e7f7a61d0b145f6f2a9968bc9ced4db89d3941c958bb.
Attempt rr-r144-shared-stop-1, exit0, wall1.43s, peak RSS1942296 KiB,
swaps0. The two unused simp-argument warnings are recorded and do not affect
the theorem statements. No proof source was changed after compilation.

RR-LEAN-ROUND144-RECEIPTS.json preserves the actual command, exact X20
LEAN_PATH, source git revision, hash, admission, cap, memory events, exit,
wall time, peak RSS, swaps and complete stdout/axiom results. The collector
only reads existing receipts/history and emits statements; it launches no Lean.
Every revision field is a git revision, not a descriptive label.

Command: FV_CAP_G=8 bash W/fv_slot.sh rr-r144-shared-stop-1 120
bash W/p0/rr/rr50-compile.sh AspisRR144SharedObstruction 610b4c66d67.
The script runs lean -j1 -M7000 -DElab.async=false with rr/objs-x20 FIRST,
then exactly rebuild-x20/final/lean_path_verifier_bind.txt. HOLD checked
immediately before launch and again in the compile script; no HOLD present.
One lane scope at a time. MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0;
admission reports other reservations and safe available memory. No cgroup
high/max/OOM events. No missing object encountered; nothing rebuilt.
Task source/object writes were confined to W/p0/rr, staged .new then renamed;
the mandated fv_slot.sh itself writes its fixed W/receipts directory.
No retired overlay, object tree copy, local compile, package replay,
Rust/Aeneas/SBF job or cap escalation occurred.

## Exact stopping point and open obligations

STOP at item(1)'s request for the unchanged arbitrary-D suffix statement.
The genuine-prefix shared witness is complete, as is the arbitrary-D
counterexample. The generic revised hop12 induction is not claimed here.
Items(2), (3), (4) are NOT delivered; neither falsity nor truth of their full
revised forms is claimed. No MEMO/answer-dependent interpreter, Valid/plain
bridge, joint extended satisfier, first-touch MEMO violator or CACHE-before-MEMO
violator has been manufactured or omitted while claiming completion. They
remain required after repair of the named suffix subclaim. The required
round140 and round143 historical diagnostics were rechecked by compilation
and application as described above.

Out of scope: the lift of round141 Hit and first-touch to moded programs;
bounds on Alias/PreAny; concrete client, Bytes-domain and constants attachment;
obligations11/13; joins; endpoint. No probability bound on any event is claimed.
Obligation12 stays OPEN. Status: target not yet established.

## Landing review

Ran review_landing.py HEAD origin/future-version on
07f46a4e733464ab0bca6ff864269c1b18b3922f against
1ca5f71a7925806dd97b0953db4390ae2606098b: exit0, wall0.516983s.
Full exact output: RR-LEAN-ROUND144-LANDING.json. One of one committed Lean
sources has a clean exact-source X20 compile. No unsound constructs, raised
limits, missing hashes, successful-source sorryAx, co-author lines or outside
paths. The only non-additive path is the authorized master record append.
No X21/Pool credit is sought. The shared tracking ref advanced during work;
its newer lead/record changes do not alter the RR Lean dependencies or X20
environment used here. Trial merge conflict-free. This final record/landing
commit changes no validated Lean source; no unchanged compile was rerun.
Final Mac disk check:164GiB available. Status: target not yet established.
