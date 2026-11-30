Resume on codex/pv-audit-20261130 in this worktree; only writer. Read
V1CLOSE-RESULT.md and LEDGER.tsv first. Read sprint-common and current notes.
No v1close-specific lead-notes file is named or present; ms-LEAD-NOTES.md has
an explicit V1 dependency ruling and was read in round 1.

Round 1 ends with all 29 authored Lean files compiled. j057 is the round's
combined axioms audit (59 new declarations); j024's 38 previous declarations
are reused. 57/300 compiles used. No host scope remains active. Do not recompile
unchanged files. Source revision 3c4b40717fe0638d6cd009c255cb377a2ffdee9d;
subsequent commits contain receipts/manifest/report only.

FIRST UNFINISHED STEP: finish the TC/TR visible-reader law on entering calls.
The original first step (finite pre-witness builder and raw-data normalization)
is now compiled, so do not repeat it. Details and exact residuals:

1. Public normalization and common address carriers are available:
   - V1NormalizeData: raw data.variant/data.store and original coins are erased
     by exact labelled-tree/native-program equalities after withCoins50.
   - V1WitnessPrelude/Suffix/Call: exact byte-witness erasure of all queries,
     results and retries under ByteWitnessSafe. This does NOT erase pre columns.
   - V1PublicI52.installed_byteWitnessSafe discharges those conditions for I52
     using the original all-true allocation premise. publicI52 is a fixed
     PublicView -> Columns F 10 -> CallInputs21 builder; the selected pre is not
     a carrier parameter. The witness universe is ALL finite column arrays.
   - V1AllocationBinding.publicI52_canonical_total and publicI52_addresses_total
     cover arbitrary callbacks satisfying the headline's original totality
     premises, by functional extensionality to the fixed-true callbacks.
   - V1InstalledCarriers instantiates the public address/observation unions and
     embeds the unnormalized fixed-allocation call's addresses injectively by
     bytes. Both witnesses have one common public anchor.
   - V1NativeNormalize.canonicalCall_native preserves the full native
     publication AND replay log for every hash and every outcome. Finite-support
     encoding and the two-phase observer transport are not yet composed.

2. The J sampler is no longer a missing dependency:
   V1PublicJoint.joint42_public_law proves equality of the ENTIRE pushforward
   law, including none, to publicJoint on the fixed ReceivedTape18 42750 8192.
   Hypotheses are publicPrecheck(pubView s store)=true and publicEntry(view,pc).
   Both are public-view predicates; precheck_public and entry_public prove the
   bindings. It reuses cover_lower44/cover_upper44 and jTape_bijective43.
   joint42_failure_public is the exact scalar used by attemptLaw32.
   early_coverage_public proves coverage of both initial challenges with the
   same public predicates, without a private-validity premise.

3. The initial non-entry branch is also complete at baseline level:
   V1TerminalBaseline.baseline_public_terminal states exact equality of
   baselineInput62 for every raw observation event to terminalSimLaw(view,pc)
   when NOT publicEntry. It does not need the twenty premises. It handles the
   first entropy/reservation terminal and all later attempts vanish by the
   compiled V1TerminalLaw.callLaw_first_point lemma.
   This branch theorem is not the full baseline_public theorem.

4. Main residual: continuing/publishing TC and TR readers.
   V1ChallengeFootprint.challenge_law_of_coverage gives the complete challenge
   law on the fixed reads40 footprint under CoversChallenge p. It needs only
   those coordinates, not equality of whole covers. The generic uniform
   coordinate restriction is V1UniformCoordinates.push_uniform_coordinates.
   HOWEVER CoversChallenge for every entering admissible source call has NOT
   been proved and is not an acceptable new headline assumption. It can be
   stronger than necessary when a fixed early guard always refuses: later
   coordinates are then unobservable. Split the early-refusal/continuation
   cases, or prove only visible-law invariance, rather than hiding this premise.
   reads40_cover is an existing conditional theorem from a reached publishing
   Stage27 and Glob38; it does not establish that such a path exists. Existing
   PPath/roleSet lemmas (ComposeInstance44P, ComposeFinalWk-n) can establish
   static coverage symbolically. Do not normalize an actual stream/tree.
   A prospective split: helper-clear path, arithmetic checks from the existing
   material-degree/cube premises, then public earlyGuard refusal/continuation.
   No helper-clear-existence or arbitrary successful-path theorem was found or
   proved in this round. The TR publication/replay coordinates need their own
   restriction/coverage argument; challenge law alone does not cover them.

5. The full B target still needs a simLaw taking only PublicView, fixed public
   protocol data, fresh coins/common oracle and event/observer. Prove the
   baseline normalization/carrier transport, then cross-pre equality of the
   visible law. Do NOT put a private cover/callback/pre into PublicView. Do NOT
   define the simulator by a selected private witness. A fixed common wallet
   law is required: independent product/min-entropy premises do not identify
   two distributions. No full simLaw or baseline_public is declared yet.

6. Carrier/observer transport can proceed independently: inspect the current
   ms-carriers branch (read only), particularly CarrierTransport,
   ObserverRestriction, AdaptiveAspisCarriers.native_union, UnionApprox and
   UnionHit. Copy required sources with exact provenance before importing any
   objects, or mirror their pure constructions as V1PublicCarriers already
   does. Its AdaptiveAspisPublicProof retains BaselinePublic as an assumption;
   it has NOT solved our law factorization. Keep that boundary explicit.
   The normalized observation union is defined, but original observation-
   support normalization and arbitrary union-carrier observer transport remain.
   Full semantic Publication can be retained in an observation union even
   though Publication itself is not a Fintype; when applying the old headline,
   supply a lossless finite publication encoding over the entire public family,
   not the previous fixed-payment-only support.

7. C remains: derive privacy_one_spend_simulated with unchanged bound and
   privacy_one_spend_two_witness plus doubled 100-bit corollary from one common
   law, both calls' twenty premises, shared protocol functions and shared
   wallet law. Use V1TwoWitnessCore only for the numerical triangle. Print
   axioms on all actual requested headline declarations. Do not rename a
   conditional/core theorem or assume baseline equality as a substitute.

8. D's fixed-payment full-publication theorem and both exact audit controls
   remain compiled and reused. Integrate them with B/C's new statement and
   common full-publication support. FIXED-PROTOCOL.md and HYPOTHESES.md retain
   all original premises and limitations. C1/runtime refinement is still open.

9. E: selected closure currently 4444 modules with no missing/stale sources.
   The archival checker still sees four existing duplicate names; the selected
   compiler path is unambiguous. Never edit/delete selected or emitted sources.
   Rebuild manifests only after further Lean source changes. tools/clean_replay.py
   is prepared but not run. Archive EVERY REPLAY-ORDER.tsv source into the pinned
   host revision tree, check hashes, then launch ONE empty-object replay only
   after B/C and focused targets are green. No project cache may supply objects
   during that replay. Do not run the unchanged old full regression.

Host lane: project-offloads/codex-pv-v1close/. Existing objects are reused by
reference. tools/submit_focused.py takes label/module and BUILD_SSH from the
live environment; it uploads committed evidence and launches host_probe.py.
Start with next unused label j058. At most two scopes at once; all Lean targets
are turn.sh-admitted 5G/6G/no-swap, -j1 -M5000 -DElab.async=false, 120-second
focused timeout. Keep host identities out of files. No pushes/wallet activity.

Resource lessons: j043 timed out after a generic try-rfl descended into native
replayLogX; it was split into V1NativeEmitInputs with explicit outcome cases,
then V1NativeNormalize. j048/j052 succeed at the original limits. j044's
concrete challenge-law application needed opaque decoder/footprint and the
local subtype-instance protection; j045 succeeds. The terminal baseline needs
the original Subtype.instDecidableEq enabled, matching the imported baseline's
Fintype. Do not globally change these local settings. ATTEMPTS.md records every
failed local step and replacement; no source is left uncompilable.
