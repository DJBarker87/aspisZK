# R33 model correction — phase 1 design record

Status: target not yet established.

15 November 2026; Lane R33, Stream A soundness lead zk-11. **Design only; nothing proved.**
Base: `210a12871afdff6b344e8a5db705489e4a62a99f`, branch
`aspis/r33-model-20261115`. No Lean/Rust edits, compilation, theorem printing,
axioms audit, host job, push or merge occurred in phase 1. Source inspection is
not theorem verification. All proposed Lean below is unelaborated design text.
The owner's review is the boundary before phase 2.

Read both the worktree AGENTS.md (build rules) and `/Users/dominic/ZK/AGENTS.md`.
The latter additionally contains security discipline sections 3, 4 and 8; these
sections are absent from this worktree's shorter AGENTS.md. Applied their rules
about complete statements, adaptive execution transport and reporting obligations.
No assumption has been discharged or new security theorem established here.
One scratch search was inadvertently written to `/tmp/r33-hits.txt`; it was moved
immediately into `quarantine/r33-search-scratch.txt`, with no deletion. All other
writes were within the worktree. The quarantined file is a source-search record.

## 1. Rust facts and dependency boundary

Read-only aspis-next HEAD:
`677d4b17d78c19f2841d8f564bea8f485e5591d4` (working tree clean when inspected).
Hereafter Rust line references are relative to that checkout. `one_tx.rs` means
`crates/aspis-r1-cost-probe/src/one_tx.rs`, **not** a similarly named program file.
This is source evidence at this head, not a claim about pinned executable bytes.

Relevant excerpts (some adjacent statements reflowed; Appendix C preserves exact numbered source) (`one_tx.rs:600–660`; intervening code omitted with gaps):

```rust
// 606–616
let geometry = QueryGeometry::for_range(&p.queries, 0, QUERIES)?;
let openings = &proof[compact::OFF_OPENINGS..compact::OFF_NODES];
let sums = fold_sums(openings, &p.queries, p.rho, &p.alpha, &g, &geometry, Hook::of(obs))?;
if sums.lhs1 != sums.rhs1 { return Err(Error::Query); }
let v = relation_view(proof)?;
let mut claim = finish_relation_round(v.round0, p.alpha[0], p.claim, 0)?;
claim = finish_relation_round(v.round1, p.alpha[1], claim, 1)?;
mark(obs, Phase::QueryPart(5, 0));
final_sumcheck_checks(&p, v.final_message, claim, sums.rhs2, &geometry, certificate, hash, Hook::of(obs))?;
// 624–628
fn final_sumcheck_checks<H: Digest32>(p: &Prepared, final_message: &[u8], claim: E, rhs2: E, geometry: &QueryGeometry, certificate: &[u8], hash: H, hook: Hook) -> Result<(), Error> {
    // The final sumcheck continues the opening transcript after rho; it does not start a new one.
    let mut t = Transcript::resume(hash, p.state);
    let lambda = t.scalar_k(ROW_CLAIMS, &claims_bytes(claim, rhs2));
    let (current, r) = final_rounds(&mut t, certificate, claim.add(rhs2.mul_qm31(lambda)))?;
// 642–646
    let combined = w_at.add(E::from_qm31(q_at.mul(lambda)));
    if f_at.mul(combined) != current { return Err(Error::Relation); }
    Ok(())
// 651–660
fn final_rounds<H: Digest32>(t: &mut Transcript<H>, certificate: &[u8], start: E) -> Result<(E, [K; 6]), Error> {
    let mut current = start;
    let mut r = [K::ZERO; 6];
    for b in 0..6 {
        let bytes = &certificate[64 * b..64 * b + 64]; let c0 = match
                 E::from_le_bytes(&bytes[..32]) { Some(v) => v, None => return Err(Error::Parse) }; let c2 = match
                 E::from_le_bytes(&bytes[32..]) { Some(v) => v, None => return Err(Error::Parse) };
        r[b] = t.scalar_k(ROW_ROUND + b as u8, bytes);
        // s(0) + s(1) = 2 c0 + c1 + c2 is the running claim.
        let c1 = current.sub(c0).sub(c0).sub(c2);
```

`claims_bytes` at 674–679 is exactly:

```rust
fn claims_bytes(claim: E, rhs2: E) -> [u8; 64] {
    let mut out = [0u8; 64];
    out[..32].copy_from_slice(&claim.to_le_bytes());
    out[32..].copy_from_slice(&rhs2.to_le_bytes());
    out
}
```

The current packed path also calls the same helper (`verify_hooked:930–947`),
using `&proof[format::OFF_CERTIFICATE..]`; the proof stores six certificate pairs,
not a row-33 pair. Merkle verification is last on this path (949–955). The older
`verify_with_certificate` path authenticates earlier (601–605). These paths must
not be conflated in an execution refinement.

Exact byte order: offsets 0–31 are claim; 32–63 are rhs2. Each wide value is eight
canonical M31 limbs, four little-endian bytes per limb. In
`crates/aspis-core/src/field/wide_exact.rs:238–249` the limb order is
`c0.c0.a, c0.c0.b, c0.c1.a, c0.c1.b, c1.c0.a, c1.c0.b, c1.c1.a, c1.c1.b`;
`to_le_bytes:276–281` writes each limb at `4*i..4*i+4`. No field-length prefix
occurs between these two values.

`crates/aspis-r1-cost-probe/src/transcript.rs:18–39` gives, with `s32 = p.state`:

1. `resume` copies the state and performs no hash.
2. Absorb at row 33: `a33 = s32 || 00 || c1 || 40 00 00 00 || claim_bytes || rhs2_bytes`.
   `c1` here is hex `0xa0 + 33`, **not** a polynomial coefficient; `40` is hex 64.
3. `u33 = H(a33)`, `block = H(u33 || 01)`.
4. Next state `s33 = H(u33 || 02)` (advance from the absorbed state, not from block).
5. `lambda = qm31_sample(block)`; the literal model lifts this K value to EW.
6. Only then read/parse the certificate halves for row 34 and absorb them. Each
   row 34–39 repeats absorb/squeeze/advance with label `0xc2..0xc7`.

Dependency trace: `verifier.rs:89–101` starts from verified semantic state
(rows 0–26); row 27 absorbs y1 and samples gamma, 28 absorbs inactive and samples
kappa, 29 absorbs round0 and samples alpha0; `second_alpha:79–82` absorbs folded
root plus round1 at 30 and samples alpha1; 31 absorbs final_message and samples
ordered queries, 32 absorbs empty bytes and samples rho, saving the advance
state. `prepared_claim` uses semantic values, y1, inactive, gamma powers and
kappa. `finish_relation_round:367–372` checks the boundary then evaluates its
polynomial; after the second call claim is `p1.eval alpha1`. `fold_sums:349–379`
uses openings, queries, rho, alpha, geometry and gamma powers; rhs2 is the cubic
at alpha1 of the second-fold sums, algebraically the rho-weighted sum of G_i.
The boundary checks can reject before row 33; no lambda or certificate value is
an input of claim/rhs2. **Confirmed for the intended two-fold path:** the row-33
bytes depend only on data represented in rows before 33 and challenges before
33. This does not mean they depend only on earlier *hash outputs*: proof payloads,
public data and parsing are also inputs. Authentication may occur later.
The one-fold variant has a different row schedule (`verifier.rs:95`); it is not
covered by the fixed 40-row claim without a separate correspondence.

The plan's correction at
`ASPIS-REFINEMENT-PLAN-20261114.md:1163–1178` supersedes its earlier loss proposal
at 1155. `gateA.py` is a read-only rational derivation reference: its
`aspis_terms(Q)` is `kappa(Q+1111) + Q*capMax + verifierCharge40 + 2^-126 + 2^-454`.
Its displayed constants imply about `0.1507 + 33*0.0283187 = 1.0852` times
`2^-100` if c=33. Phase 1 did not run that script or claim numerical/formal
closure. Preserve the RHS, including the collision argument Q+1111.

## 2. Inventory method and disposition

Appendix A inventories **all top-level declarations in all 91 local Lean
modules**, including unrelated modules as a conservative search superset.
It records file:line, declaration kind, current statement excerpt, module role
at row 33 and disposition. The module dependency counts come from parsing every
local `import` and taking reverse reachability, excluding the module itself;
external imports are boundaries. Both direct and transitive counts are given.
These are source-graph counts, not loaded-environment counts (the historical
loaded graph has 7,066 modules). Appendix B retains complete current theorem
headers for the execution-dependent module set, with precise after-statement
rules below; it is a statement audit, not a replay manifest.

Disposition: **C** = definition/statement needs an explicit edit or new local
execution counterpart; **R** = same written contract, re-prove against changed
execution/definitions (a different expanded theorem where the experiment changes);
**U** = unaffected mathematical or generic source statement, reuse existing
result by specialization. R is not a claim that recompilation will be trivial.
A generic lemma about arbitrary payloads may be U even inside a C module.

Particularly important boundaries:

- `AspisOneTxDecision:54–79` codec and canonicality stay general, including row 33.
  `FinalPart:95–110`, `verifyS:113`, `dV_aspis:174` consume a new transcript.
- `AspisAcceptanceLink:69–99` finalEvent/finalBad/bad, `AspisClassifier40:91–123`
  read33/readR/S33/SR, and `AspisCharge40:106–121` read33'/readR'/fin_le remain
  **permissive hypothetical-message** classifiers. Do not restrict the decoder
  to verifier-generated row-33 frames. Acceptance uses the derived one, but the
  attacker may query any framed pair. `AspisChecks:145–155` gets a derived-message
  equality; decode33 remains a reusable consequence/check, not a prover action.
- `AspisFinalSumcheckModel` lambdaBad and its cardinality, `lamBadSet`
  (`AspisAcceptanceAlgebra:168`) and `claim0:165` stay mathematical functions.
  Their claimS/rhs2 parameters are not evidence of who supplied the bytes.
- `AspisRows40Context:164` parse_row33, `AspisRows40FinalStarts:81` row33_one,
  Final/FinalByte/FinalDensity stay generic on arbitrary framed messages. Their
  hypotheses include freshness/table parsing where appropriate; apply them to
  the actual derived frame without claiming these hypotheses automatically.
- `AspisRowDensityQM31:61` capLambda, `AspisCharge40:102` finalCap,
  `AspisRowStarts40:99,238,251,260` rowCharge40/verifierCharge40/closed forms stay
  exactly unchanged. Re-prove the execution-level weighted bound, not constants.
- `LiteralTranscript.valid` is imported, absent from the local 91-module tree.
  The historical source inspected is
  `.../lean-literal-semantic-prefix-20261015/import-sources/R1LiteralTranscript.lean:45–50`:
  `.payload` requires `i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 30 ∧ i < 33`.
  Do not alter this imported R1 schedule. Local valid40 distinguishes submitted
  rows 34–39 from the internally generated row 33.
- `AspisRec40FinalShape.entry_message:49` is false at 33 after the correction;
  weaken its index range to exclude 33, and supply a separate derived-entry
  theorem. `LatePayload` / `LateLiteral` on **proofs** must start at 34. A proof
  with `.initial` at its ignored slot 33 must be allowed. Keep the row-35
  counterexample `finalDecodes_fails_initial:86`.

## 3. Concrete proposed model and implementation correspondence

Decision: keep the proof carrier `Nat → LiteralTranscript.Message` and the
40-row transcript carrier. The submitted function's slot 33 is **dead input**:
it is never sampled, checked for validity, decoded, or used by the extractor to
supply a row-33 pair. Thus an arbitrary attacker can output a constant placeholder
there with zero additional queries. `rs[33]` still exists, but it is the verifier's
own derived message and challenge/state, not the prover's slot 33. Certificates
remain at indices 34–39; terminal input remains pf 40. A dense 39-message carrier
would force unrelated carrier changes and is unnecessary. Prove invariance under
changing pf 33 on all executions, not merely accepted executions.

There is a real interface obstruction to a one-line patch:
`AspisRows40Protocol:169–170` uses `msg := fun pf i => pf i`, and its induction
at 198–203 shows that the generic FS2 transcript appends that value. The message
field has no prefix argument. **Do not** materialize an H-dependent proof inside
the reduction by replaying rows 0–32; that recreates c>0. Use a local causal
protocol/execution counterpart, leaving imported R1/FS2 untouched. The following
is the intended interface (names suffixed `R33` during implementation so the
legacy statements can remain as historical lemmas).

```lean
-- Existing literal Public, Message, Challenge, Proof, Decoder, Extractor carriers.
-- New local interface, rather than falsely claiming an FS2.Protocol value.
structure ProtocolR33 where
  r : Nat
  msg : LiteralByteProtocol.Proof → Nat → LiteralTranscript.Prefix →
    LiteralTranscript.Message
  samp : Nat → LiteralTranscript.Prefix → LiteralTranscript.Message →
    Sampler Bytes State LiteralTranscript.Challenge
  decode : LiteralByteProtocol.Decoder
  extract : LiteralByteProtocol.Extractor

-- Pure byte reader; specified below, to be implemented, not an axiom.
-- read33Bytes : RawCutTranscriptRun.ErasedPrefix → Option (EW × EW)
-- claimsMessage : EW → EW → LiteralTranscript.Message
-- claimsMessage a b = .payload (Protocol.finalMessage
--   (SelectedFieldSequenceCodec.encodeWide ![a,b]) (by ... encodeWide_length ...))
-- Length proof is 2*32=64; no large arithmetic normalization.
def derived33 (P : LiteralTranscript.Prefix) : LiteralTranscript.Message :=
  match read33Bytes (LiteralTranscript.erasePrefix P) with
  | some (claimS, rhs2) => claimsMessage claimS rhs2
  | none => claimsMessage 0 0

def protocolR33 (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) : ProtocolR33 where
  r := 40
  msg := fun pf i P => if i = 33 then derived33 P else pf i
  samp := LiteralByteSampler.samp
  decode := D
  extract := E

-- A total mathematical transcript; the executable runner below does not replay it.
def transcriptR33 (pr : ProtocolR33) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    Nat → LiteralTranscript.Prefix
  | 0 => ⟨pub, []⟩
  | n+1 =>
      let P := transcriptR33 pr H pub pf n
      let m := pr.msg pf n P
      P.ext m (eval H (pr.samp n P m).toProgram).2

def chainR33 (pr : ProtocolR33) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (i : Nat) :=
  let P := transcriptR33 pr H pub pf i
  pr.samp i P (pr.msg pf i P)

-- Executable sequential runner: bind each row exactly once.
def rowsR33 (pr : ProtocolR33) (pf : LiteralByteProtocol.Proof) :
    Nat → Nat → LiteralTranscript.Prefix → Program Bytes State LiteralTranscript.Prefix
  | 0, _, P => .done P
  | k+1, i, P =>
      let m := pr.msg pf i P
      bind (pr.samp i P m).toProgram fun c => rowsR33 pr pf k (i+1) (P.ext m c)
```

The runner is the operational definition; chainR33 is its proof-level view.
Prove evaluation equals the flattened 40 chains **without executing transcriptR33
inside the program**. Copy/adapt only needed local compiler/verifier interfaces,
including Starts.verifier, Rec40.Compiler, Decision.verifier and recorded-run
construction. They must accept ProtocolR33 or its sequential runner; pretending
that the old RawCut compiler already accepts this structure is a type error.
The inherited decode/extract fields do not discharge their new execution laws.

`read33Bytes` is the first phase-2 implementation deliverable, with this exact
algorithm/contract: erase word annotations; parse the stored semantic/opening
payloads at their existing indices using canonical byte codecs; read challenge
values, ordered queries from row 31 and rho at 32; construct the same matching
data d as typedRows/LiteralMatchingData.read; return
`(d.p1.eval d.alpha1, rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values d q))`.
It has no H, table, proof function, or Program argument. It accesses only the
prefix's first 33 entries, and fails on absent/malformed required data. Existing
`LiteralRhoDensity.read` reads d,q before rho; it is a comparison specification,
not permission to trust arbitrary `.c2`/`.second` word annotations. Prove the new
byte reader equals that typed specification on valid, aligned/enriched prefixes;
prove erasure invariance on **all** prefixes. Exact low-level parser helper
selection is open, not concealed in a new assumption. This design block therefore
has a named implementation hole, not a claimed compilable patch.

Fallback on reader failure keeps the abstract runner total with the old carrier
and the all-input 136-call bound. It is always an internally encoded pair and
causes terminal rejection. It is not a Rust continuation on invalid inputs:
the early-exit transport obligation below must justify the deliberate suffix.
No extra prover call is used for this fallback. A future early-exit runner may
replace it only with corresponding charge/follow transport, not silently.

Proposed FinalPart, with the six-round conjunct explicitly retained:

```lean
def FinalPartR33 (rs : Rounds) (data : MatchingSupport.Data EW)
    (q : Fin 22 → Fin 262144) (rho : KQ) : Prop :=
  let claimS := data.p1.eval data.alpha1
  let rhs2 := rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values data q)
  ∃ (lamV : EW) (state33 : State)
    (rounds : List (KQ × EW × EW)) (roundsLen : rounds.length = 6),
    rs[33]? = some (claimsMessage claimS rhs2,
      (TranscriptView.Value.ordinary lamV, state33)) ∧
    (∀ b (hb : b < 6), ∃ mb vb sb,
      rs[34 + b]? = some (mb, (TranscriptView.Value.ordinary vb, sb)) ∧
      decodePairS mb = some ((rounds[b]'(by rw [roundsLen]; exact hb)).2.1,
        (rounds[b]'(by rw [roundsLen]; exact hb)).2.2) ∧
      (rounds[b]'(by rw [roundsLen]; exact hb)).1 = SelectedChallengeMap.rhoOf vb) ∧
    FinalCheck LiteralOpeningView.eK rounds claimS rhs2
      (SelectedChallengeMap.rhoOf lamV) rho data q

def verifySR33 (rs : Rounds) (i : SourceInputs) : Bool :=
  match LiteralMatchingData.read (rs.take 33) with
  | none => false
  | some data => decide (
      data = i.data ∧ Boundaries data ∧
      R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) data ∧
      ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
        FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) data q ∧
        FinalPartR33 rs data q (SelectedChallengeMap.rhoOf i.rho))

def arithmeticSR33 (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) : Bool :=
  match input p q (take33 tr) with
  | none => false
  | some i => verifySR33 (typedRows p q tr) i

def dV_aspisR33 : OraclePortStoredExperimentC4.Decision := fun stored tr _ =>
  if OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 then
    match parseReachedS stored tr, queries (take33 tr) with
    | some p, some q =>
        bind (verifyMergedAll p q) fun ok => .done (ok && arithmeticSR33 p q tr)
    | _, _ => .done false
  else .done false
```

The decision performs no second lambda read. The verifier's `rowsR33` performs
all three row-33 digest calls; the decision only checks its derived transcript.
Keep the 975 decision budget. Moving those calls into dV without removing the
sampler's calls would invalidate Q+1111 and is expressly excluded.

Schedule proposal: keep valid40 as a predicate on **effective** messages. Add
`SubmittedLate pf := ∀ i, 34 ≤ i → i < 40 → ∃ b, pf i = .payload b`; the erased
version likewise starts at 34. At 33, effective validity follows from
claimsMessage, not from pf 33. Require the read success/equality on accepted
executions. Change AspisChecks entry33 to use `claimsMessage claimS rhs2`, or
retain m33 and add `messageDef : m33 = claimsMessage claimS rhs2`; preserve the
old decode33 lemma via `decodeWide_encode`. This is stronger than the old check
on arbitrary lists: decodePairS ignores enrichment and framing can have literal
constructors other than `.payload`; bytes alone did not force the literal tag.

Correspondence to Rust, obligation by obligation: (1) byte parsing/field-value
transport to d,q,rho; (2) the two boundary checks and p1 evaluation; (3) rho-weighted
rhs2 identity including optimized fold rearrangement; (4) canonical encodeWide
versus E::to_le_bytes and exact limb order; (5) state32 equality and no resume hash;
(6) exact absorb/squeeze/advance order; (7) certificate offsets/canonical rejection;
(8) unchanged terminal algebra and merged Merkle schedule. These are new proof
obligations, not assumptions supplied by Rust excerpts. Full source refinement,
shared oracle law, extractor transport and artifact connection remain unproved.
For accepted runs show identical reachable row bytes/answers and failure-event
transport; for rejected inputs prove why the total model's extra suffix is safe
for the experiment and extractor. Equal acceptance alone is insufficient.

## 4. Before/after theorem contracts

Use OLD and NEW as **definition environments**, not informal renamings of a
proved constant. Appendix B contains the exact old theorem headers. The complete
post-change header for every R entry is that same header interpreted in NEW:
local protocol/transcript/chain/verifier/compiler/experiment references refer to
ProtocolR33/rowsR33 and their locally adapted wrappers; FinalPart/verifyS and
AspisChecks use the definitions above. Imported R1 constants, generic arithmetic,
all types of prover output, Q, hq and all numeric constants remain OLD. This
simultaneous substitution also applies under abbreviations/structures (exp,
rounds40, FinalDecodes, CheckedAcceptance40, LatePayload, Valid40, FollowClaim,
DecodesAndFollows40, etc.). This specifies quantifiers and conclusions, not just
names. Explicit exceptions to that rule follow; no other statement edits are
proposed. Any additional statement edit discovered in phase 2 requires an update
to this audit before claiming closure.

| Current contract (file:line) | Proposed contract / logical classification |
|---|---|
| Protocol.protocol_msg:181, msg equals R1 msg at all i | `∀ pf i P, i ≠ 33 → NEW.msg pf i P = pf i`, and `NEW.msg pf 33 P = derived33 P`; different interface/theorem; old global identity retained only for OLD. |
| Protocol.protocol_samp:178 | Same sampler field equality; U mathematical fact, instantiated on derived message. |
| Protocol.transcript_eq:191, ∀ n, OLD transcript = R1 transcript n | `∀ n, n ≤ 33 → NEW.transcript H pub pf n = R1.transcript H pub pf n`; weakening of index domain, required because identity after 33 is false. |
| Protocol.chain_eq:207, ∀ i, OLD chain = R1 chain i | `∀ i, i < 33 → NEW.chain H pub pf i = R1.chain H pub pf i`; weakening. Add exact all-i chainR33 equation with effective message; different theorem. |
| CleanRun.chains_eq:37 and chal_eq:108, all rows equal R1 | Restrict comparisons to `j < 33` and `n < 33` respectively; weaken range, preserve first-33 split proofs. |
| FinalShape.entry_message:49, any i<40 gives m=pf i | Add `i ≠ 33`; weakening. At i=33, m=`derived33 (NEW.transcript H pub pf 33)`; different replacement case. |
| FinalShape.LatePayload:33, FinalLiteral.LateLiteral:26, FinalLegacy.Valid40:31 | Submitted late-row ranges 33≤i become 34≤i; weaker premises. Row 33 effective message is internal. Modify latePayload_of_checks, latePayload_of_payloads, lateLiteral_of_canon/base_literal/charged_literal and consumers under this definition, not by asserting pf 33 is payload. |
| FinalLegacy.message_eq40:34 | Compare erase of **effective message** to the effective address-run message; a different theorem, not erase(pf 33)=derived message. |
| FinalLegacy erased_transcript_eq40:44, chain_eval_eq40:71, chain_firstCell_eq40:90, restricted_trace_eq40:118, actual_prefix40:182 | Replace old R1/legacy run by the corresponding effective-message run; keep H/pub/pf/all table and validity hypotheses; different execution theorem. Validity only constrains submitted 34–39. |
| FinalRun.protocol_r1_fields:38 | Retain sampler equality; replace msg equality by equality off 33 plus derived-message equation. |
| FinalRun.transcript_eq:44, chain_eq:67, reads:88, verifier_split:101, trace_r1_prefix:132, mem_trace:144, trace_consistent:155, ordinary_reads:170, final_reads:230, final_state_step:247, final_address:257 | Concrete new execution versions replace arbitrary payload at 33 by effective payload. Prove pointwise evaluation correspondence with UnifiedRun at `effectiveProof H pub pf`; keep generic old lemmas as U. New versions are different theorems; no oracle-computing prover is constructed. |
| FinalBridgeStatement.DecodesAndFollows40:36 / FinalBridge.decodes_and_follows40:54 | Late-literal premise only at 34–39; everywhere `(pf n)` denotes actual `NEW.msg pf n (NEW.transcript ... n)` in decoder word choice and followed output. Prefix/chain/challenge are NEW. Different theorem with weaker submitted validity; cannot use OLD W4 unchanged. |
| FollowStatement.FollowClaim:53 / FollowProof.follow:179 and final context/select/address/words bridges | Reuse arbitrary-payload generic laws pointwise at effectiveProof; new execution trace is NEW. All collision, prior consistency, table-before and no-tail-collision premises retained. Different execution instance, no added security assumption. |
| OneTxDecision.verifyS_accepted:124; accepted_detailsS:183; Checks.ofTypedS:78; Checks.finalPart_ww:168; Checks.toAspisChecks:258 | Same carriers/quantifiers, NEW FinalPart/checks. On arbitrary lists the derived-message equality strengthens the conclusion/acceptance condition; validity on actual NEW run must be proved. |
| Clean/Joined/FailureBound contracts (Appendix B) | Same written quantifiers and conditions; acceptance and hit events use NEW execution. Different expanded model theorems, neither a bound for OLD arbitrary provers nor a strengthening of a deployed-program theorem. |

New all-input obligations, before invoking any final bound:
`pf` and `pf'` equal off 33 implies identical NEW verifier programs/outputs/traces;
`derived33` depends only on erased prefix and not lambda;
`read33Bytes` agrees with the accepted typed inputs;
rows 0–32 agree with R1; terminal and transcript budgets remain 975 and 136;
NEW follow holds at the **first** read including when that reader is P.
None is an extra hypothesis allowed in the final top theorem.

The top statements in full (the exact current source is
`AspisFailureBoundModel.lean:34–49`):

```lean
-- BEFORE: exp is OLD HitMass.projected D OLD.dV_aspis P
-- AFTER:  exp is NEW HitMass.projected D NEW.dV_aspis P
-- All other terms below are identical in both statements.
theorem failure_bound40P_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454

theorem failure_le_per_query_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      ((Q : ℚ) + 1) / 2^100
```

Quantifiers still range over every decoder, every oracle-program prover and
natural budget; the per-query bound retains hQ. Prover is the stored-input
oracle program, not an oracle-dependent message-list adapter. Run carrier stays
`List (Bytes × State) × ((Public × (Nat → Message)) × Bool)`; output proof slot
33 is ignored by execution. failureMass remains accepted-and-extractor-fails,
with the same R1 relation, extractor convention and separate scan allowance;
its distribution changes because exp changes. This is a **different model
experiment theorem**, not premise removal, Rust security, or artifact security.
No new hypothesis restricting P's row-33 queries is permitted. No target or RHS
change is currently indicated; if 136+975, c=0 or no-third-route cannot be proved,
stop and report rather than adjusting the constants.

## 5. Charge argument and adversarial cases

Keep permissive `FinalByte.fin` and the broad decoder outputs. Off-path row-33
messages may contain arbitrary canonical a,b: density still follows from
`S33_card`/`lambdaBad_card_le_one`. The model verifier uses only the derived pair;
classification of attacker queries must remain broader. Adding a computed-pair
filter to Context.parse/fin would risk making a real first read undecodable in
the table available at that time. It would also change pending-answer density.
There is no reason to add that filter for the decided fix.

Sketch (not a proof): fix an oracle world and the complete chronological first
run `P-trace ++ row-trace ++ terminal-trace`. Suppose an accepted run has a lambda
hit at its derived row-33 absorb address a. Let k be the first occurrence of a,
and T the table before k. Under the existing no-collision exclusions, the NEW
follow theorem must decode at **that** table and follow into the actual prefix,
effective message and challenge. Split k by trace ownership:

1. In P-trace: it is one of the at-most-Q issued calls. `charge40_le_capMax`
   bounds its decoded first-read weight, and the weighted causal union bound
   includes it in Q*capMax. It is irrelevant that P supplied no row-33 payload
   in its final proof; P may query exactly those bytes adaptively or by guessing.
2. Not in P-trace: prove that the first occurrence is the verifier's row-33
   absorb. Prefix-label/length/state collision exclusions and causality rule out
   earlier unrelated first reads as a third source. `sampler_weight40` applied
   to the generated payload bounds that row by rowCharge40 33 = capLambda.
   It is already a summand of verifierCharge40, not an additional charge.

This ownership split concerns decoded **starts** (absorb frames); lambda is
sampled at a squeeze frame. A prequeried squeeze/advance, without prequerying the
absorb, must be handled by the existing own/pending law and collision/first-hit
argument, not by assuming lambda is fresh whenever absorb is fresh. Reuse
`Final.decode` own/pending law, `combining_decoded`/`combining_component`,
`Charge40.fin_le`, `decFinal_le_charge40`, `RowStarts40.sampler_weight40`,
`verifier_weight40`, `ChargedWeight40`, and
`ChargedHitMass40.restricted_union_bound_weighted40`. The numeric charge alone
is not enough: use `HitMass.chronological_prefix/recovered_eval`,
`CleanRun.decodes_r1rows/hit_in_prefix` (see inventory),
`FollowPrefix.prefix_part`, `FollowProof.follow`, FinalAddr and W4/W3/W1/W2,
and `FinalDecoding.final_decodes` to connect a bad accepted transcript to the
charged **first-read** event. The unrestricted prior in W4 must include P's
actual queries; never specialize it to an empty prior to handle case 1.

Failure checklist and required resolutions:

| Case | Required resolution; no assumed shortcut |
|---|---|
| P asks a before verifier has row-32 state | Follow at tableBefore the earliest occurrence, not the table at verifier read. Existing backward seek/no-collision/traceFrom reconstruction must survive effective row 33. If not, this is a real blocker. |
| P asks a repeatedly or cached answer reused | Charge earliest decoded first read once; repeat suffix adds no distinct read. Later verifier read is not also a fresh capLambda charge. Using a Q upper bound may overcount safely. |
| P prequeries squeeze or advance | Own/pending completion and collision decomposition, not a new independent uniformity assertion. Reject any proof that treats cached challenge as fresh. |
| Hash-address/state coincidence with earlier verifier work | Discharge using the existing raw-byte collision/trailing-state events and exact domains. Do not assert disjointness solely from row names. |
| Multiple trials/preprocessing | All P oracle calls under hq, including useful unsuccessful guesses, counted; no free precomputation table. This does not close campaign accounting outside the stated experiment. |
| Invalid slot 33 | Ignored for every P; acceptance and replay invariant under any replacement, including `.initial`. No new validity premise on submitted slot 33. |
| Invalid certificate/early arithmetic exit | Preserve row-35 counterexample; accepted-run path has canonical 34–39. Model total fallback/rejected suffix is a declared overexecution. Prove transport for observable failure and extractor; do not infer it just from rejection. |
| Second recorded verifier run | Erasure invariance and word stability imply identical issued reads, then `firstReads_repeat_suffix` prevents another collision/query charge. |
| Terminal/Merkle read before lambda | Packed Rust path is Merkle-last; model agrees there on successful row derivation. Earlier semantic/boundary aborts still need transport. The old external-certificate path is separate. |

The desired no-third-route conclusion is thus an obligation, **not established
by this record**. No extra query or probability term is proposed.

## 6. Phase-2 jobs, compile order and evidence reuse

Do not run these until lead review. Expected changes:

1. Small new pure reader/encoder module (medium: canonical parsing and erasure
   invariance); compile this smallest changed `.lean` first with `lake env lean`.
   Compare raw bytes to the typed accepted-input reader, with no oracle replay.
2. Small local causal protocol/runner module (medium interface change): define
   sequential rows, total transcript, actual-message/chain equations, first-33
   agreement and ignored-slot theorem. Adapt Protocol/Literal/Starts/Compiler/
   Decision/HitMass/Frames/ChargePrefix/CallBudget (large plumbing footprint,
   small individual induction steps). Generic Final/Context/FinalDensity stay
   unchanged. Prove 136 and 975 separately before attempting bound assembly.
3. FinalPart/verifyS/checks bridge (small definitions, medium proof repairs):
   OneTxDecision → OneTxChecks → CheckedAcceptance/OneTxRun/Clean acceptance
   chain. Prove canonical derived payload and transport under word enrichment.
4. Address-level evaluation correspondence (medium/large): FinalRun →
   FinalBefore → FollowStatement/FinalContext → FollowLists → FollowPrefix →
   FollowProof → FinalSelect → FinalAddr. Keep arbitrary-payload lemmas and
   instantiate on effectiveProof; do not put oracle work in P.
5. Literal/byte bridge: FinalShape → FinalLiteral → FinalLegacy → FinalBridge
   → FinalWords → FinalDecoding (large statement audit; biggest risk is first
   occurrence in prior P-trace). Local ordering must follow imports; the present
   W4 statement file comes before its proof dependencies.
6. Weighted accounting: RowStarts40 row/rows/verifier weights → ChargedWeight40
   → ChargedHitMass40; then AcceptanceLinkR40, FailureBound and CleanJoin →
   FailureBoundJoined → NumericBound → FailureBoundModel, in actual import order.
   Numeric and generic density lemmas are reused; no arithmetic gate or Rust edit.
7. Compile the two top theorems after focused bridges are green, one axioms
   audit, then one coherent final closure/manifest replay. No unchanged repeat
   full regression. Update every changed expanded statement before claiming it.

The existing 73-module order is
`native-library/repoint/host-order-model-73.txt`; Appendix A reverse counts show
impact, not a license to rebuild all dependencies to discover a local error.
Recompute topological order after adding the new modules. Some jobs in the list
are independent layers; the actual graph, not numbering here, governs compilation.

Build provenance: `native-library/repoint/README.md` describes the historical
Mac baseline under Lean **4.32.0**, L187 objects, 77 chain modules (73 in model
closure), and `tools/compile.sh`, `tools/order.py`, `tools/closure_d.py`,
`checks/X5Statements.lean`, `checks/AspisChainUsesD.lean`, `checks/ImportGraph.lean`.
Do **not** use raw L187 objs to supply omitted carriers. The newer authoritative
object configuration is `native-library/README.md:410–462` revision 6, research
`8a493a87b55`: own objects first, hardlinked unchanged **carried L187** objects
next, `base_ref` packages last, with the raw L187 `objs` directory absent.
The bases are `W/x3/aspis-lib6`, with 27 omitted modules, 63 dropped declarations,
5 kept modules and namespace stub map; committed lists/hashes and gate-r6.tsv
identify them. Driver `host/fv_x3_cascade.py`, `host/fv_x3_pipeline4.sh`,
`host/fv_x3_plan4.py`; check runner `host/fv_x3_checks4.sh`, copies under W/x3/bin.
Use the existing r6 object workspace, after checking source/import hashes; never
recreate a cold Mathlib build. `repoint/tools/compile.sh` needs Linux `time -v`
and host paths; its original Mac path order is superseded by r6.

Recorded r6 evidence (reused text only): 192/194 modules compile; model top exit 0;
checks a–d pass, expected axioms `[propext, Classical.choice, Quot.sound]`, zero
kind-(d) modules in model closure. The 33-row side `AspisChargedHitMass` failed
for missing `Frozen2StartChargeProbability` and its check was skipped; neither
belongs to the model closure. Do not report this as 194 successes. Lean
4.36.0-rc2 port work is separate and not the r6 release evidence.

Phase-2 focused work should use the dedicated Linux host with pinned 4.32.0
and r6/L187 cache; only inspection/design occurred on the Mac here. Per-module
`lean -j1 -M7000 -DElab.async=false`, invoked in the pinned Lake environment
(`lake env lean` with explicit output into the new owned overlay), one scope,
MemorySwapMax=0, explicit MemoryHigh/MemoryMax, aggregate reservations checked
before launch. Suggested upper bound for a single focused scope: MemoryHigh=6G,
MemoryMax=7G **only if** host reservation allows it; no jobs launched now. Stop
at 24 GiB RSS or ten minutes without a compiled target and review; no unchanged
OOM retry at higher cap. Cold dependency work approaching 8 GiB moves/stops.
No dense Rust/proof-generation job is part of this lane.

For each formal result record target, command, source revision/hash, exit, wall,
peak RSS, swap, scope/memory events and axioms result. First-33 equality and RHS
identity are focused checks, not source refinement. Old X5 byte-identical statement
output is a historical baseline: after this semantic experiment correction,
compare explicit before/after definitions too; identical pretty-printed top
headers do not establish statement identity. Recheck carrier-free import closure
on the final owned overlay, then a single final frozen manifest once available.

## 7. Ranked risks and lead questions

1. **High — causal byte reader and compiler interface.** FS2.msg cannot see a
   prefix; raw read must ignore fake word annotations and issue zero calls.
   First phase-2 deliverable is this reader plus local runner interface, before
   any broad proof campaign. No concrete Rust change is needed or proposed.
2. **High — first prequery / cached lambda.** Broad decoder must still follow
   from tableBefore P's first row-33 address read, including prior squeeze/advance
   queries. New payload provenance must not become a decoder precondition.
3. **High — rejected execution transport.** Total model performs suffix calls
   Rust may never reach after errors. Accepted-run refinement must transport the
   security event, law and extractor. This record has not proved it; same output
   or acceptance is insufficient under AGENTS.md section 4.
4. **Medium — size of interface repair.** Prefix-aware local execution touches
   many modules; an acceptance-only patch would be unsound. Preserve generic
   arbitrary-payload lemmas and old identities with explicit OLD names rather
   than deleting history. New interfaces must not package the missing result as
   a class/structure assumption in top statements.
5. **Medium — budget/source pin.** Preserve 136+975 and Q+1111, erasure/replay
   stability, exact byte/field order and the two-fold schedule. Any failure is
   an escalation, not grounds to silently enlarge RHS. Current Rust head is
   source evidence, not the frozen-artifact theorem.
6. **Lower — cache coherence.** r6 carried-object set is required; repoint's
   original instructions alone permit an incoherent raw L187 fallback. Do not
   reuse OLD compiled dependents as evidence for NEW execution.

No contradiction of the lead's decided model fix was found. The inability of the
old FS2 message interface to compute a prefix-dependent message is a concrete
implementation obstruction to a minimal patch, resolved in this proposal by a
local causal runner; it does not refute c=0 or require Rust changes. Review is
needed on this phase-2 interface and the declared rejected-suffix transport,
not on reopening the rejected per-decoded-row charging alternative.

## Handoff

Established by source reading: Rust computes row-33 bytes (`one_tx.rs:627,
674–679`), takes them only from earlier proof/challenge values (613–616,
verifier.rs:89–101), and performs absorb/squeeze/advance in that order
(transcript.rs:19–39). Lean currently reads the submitted slot
(`AspisOneTxDecision:99–101`) and all-row R1 equality is baked into the protocol
(`AspisRows40Protocol:169,191–210`). Identified the necessary effective-message
execution interface and the dead submitted slot 33, inventory/dependency impact,
statement changes, unchanged RHS and first-read proof obligations.

Not established: any new Lean theorem, c=0 reduction, no-third-route, new charge
bound, accepted/rejected execution transport, Rust refinement, extractor law,
artifact connection or 100-bit target. No compile/audit ran. Retained existing
mathematical/collision/sampler assumptions; none discharged or added to the top
contract. Proposed next jobs: pure erased-byte reader, causal runner and budgets,
checks bridge, first-prequery follow/byte bridge, charge joins, both top theorems,
one axioms audit and one final coherent replay after lead review.

Status: target not yet established.

## Appendix A. Complete local declaration and import inventory

Status: target not yet established.

Line numbers and excerpts below are from the unchanged phase-1 base sources. Each table row inherits the explicit module role immediately above it. C/R flags are conservative impact flags; individual mathematical facts marked U need no new proof. Reverse counts include all 91 local modules, not just the 73-module top closure.

| Module | Disposition | Direct importers | Transitive downstream modules |
|---|---|---:|---:|
| AspisFinalSumcheckModel | U | 2 | 43 |
| AspisPairResidualBridge | U | 3 | 38 |
| AspisAcceptanceAlgebra | U | 1 | 34 |
| AspisPairResidualDensity | U | 2 | 35 |
| AspisAcceptanceLink | C | 3 | 33 |
| AspisRows40Labels | U | 3 | 58 |
| AspisRows40Protocol | C | 5 | 45 |
| AspisRows40Literal | C | 4 | 16 |
| AspisAcceptanceLinkR40 | R | 1 | 8 |
| AspisRowDensityGeneric | U | 1 | 31 |
| AspisRowDensityQM31 | U | 2 | 30 |
| AspisRowDensityCaps | U | 1 | 27 |
| AspisClassifier40 | U | 1 | 26 |
| AspisRowCharge | U | 2 | 31 |
| AspisRows40Context | U | 2 | 49 |
| AspisRows40Decoder | U | 2 | 51 |
| AspisRows40Final | U | 3 | 48 |
| AspisRows40FinalByte | U | 5 | 41 |
| AspisRowDensitySampler | U | 1 | 27 |
| AspisRows40FinalDensity | U | 1 | 26 |
| AspisWeightedFirstRead | U | 2 | 45 |
| AspisRows40Starts | C | 3 | 39 |
| AspisRows40FinalStarts | R | 3 | 37 |
| AspisCharge40 | U | 4 | 25 |
| AspisRowStarts | U | 2 | 17 |
| AspisRowStarts33 | U | 1 | 3 |
| AspisChargedWeight | U | 1 | 2 |
| AspisChargedHitMass | U | 1 | 1 |
| AspisRec40Compiler | C | 1 | 34 |
| AspisRec40ChargePrefix | R | 3 | 33 |
| AspisRowStarts40 | R | 2 | 12 |
| AspisChargedWeight40 | R | 1 | 10 |
| AspisRec40Decision | C | 1 | 31 |
| AspisRec40HitMass | R | 5 | 30 |
| AspisChargedHitMass40 | R | 2 | 9 |
| AspisChargedHitMassCheck | U | 0 | 0 |
| AspisOneTxSummedLayout | U | 1 | 28 |
| AspisOneTxMergedSlot | U | 2 | 27 |
| AspisOneTxMergedBudget | U | 1 | 25 |
| AspisOneTxMergedRecovery | U | 1 | 25 |
| AspisOneTxDecision | C | 3 | 24 |
| AspisRec40CallBudget | C | 3 | 15 |
| AspisRec40CallBudgetAspis | R | 3 | 11 |
| AspisFailureBound | R | 1 | 7 |
| AspisPairResidualObservation | U | 1 | 12 |
| AspisOneTxChecks | C | 2 | 11 |
| AspisOneTxRun | R | 1 | 8 |
| AspisRec40CleanStatement | C | 5 | 18 |
| AspisOneTxCheckedAcceptance | R | 1 | 7 |
| AspisRec40Frames | C | 4 | 14 |
| AspisRec40CleanA | R | 2 | 9 |
| AspisRec40CleanB | C | 2 | 9 |
| AspisRec40CleanRun | C | 2 | 10 |
| AspisRec40CleanTag | R | 1 | 8 |
| AspisRec40CleanWords | R | 1 | 8 |
| AspisRec40FinalShape | C | 3 | 13 |
| AspisRec40Clean | R | 1 | 7 |
| AspisRec40CleanJoin | R | 2 | 6 |
| AspisFailureBoundJoined | R | 3 | 4 |
| AspisNumeric | U | 1 | 3 |
| AspisNumericBound | R | 1 | 2 |
| AspisRec40FinalRun | U | 3 | 13 |
| AspisRec40FinalBefore | U | 1 | 8 |
| AspisRec40FollowStatement | U | 2 | 10 |
| AspisRec40FinalContext | U | 2 | 7 |
| AspisRec40FinalSelect | U | 1 | 5 |
| AspisRec40FollowLists | U | 1 | 7 |
| AspisRec40FollowPrefix | U | 1 | 6 |
| AspisRec40FollowProof | U | 1 | 5 |
| AspisRec40FinalAddr | U | 1 | 4 |
| AspisRec40FinalBridgeStatement | C | 1 | 4 |
| AspisRec40FinalLiteral | C | 1 | 5 |
| AspisRec40FinalLegacy | C | 1 | 4 |
| AspisRec40FinalBridge | C | 1 | 3 |
| AspisRec40FinalWords | C | 1 | 3 |
| AspisRec40FinalDecoding | C | 1 | 2 |
| AspisFailureBoundModel | R | 1 | 1 |
| AspisFailureMeasure | U | 0 | 0 |
| AspisHeadlineMeasure | R | 0 | 0 |
| AspisJoinedMeasure | R | 0 | 0 |
| AspisPairResidualMerkle | U | 0 | 0 |
| AspisPairResidualSupport | U | 0 | 0 |
| AspisPayoutModel | U | 0 | 0 |
| AspisRec40FinalMeasure | R | 0 | 0 |
| AspisRec40Measure | U | 0 | 0 |
| AspisRec40Measure2 | R | 0 | 0 |
| AspisRec40Measure3 | R | 0 | 0 |
| AspisRec40Measure4 | U | 0 | 0 |
| AspisRec40Measure5 | U | 0 | 0 |
| AspisRec40Measure6 | R | 0 | 0 |
| TwoFamilyResidualBatch | U | 0 | 0 |

### AspisFinalSumcheckModel

lambdaBad/root/cardinality and six-round algebra independent of message ownership.

Local imports: (none). Source SHA-256: `5ce44cab5106e797e8bb53dcd3fa2c58355018b7b8aab4e8972607fe896cdd48`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisFinalSumcheckModel.lean:64` theorem `subfield_roots_card_le_natDegree` | `(iota : K →+* E) (p : E[X]) (hp : p ≠ 0) : (Finset.univ.filter (fun t : K => p.eval (iota t) = 0)).card ≤ p.natDegree` | U |
| `AspisFinalSumcheckModel.lean:86` theorem `sum_range_two_mul` | `(N : ℕ) (h : ℕ → E) : ∑ j ∈ range (2 * N), h j = ∑ m ∈ range N, (h (2 * m) + h (2 * m + 1))` | U |
| `AspisFinalSumcheckModel.lean:98` def `fold` | `(r : E) (v : ℕ → E) : ℕ → E` | U |
| `AspisFinalSumcheckModel.lean:102` def `foldAll` | `(iota : K →+* E) : List K → (ℕ → E) → (ℕ → E) \| [], v => v \| r :: rs, v => foldAll iota rs (fold (iota r) v) /-- The equality weight of index \`j\` at the point \`rs\`: bit \`b\` of \`j\` selects \`r_b\` (set) or \`1 - r_b\` (clear)…` | U |
| `AspisFinalSumcheckModel.lean:108` def `eqw` | `(iota : K →+* E) : List K → ℕ → E \| [], _ => 1 \| r :: rs, j => (if j % 2 = 1 then iota r else 1 - iota r) * eqw iota rs (j / 2) /-- The iterated fold at position 0 is the multilinear extension \`sum_j v_j * eq_j(r)\`. -/ t…` | U |
| `AspisFinalSumcheckModel.lean:114` theorem `foldAll_zero_eq_sum` | `(iota : K →+* E) : ∀ (rs : List K) (v : ℕ → E), foldAll iota rs v 0 = ∑ j ∈ range (2 ^ rs.length), v j * eqw iota rs j \| [], v => by simp [foldAll, eqw] \| r :: rs, v => by rw [foldAll, foldAll_zero_eq_sum iota rs, List.l…` | U |
| `AspisFinalSumcheckModel.lean:131` theorem `foldAll_add_mul` | `(iota : K →+* E) : ∀ (rs : List K) (a b : ℕ → E) (c : E) (m : ℕ), foldAll iota rs (fun j => a j + c * b j) m = foldAll iota rs a m + c * foldAll iota rs b m \| [], _, _, _, _ => rfl \| r :: rs, a, b, c, m => by simp only […` | U |
| `AspisFinalSumcheckModel.lean:149` def `bitProd` | `: List E → ℕ → E \| [], _ => 1 \| t :: ts, j => (if j % 2 = 1 then t else 1) * bitProd ts (j / 2) /-- Product form of the extension of a bit-product vector: the identity that \`query_weight_mle\` evaluates, \`prod_b (1 + r_b …` | U |
| `AspisFinalSumcheckModel.lean:155` theorem `sum_eqw_bitProd` | `(iota : K →+* E) : ∀ (rs : List K) (ts : List E), rs.length = ts.length → ∑ j ∈ range (2 ^ rs.length), eqw iota rs j * bitProd ts j = (List.zipWith (fun r t => 1 + iota r * (t - 1)) rs ts).prod \| [], [], _ => by simp [eq…` | U |
| `AspisFinalSumcheckModel.lean:177` theorem `query_weight_extension` | `(iota : K →+* E) (rs : List K) (n : ℕ) (coef : Fin n → E) (ts : Fin n → List E) (hts : ∀ i, rs.length = (ts i).length) : ∑ j ∈ range (2 ^ rs.length), (∑ i : Fin n, coef i * bitProd (ts i) j) * eqw iota rs j = ∑ i : Fin n…` | U |
| `AspisFinalSumcheckModel.lean:192` theorem `sum_range_four_mul` | `(N : ℕ) (h : ℕ → E) : ∑ j ∈ range (4 * N), h j = ∑ k ∈ range N, (h (4 * k) + h (4 * k + 1) + h (4 * k + 2) + h (4 * k + 3))` | U |
| `AspisFinalSumcheckModel.lean:206` theorem `sum_eqw_digit` | `(iota : K →+* E) (a b : K) (rs : List K) (h G : ℕ → E) : ∑ j ∈ range (2 ^ (rs.length + 2)), eqw iota (a :: b :: rs) j * (h (j % 4) * G (j / 4)) = (∑ m ∈ range 4, eqw iota [a, b] m * h m) * ∑ j ∈ range (2 ^ rs.length), eq…` | U |
| `AspisFinalSumcheckModel.lean:243` theorem `sum_eqw_digits3` | `(iota : K →+* E) (r0 r1 r2 r3 r4 r5 : K) (h0 h1 h2 : ℕ → E) : ∑ j ∈ range (2 ^ 6), eqw iota [r0, r1, r2, r3, r4, r5] j * (h0 (j % 4) * (h1 (j / 4 % 4) * (h2 (j / 4 / 4 % 4) * 1))) = (∑ m ∈ range 4, eqw iota [r0, r1] m * …` | U |
| `AspisFinalSumcheckModel.lean:259` theorem `digit_weights` | `(iota : K →+* E) (a b : K) : eqw iota [a, b] 0 = (1 - iota a) * (1 - iota b) ∧ eqw iota [a, b] 1 = iota a * (1 - iota b) ∧ eqw iota [a, b] 2 = (1 - iota a) * iota b ∧ eqw iota [a, b] 3 = iota a * iota b` | U |
| `AspisFinalSumcheckModel.lean:269` theorem `sum_grouped` | `(N G : ℕ) (group : ℕ → ℕ) (hgroup : ∀ j ∈ range N, group j ∈ range G) (weight : ℕ → E) (e : ℕ → E) : ∑ j ∈ range N, weight (group j) * e j = ∑ g ∈ range G, weight g * ∑ j ∈ (range N).filter (fun j => group j = g), e j` | U |
| `AspisFinalSumcheckModel.lean:282` theorem `sum_range_support` | `(n N : ℕ) (hn : n ≤ N) (v : ℕ → E) (hv : ∀ j, n ≤ j → v j = 0) (e : ℕ → E) : ∑ j ∈ range N, v j * e j = ∑ j ∈ range n, v j * e j` | U |
| `AspisFinalSumcheckModel.lean:293` def `lin` | `(a b : E) : E[X]` | U |
| `AspisFinalSumcheckModel.lean:295` theorem `lin_eval` | `(a b x : E) : (lin a b).eval x = a + x * (b - a)` | U |
| `AspisFinalSumcheckModel.lean:299` theorem `lin_natDegree` | `(a b : E) : (lin a b).natDegree ≤ 1` | U |
| `AspisFinalSumcheckModel.lean:303` def `roundPoly` | `(N : ℕ) (f u : ℕ → E) : E[X]` | U |
| `AspisFinalSumcheckModel.lean:306` theorem `roundPoly_natDegree_le` | `(N : ℕ) (f u : ℕ → E) : (roundPoly N f u).natDegree ≤ 2` | U |
| `AspisFinalSumcheckModel.lean:315` theorem `roundPoly_sum` | `(N : ℕ) (f u : ℕ → E) : (roundPoly N f u).eval 0 + (roundPoly N f u).eval 1 = ∑ j ∈ range (2 * N), f j * u j` | U |
| `AspisFinalSumcheckModel.lean:326` theorem `roundPoly_eval` | `(N : ℕ) (f u : ℕ → E) (r : E) : (roundPoly N f u).eval r = ∑ m ∈ range N, fold r f m * fold r u m` | U |
| `AspisFinalSumcheckModel.lean:336` def `proverPoly` | `(cl c0 c2 : E) : E[X]` | U |
| `AspisFinalSumcheckModel.lean:339` theorem `proverPoly_eval` | `(cl c0 c2 x : E) : (proverPoly cl c0 c2).eval x = c0 + ((cl - c0 - c0 - c2) + c2 * x) * x` | U |
| `AspisFinalSumcheckModel.lean:344` theorem `proverPoly_sum` | `(cl c0 c2 : E) : (proverPoly cl c0 c2).eval 0 + (proverPoly cl c0 c2).eval 1 = cl` | U |
| `AspisFinalSumcheckModel.lean:349` theorem `proverPoly_natDegree` | `(cl c0 c2 : E) : (proverPoly cl c0 c2).natDegree ≤ 2` | U |
| `AspisFinalSumcheckModel.lean:356` def `roundBad` | `(iota : K →+* E) (g : E[X]) (cl c0 c2 : E) : Finset K` | U |
| `AspisFinalSumcheckModel.lean:362` theorem `roundBad_card_le_two` | `(iota : K →+* E) (g : E[X]) (hg : g.natDegree ≤ 2) (cl c0 c2 : E) : (roundBad iota g cl c0 c2).card ≤ 2` | U |
| `AspisFinalSumcheckModel.lean:390` theorem `round_doom_persists` | `(iota : K →+* E) (g : E[X]) (cl c0 c2 : E) (r : K) (hfalse : g.eval 0 + g.eval 1 ≠ cl) (hr : r ∉ roundBad iota g cl c0 c2) : (proverPoly cl c0 c2).eval (iota r) ≠ g.eval (iota r)` | U |
| `AspisFinalSumcheckModel.lean:404` theorem `roundBad_contains_every_coincidence` | `(iota : K →+* E) (g : E[X]) (cl c0 c2 : E) (hfalse : g.eval 0 + g.eval 1 ≠ cl) (r : K) (hmeet : (proverPoly cl c0 c2).eval (iota r) = g.eval (iota r)) : r ∈ roundBad iota g cl c0 c2` | U |
| `AspisFinalSumcheckModel.lean:414` theorem `proverPoly_at_zero_one` | `(cl c0 c2 : E) : (proverPoly cl c0 c2).eval 0 = c0 ∧ (proverPoly cl c0 c2).eval 1 = cl - c0` | U |
| `AspisFinalSumcheckModel.lean:419` def `nextClaim` | `(iota : K →+* E) (cl : E) (x : K × E × E) : E` | U |
| `AspisFinalSumcheckModel.lean:423` def `finalClaim` | `(iota : K →+* E) : List (K × E × E) → E → E \| [], cl => cl \| x :: xs, cl => finalClaim iota xs (nextClaim iota cl x) /-- Some round's challenge is in that round's bad set. Each round's bad set is determined by the vector…` | U |
| `AspisFinalSumcheckModel.lean:430` def `chainBad` | `(iota : K →+* E) : List (K × E × E) → (ℕ → E) → (ℕ → E) → E → Prop \| [], _, _, _ => False \| x :: xs, f, u, cl => x.1 ∈ roundBad iota (roundPoly (2 ^ xs.length) f u) cl x.2.1 x.2.2 ∨ chainBad iota xs (fold (iota x.1) f) (…` | U |
| `AspisFinalSumcheckModel.lean:439` theorem `sumcheck_sound` | `(iota : K →+* E) : ∀ (rounds : List (K × E × E)) (f u : ℕ → E) (cl : E), ¬ chainBad iota rounds f u cl → finalClaim iota rounds cl = foldAll iota (rounds.map Prod.fst) f 0 * foldAll iota (rounds.map Prod.fst) u 0 → cl = …` | U |
| `AspisFinalSumcheckModel.lean:460` def `lambdaBad` | `(iota : K →+* E) (a b : E) : Finset K` | U |
| `AspisFinalSumcheckModel.lean:463` theorem `lambdaBad_card_le_one` | `(iota : K →+* E) (a b : E) : (lambdaBad iota a b).card ≤ 1` | U |
| `AspisFinalSumcheckModel.lean:482` theorem `lambda_sound` | `(iota : K →+* E) (a b : E) (l : K) (hl : l ∉ lambdaBad iota a b) (h : a + iota l * b = 0) : a = 0 ∧ b = 0` | U |
| `AspisFinalSumcheckModel.lean:492` def `residualPolynomial` | `(r : Fin 22 → E) : E[X]` | U |
| `AspisFinalSumcheckModel.lean:495` theorem `residualPolynomial_coeff` | `(r : Fin 22 → E) (i : Fin 22) : (residualPolynomial r).coeff i.val = r i` | U |
| `AspisFinalSumcheckModel.lean:512` theorem `residualPolynomial_eq_zero_iff` | `(r : Fin 22 → E) : residualPolynomial r = 0 ↔ ∀ i, r i = 0` | U |
| `AspisFinalSumcheckModel.lean:522` theorem `residualPolynomial_natDegree_le` | `(r : Fin 22 → E) : (residualPolynomial r).natDegree ≤ 21` | U |
| `AspisFinalSumcheckModel.lean:538` theorem `eval_residualPolynomial` | `(iota : K →+* E) (rho : K) (r : Fin 22 → E) : (residualPolynomial r).eval (iota rho) = ∑ i : Fin 22, (iota rho) ^ i.val * r i` | U |
| `AspisFinalSumcheckModel.lean:543` def `rootsIn` | `(iota : K →+* E) (r : Fin 22 → E) : Finset K` | U |
| `AspisFinalSumcheckModel.lean:546` def `bad2` | `(iota : K →+* E) (r0 r1 : Fin 22 → E) : Finset K` | U |
| `AspisFinalSumcheckModel.lean:551` theorem `bad2_card_le_21` | `(iota : K →+* E) (r0 r1 : Fin 22 → E) : (bad2 iota r0 r1).card ≤ 21` | U |
| `AspisFinalSumcheckModel.lean:568` theorem `all_zero_of_both_evals_zero_outside_bad2` | `(iota : K →+* E) (rho : K) (r0 r1 : Fin 22 → E) (hrho : rho ∉ bad2 iota r0 r1) (h0 : ∑ i : Fin 22, (iota rho) ^ i.val * r0 i = 0) (h1 : ∑ i : Fin 22, (iota rho) ^ i.val * r1 i = 0) : (∀ i, r0 i = 0) ∧ (∀ i, r1 i = 0)` | U |
| `AspisFinalSumcheckModel.lean:591` def `qweight` | `(iota : K →+* E) (rho : K) (B : Fin 22 → ℕ → E) : ℕ → E` | U |
| `AspisFinalSumcheckModel.lean:595` def `rhs2Of` | `(iota : K →+* E) (rho : K) (G : Fin 22 → E) : E` | U |
| `AspisFinalSumcheckModel.lean:599` def `secondResidual` | `(N : ℕ) (f : ℕ → E) (B : Fin 22 → ℕ → E) (G : Fin 22 → E) : Fin 22 → E` | U |
| `AspisFinalSumcheckModel.lean:603` theorem `query_identity` | `(iota : K →+* E) (rho : K) (N : ℕ) (f : ℕ → E) (B : Fin 22 → ℕ → E) (G : Fin 22 → E) : (∑ j ∈ range N, f j * qweight iota rho B j) - rhs2Of iota rho G = ∑ i : Fin 22, (iota rho) ^ i.val * secondResidual N f B G i` | U |
| `AspisFinalSumcheckModel.lean:631` theorem `stageCD_sound` | `(iota : K →+* E) (rounds : List (K × E × E)) (f W : ℕ → E) (B : Fin 22 → ℕ → E) (G : Fin 22 → E) (r0 : Fin 22 → E) (claim : E) (rho lam : K) (hC : ∑ i : Fin 22, (iota rho) ^ i.val * r0 i = 0) (hfinal : finalClaim iota ro…` | U |
| `AspisFinalSumcheckModel.lean:676` def `envelopeB` | `: ℚ` | U |
| `AspisFinalSumcheckModel.lean:679` def `cardK` | `: ℚ` | U |
| `AspisFinalSumcheckModel.lean:682` def `atomUpper` | `: ℚ` | U |
| `AspisFinalSumcheckModel.lean:684` theorem `ceil_mass_le` | `(M : ℕ) (hM : 0 < M) : ((⌈((2 : ℚ) ^ 256) / M⌉₊ : ℕ) : ℚ) / 2 ^ 256 ≤ 1 / (M : ℚ) + 1 / 2 ^ 256` | U |
| `AspisFinalSumcheckModel.lean:696` theorem `starts35_exceed` | `: (1 : ℚ) / 2 ^ 100 < 35 * envelopeB` | U |
| `AspisFinalSumcheckModel.lean:701` theorem `starts42_value` | `: 42 * envelopeB = 630 / 2 ^ 109` | U |
| `AspisFinalSumcheckModel.lean:706` theorem `new_row_cap_le_B` | `: 2 * atomUpper ≤ envelopeB` | U |
| `AspisFinalSumcheckModel.lean:714` theorem `perKind_margin` | `: 34 * envelopeB + 8 * (2 * atomUpper) + 6 * (1161 ^ 2 + 2965 ^ 2) / 2 ^ 256 + 1 / 2 ^ 126 + 1 / 2 ^ 454 < 1 / 2 ^ 100` | U |

### AspisPairResidualBridge

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisFinalSumcheckModel. Source SHA-256: `701c8a7621c2769041821c4436bcd56e01eddea7385535376eb4a93927c3b9aa`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisPairResidualBridge.lean:43` def `firstResiduals` | `(d : Data E) (q : Fin 22 → Fin 262144) : Fin 22 → E` | U |
| `AspisPairResidualBridge.lean:48` def `pairBad` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) : Finset K` | U |
| `AspisPairResidualBridge.lean:52` theorem `pairBad_card` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) : (pairBad iota d q).card ≤ 21` | U |
| `AspisPairResidualBridge.lean:56` theorem `firstResidual_eq_zero_iff` | `(d : Data E) (q : Fin 22 → Fin 262144) (i : Fin 22) : firstResiduals d q i = 0 ↔ match0 d (q i)` | U |
| `AspisPairResidualBridge.lean:63` theorem `batched_first_iff` | `(iota : K →+* E) (rho : K) (d : Data E) (q : Fin 22 → Fin 262144) : (∑ i : Fin 22, (iota rho) ^ i.val * firstResiduals d q i = 0) ↔ (∑ i : Fin 22, (iota rho) ^ i.val * AspisR1.FirstFold.foldWord d.alpha0 (AspisR1.TwoFold…` | U |
| `AspisPairResidualBridge.lean:73` theorem `residualPolynomial_same` | `(r : Fin 22 → E) : AspisFuture.StageD.residualPolynomial r = AspisR1.ResidualBatch.residualPolynomial r` | U |
| `AspisPairResidualBridge.lean:77` theorem `pairBad_eq_rhoBad_of_match0` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (hfirst : ∀ i, match0 d (q i)) : pairBad iota d q = AspisR1.QueryResidualBridge.rhoBad iota d q` | U |
| `AspisPairResidualBridge.lean:104` theorem `pair_all_zero` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho : K) (hrho : rho ∉ pairBad iota d q) (h0 : ∑ i : Fin 22, (iota rho) ^ i.val * firstResiduals d q i = 0) (h1 : ∑ i : Fin 22, (iota rho) ^ i.val * AspisR1.QueryR…` | U |
| `AspisPairResidualBridge.lean:117` theorem `pair_queries_match` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho : K) (hrho : rho ∉ pairBad iota d q) (h0 : ∑ i : Fin 22, (iota rho) ^ i.val * firstResiduals d q i = 0) (hbatch : ∑ i : Fin 22, (iota rho) ^ i.val * AspisR1.Qu…` | U |
| `AspisPairResidualBridge.lean:131` theorem `pair_false_claims_query_containment` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho : K) (hgood : Good d) (haccepted : AcceptedPairing d) (hnot : ¬ Claims d) (hrho : rho ∉ pairBad iota d q) (h0 : ∑ i : Fin 22, (iota rho) ^ i.val * firstResidua…` | U |
| `AspisPairResidualBridge.lean:145` theorem `queries_match_from_pair` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho : K) (hrho : rho ∉ AspisR1.QueryResidualBridge.rhoBad iota d q) (hfirst : ∀ i, match0 d (q i)) (hbatch : ∑ i : Fin 22, (iota rho) ^ i.val * AspisR1.QueryResidu…` | U |
| `AspisPairResidualBridge.lean:165` theorem `pair_accumulated_false_claims_containment` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho : K) (hgood : Good d) (haccepted : AcceptedPairing d) (hnot : ¬ Claims d) (hrho : rho ∉ pairBad iota d q) (hfirstBatch : (∑ i : Fin 22, (iota rho) ^ i.val * As…` | U |

### AspisAcceptanceAlgebra

claim0/lamBadSet/lambdaBad/FinalCheck are algebra with pair parameters, independent of payload ownership.

Local imports: AspisPairResidualBridge. Source SHA-256: `47ffafbbeb0b830185e7b99f3808a96fa2e13ce972d73e5b658e31625b856b97`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisAcceptanceAlgebra.lean:42` def `natVec` | `(v : Fin 64 → E) : ℕ → E` | U |
| `AspisAcceptanceAlgebra.lean:44` theorem `sum_natVec` | `(N : ℕ) (hN : N = 64) (a b : Fin 64 → E) : ∑ j ∈ range N, natVec a j * natVec b j = ∑ j : Fin 64, a j * b j` | U |
| `AspisAcceptanceAlgebra.lean:53` def `relW` | `(d : Data E) : Fin 64 → E` | U |
| `AspisAcceptanceAlgebra.lean:59` theorem `relation_sum` | `(N : ℕ) (hN : N = 64) (d : Data E) : ∑ j ∈ range N, natVec d.f j * natVec (relW d) j = AspisR1.RoundPairing.dot d.f (relW d)` | U |
| `AspisAcceptanceAlgebra.lean:65` theorem `residualPolynomial_neg` | `(r : Fin 22 → E) : residualPolynomial (fun i => - r i) = - residualPolynomial r` | U |
| `AspisAcceptanceAlgebra.lean:71` theorem `bad2_neg` | `(iota : K →+* E) (r0 r1 : Fin 22 → E) : bad2 iota r0 (fun i => - r1 i) = bad2 iota r0 r1` | U |
| `AspisAcceptanceAlgebra.lean:85` theorem `chainBad_index` | `(iota : K →+* E) : ∀ (xs : List (K × E × E)) (f u : ℕ → E) (cl : E), chainBad iota xs f u cl → ∃ b, ∃ hb : b < xs.length, (xs[b]'hb).1 ∈ roundBad iota (roundPoly (2 ^ (xs.length - b - 1)) (foldAll iota ((xs.take b).map P…` | U |
| `AspisAcceptanceAlgebra.lean:108` theorem `not_chainBad_of_index` | `(iota : K →+* E) (xs : List (K × E × E)) (f u : ℕ → E) (cl : E) (h : ∀ b (hb : b < xs.length), (xs[b]'hb).1 ∉ roundBad iota (roundPoly (2 ^ (xs.length - b - 1)) (foldAll iota ((xs.take b).map Prod.fst) f) (foldAll iota (…` | U |
| `AspisAcceptanceAlgebra.lean:123` def `basisE` | `(iota : K →+* E) (q : Fin 22 → Fin 262144) : Fin 22 → ℕ → E` | U |
| `AspisAcceptanceAlgebra.lean:127` theorem `secondResidual_eq_neg` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (N : ℕ) (hN : N = 64) : secondResidual N (natVec d.f) (basisE iota q) (QueryResidualBridge.values d q) = fun i => - QueryResidualBridge.residuals d q i` | U |
| `AspisAcceptanceAlgebra.lean:144` theorem `rhs2Of_values` | `(iota : K →+* E) (rho : K) (d : Data E) (q : Fin 22 → Fin 262144) : rhs2Of iota rho (QueryResidualBridge.values d q) = ∑ i : Fin 22, (iota rho) ^ i.val * QueryResidualBridge.values d q i` | U |
| `AspisAcceptanceAlgebra.lean:154` def `SWg` | `(d : Data E) : E` | U |
| `AspisAcceptanceAlgebra.lean:157` def `Swg` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho : K) : E` | U |
| `AspisAcceptanceAlgebra.lean:161` def `uvecg` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho lam : K) : ℕ → E` | U |
| `AspisAcceptanceAlgebra.lean:165` def `claim0` | `(iota : K →+* E) (claimS rhs2 : E) (lam : K) : E` | U |
| `AspisAcceptanceAlgebra.lean:168` def `lamBadSet` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho : K) (claimS rhs2 : E) : Finset K` | U |
| `AspisAcceptanceAlgebra.lean:174` def `roundBadSet` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho lam : K) (claimS rhs2 : E) (b : ℕ) (pre : List (K × E × E)) (c0 c2 : E) : Finset K` | U |
| `AspisAcceptanceAlgebra.lean:183` def `FirstBatch` | `(iota : K →+* E) (rho : K) (d : Data E) (q : Fin 22 → Fin 262144) : Prop` | U |
| `AspisAcceptanceAlgebra.lean:187` def `FinalCheck` | `(iota : K →+* E) (rounds : List (K × E × E)) (claimS rhs2 : E) (lam rho : K) (d : Data E) (q : Fin 22 → Fin 262144) : Prop` | U |
| `AspisAcceptanceAlgebra.lean:195` theorem `rounds_ok` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho lam : K) (claimS rhs2 : E) (rounds : List (K × E × E)) (h6 : rounds.length = 6) (h : ∀ b (hb : b < rounds.length), (rounds[b]'hb).1 ∉ roundBadSet iota d q rho …` | U |
| `AspisAcceptanceAlgebra.lean:211` theorem `link_model` | `(iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho lam : K) (claimS : E) (rounds : List (K × E × E)) (h6 : rounds.length = 6) (hfirst : FirstBatch iota rho d q) (hfinal : FinalCheck iota rounds claimS (rhs2Of i…` | U |

### AspisPairResidualDensity

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisPairResidualBridge. Source SHA-256: `44d005accd5e1d5fec4f571b97af4fcb9484ee7229f71144757f24261a3e7adb`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisPairResidualDensity.lean:32` def `bad` | `(P : LiteralTranscript.Prefix) (v : AspisWideTower.WideExact) : Prop` | U |
| `AspisPairResidualDensity.lean:40` theorem `modulo_pair_bad_mass` | `{A K E : Type} [Fintype A] [Field K] [Fintype K] [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod P) E] {B n : Nat} (hn : 0 < n) (input : A ≃ Fin B) (output : Fin n ≃ K) (iota : K →+* E) (d : MatchingSupport.Data E) …` | U |
| `AspisPairResidualDensity.lean:59` theorem `pair_mean` | `(P : LiteralTranscript.Prefix) : mean (fun s : State => indicator (bad P (SelectedChallengeMap.sigma 32 s))) ≤ RhoSamplerBound.rhoCap` | U |
| `AspisPairResidualDensity.lean:74` theorem `row32_pair_density` | `(P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (hround : P.round = 32) : independentMean (LiteralTranscript.samp P.round P m).toProgram (fun v => indicator (LiteralOrdinaryDensity.event P m (bad P) v.2)) …` | U |
| `AspisPairResidualDensity.lean:86` theorem `bad_iff_r1_of_match0` | `(P : LiteralTranscript.Prefix) (v : AspisWideTower.WideExact) (d : MatchingSupport.Data AspisWideTower.WideExact) (q : Fin 22 → Fin 262144) (hread : LiteralRhoDensity.read P = some (d, q)) (hfirst : ∀ i, MatchingSupport.…` | U |

### AspisAcceptanceLink

AspisChecks stores m33/decode33; add derived-message equality. Keep generic hypothetical-message bad sets unrestricted.

Local imports: AspisAcceptanceAlgebra, AspisPairResidualDensity. Source SHA-256: `55b14b959c272508712a051849cedfbb551f2180b2c64added384ef37ea256c2`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisAcceptanceLink.lean:44` abbrev `EW` | `` | C |
| `AspisAcceptanceLink.lean:45` abbrev `KQ` | `` | C |
| `AspisAcceptanceLink.lean:46` abbrev `Rounds` | `` | C |
| `AspisAcceptanceLink.lean:47` abbrev `Codec` | `` | C |
| `AspisAcceptanceLink.lean:50` def `valueAt` | `(rs : Rounds) (i : ℕ) : Option EW` | U |
| `AspisAcceptanceLink.lean:58` def `roundsAt` | `(decodePair : Codec) (rs : Rounds) : ℕ → Option (List (KQ × EW × EW)) \| 0 => some [] \| b + 1 => (roundsAt decodePair rs b).bind fun pre => (valueAt rs (34 + b)).bind fun v => (rs[34 + b]?.bind fun mc => decodePair mc.1).…` | U |
| `AspisAcceptanceLink.lean:69` def `finalEvent` | `(decodePair : Codec) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (x : KQ) : Prop` | U |
| `AspisAcceptanceLink.lean:85` def `finalBad` | `(decodePair : Codec) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (c : LiteralTranscript.Challenge) : Prop` | U |
| `AspisAcceptanceLink.lean:92` def `bad` | `(decodePair : Codec) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (c : LiteralTranscript.Challenge) : Prop` | U |
| `AspisAcceptanceLink.lean:103` structure `AspisChecks` | `(decodePair : Codec) (pub : LiteralTranscript.Public) (rs : Rounds)` | C |
| `AspisAcceptanceLink.lean:167` theorem `hit_exists_index` | `{X M C : Type} (bd : FS.Prefix X M C → M → C → Prop) (x : X) : ∀ (rs prev : List (M × C)), GenericNoHit.hitFrom bd x prev rs → ∃ i, ∃ hi : i < rs.length, bd ⟨x, prev ++ rs.take i⟩ (rs[i]'hi).1 (rs[i]'hi).2 \| [], _, h => …` | U |
| `AspisAcceptanceLink.lean:179` theorem `getElem?_take_lt` | `(rs : Rounds) (n i : ℕ) (h : i < n) : (rs.take n)[i]? = rs[i]?` | U |
| `AspisAcceptanceLink.lean:183` theorem `getElem_of_getElem?` | `(rs : Rounds) (i : ℕ) (hi : i < rs.length) {x} (h : rs[i]? = some x) : rs[i]'hi = x` | U |
| `AspisAcceptanceLink.lean:187` theorem `round_take` | `(pub : LiteralTranscript.Public) (rs : Rounds) (n : ℕ) (h : n ≤ rs.length) : (⟨pub, rs.take n⟩ : LiteralTranscript.Prefix).round = n` | U |
| `AspisAcceptanceLink.lean:196` theorem `matching32` | `(c : AspisChecks decodePair pub rs) : LiteralMatchingData.read (rs.take 32) = some c.data` | C |
| `AspisAcceptanceLink.lean:209` theorem `queries32` | `(c : AspisChecks decodePair pub rs) : LiteralQueryRead.queriesAt (rs.take 32) 31 = some c.queries` | C |
| `AspisAcceptanceLink.lean:218` theorem `read32` | `(c : AspisChecks decodePair pub rs) : LiteralRhoDensity.read ⟨pub, rs.take 32⟩ = some (c.data, c.queries)` | C |
| `AspisAcceptanceLink.lean:242` theorem `rs32` | `(c : AspisChecks decodePair pub rs) : rs[32]? = some (c.m32, (TranscriptView.Value.ordinary c.rho, c.state32))` | C |
| `AspisAcceptanceLink.lean:247` theorem `valueAt32` | `(c : AspisChecks decodePair pub rs) (n : ℕ) (hn : 32 < n) : valueAt (rs.take n) 32 = some c.rho` | C |
| `AspisAcceptanceLink.lean:251` theorem `valueAt33` | `(c : AspisChecks decodePair pub rs) (n : ℕ) (hn : 33 < n) : valueAt (rs.take n) 33 = some c.lamV` | C |
| `AspisAcceptanceLink.lean:255` theorem `pair33` | `(c : AspisChecks decodePair pub rs) (n : ℕ) (hn : 33 < n) : ((rs.take n)[33]?).bind (fun mc => decodePair mc.1) = some (c.claimS, c.rhs2)` | C |
| `AspisAcceptanceLink.lean:259` theorem `roundsAt_take` | `(c : AspisChecks decodePair pub rs) : ∀ b, b ≤ 6 → ∀ n, 34 + b ≤ n → roundsAt decodePair (rs.take n) b = some (c.rounds.take b) \| 0, _, _, _ => by simp [roundsAt] \| b + 1, hb, n, hn => by obtain ⟨mb, vb, sb, hentry, hdec…` | C |
| `AspisAcceptanceLink.lean:285` theorem `bad_lt32` | `(P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (ch : LiteralTranscript.Challenge) (h : P.round < 32) : bad decodePair P m ch ↔ LiteralClassifier.bad P m ch` | C |
| `AspisAcceptanceLink.lean:291` theorem `bad_eq32` | `(P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (ch : LiteralTranscript.Challenge) (h : P.round = 32) : bad decodePair P m ch ↔ LiteralOrdinaryDensity.event P m (AspisPairResidual.Row32.bad P) ch` | C |
| `AspisAcceptanceLink.lean:297` theorem `bad_ge33` | `(P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (ch : LiteralTranscript.Challenge) (h : 33 ≤ P.round) : bad decodePair P m ch ↔ finalBad decodePair P m ch` | C |
| `AspisAcceptanceLink.lean:304` theorem `not_pair32` | `(c : AspisChecks decodePair pub rs) (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) : SelectedChallengeMap.rhoOf c.rho ∉ AspisPairResidual.pairBad LiteralOpeningView.eK c.data c.queries` | C |
| `AspisAcceptanceLink.lean:324` theorem `not_lam33` | `(c : AspisChecks decodePair pub rs) (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) : SelectedChallengeMap.rhoOf c.lamV ∉ lamBadSet LiteralOpeningView.eK c.data c.queries (SelectedChallengeMap.rhoOf c.rho) c.cl…` | C |
| `AspisAcceptanceLink.lean:358` theorem `not_rounds` | `(c : AspisChecks decodePair pub rs) (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) : ∀ b (hb : b < c.rounds.length), (c.rounds[b]'hb).1 ∉ roundBadSet LiteralOpeningView.eK c.data c.queries (SelectedChallengeMa…` | C |
| `AspisAcceptanceLink.lean:405` theorem `r1_noHit33` | `(c : AspisChecks decodePair pub rs) (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) (hres : ∀ i, QueryResidualBridge.residuals c.data c.queries i = 0) : ¬ GenericNoHit.hitFrom LiteralClassifier.bad pub [] (rs.t…` | C |
| `AspisAcceptanceLink.lean:434` theorem `accepted_of` | `(c : AspisChecks decodePair pub rs) (hdot : AspisR1.RoundPairing.dot c.data.f (relW c.data) = c.claimS) : MatchingSupport.AcceptedPairing c.data` | C |
| `AspisAcceptanceLink.lean:440` theorem `pairing_of` | `(c : AspisChecks decodePair pub rs) (hdot : AspisR1.RoundPairing.dot c.data.f (relW c.data) = c.claimS) : LiteralPairingChecks.checks (rs.take 33)` | C |
| `AspisAcceptanceLink.lean:446` theorem `batch_of` | `(c : AspisChecks decodePair pub rs) (hres : ∀ i, QueryResidualBridge.residuals c.data c.queries i = 0) : ∑ j : Fin 22, (LiteralOpeningView.eK (SelectedChallengeMap.rhoOf c.rho)) ^ j.val * QueryResidualBridge.residuals c.…` | C |
| `AspisAcceptanceLink.lean:457` theorem `checks_of` | `(c : AspisChecks decodePair pub rs) (hdot : AspisR1.RoundPairing.dot c.data.f (relW c.data) = c.claimS) (hmatch : ∀ i, MatchingSupport.match0 c.data (c.queries i)) (hres : ∀ i, QueryResidualBridge.residuals c.data c.quer…` | C |
| `AspisAcceptanceLink.lean:475` theorem `aspis_checks_noHit_r1_checks` | `(decodePair : Codec) (pub : LiteralTranscript.Public) (rs : Rounds) (c : AspisChecks decodePair pub rs) (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) : Nonempty (LiteralAcceptanceTerminal.Checks pub (rs.take …` | C |
| `AspisAcceptanceLink.lean:493` theorem `aspis_relation_of_checks` | `(decodePair : Codec) (decoder : LiteralByteProtocol.Decoder) (H : LiteralByteProtocol.Address → LiteralByteProtocol.State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (rs : Rounds) (hprefix : rs.tak…` | C |

### AspisRows40Labels

Labels 0xa0+i and QM31 challenge map unchanged.

Local imports: (none). Source SHA-256: `9adbf014dd18f15ee94eb79d380b04b96f5d4a45340552cf3dcbdf69336997c7`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40Labels.lean:23` def `rowCount` | `: Nat` | U |
| `AspisRows40Labels.lean:25` theorem `label_val` | `(n : Nat) (hn : n < 40) : (UnifiedLabels.label n).val = 160 + n` | U |
| `AspisRows40Labels.lean:30` theorem `label_injective` | `{i j : Nat} (hi : i < 40) (hj : j < 40) (h : UnifiedLabels.label i = UnifiedLabels.label j) : i = j` | U |
| `AspisRows40Labels.lean:36` theorem `row_label` | `(n : Nat) (hn : n < 40) : UnifiedLabels.row (UnifiedLabels.label n) = n` | U |
| `AspisRows40Labels.lean:40` theorem `row_label_r1` | `(n : Nat) (hn : n < 33) : row_label n (by omega) = UnifiedLabels.row_label n hn` | U |
| `AspisRows40Labels.lean:44` theorem `label_final_val` | `(n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) : 193 ≤ (UnifiedLabels.label n).val ∧ (UnifiedLabels.label n).val ≤ 199` | U |
| `AspisRows40Labels.lean:49` theorem `label_ne_r1` | `{i j : Nat} (hi : i < 33) (hlo : 33 ≤ j) (hj : j < 40) : UnifiedLabels.label i ≠ UnifiedLabels.label j` | U |
| `AspisRows40Labels.lean:56` theorem `params_lbl` | `(n : Nat) : SelectedTranscriptParams.params.lbl n = UnifiedLabels.label n` | U |
| `AspisRows40Labels.lean:62` theorem `sigma_qm31` | `(i : Nat) (h32 : 32 ≤ i) (s : AspisV8R19.SourceDuplexStep.State) : SelectedTranscriptParams.params.σ i s = R0P.SemSource.semChal s` | U |
| `AspisRows40Labels.lean:71` theorem `sigma_final_eq_rho` | `(i : Nat) (hlo : 33 ≤ i) (s : AspisV8R19.SourceDuplexStep.State) : SelectedTranscriptParams.params.σ i s = SelectedTranscriptParams.params.σ 32 s` | U |

### AspisRows40Protocol

Every row currently takes pf i; transcript_eq/chain_eq equate all rows to R1. Add causal execution with internal row 33; retain sampler/frame lemmas.

Local imports: AspisRows40Labels. Source SHA-256: `b7164ca6b7f39d52a6f0649cb35ade79156761f7db190970528840433f0f66cc`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40Protocol.lean:34` abbrev `p` | `` | C |
| `AspisRows40Protocol.lean:35` abbrev `L` | `` | C |
| `AspisRows40Protocol.lean:37` theorem `hD` | `: 5 ≤ p.D` | U |
| `AspisRows40Protocol.lean:42` def `samp` | `(i : Nat) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) : Sampler (Addr L) State LiteralTranscript.Challenge` | C |
| `AspisRows40Protocol.lean:47` def `byteSamp` | `(i : Nat) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) : Sampler Bytes State LiteralTranscript.Challenge` | C |
| `AspisRows40Protocol.lean:52` theorem `samp_r1` | `(i : Nat) (_hi : i < 33) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) : samp i P m = LiteralTranscript.samp i P m` | U |
| `AspisRows40Protocol.lean:55` theorem `byteSamp_r1` | `(i : Nat) (_hi : i < 33) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) : byteSamp i P m = LiteralByteSampler.samp i P m` | U |
| `AspisRows40Protocol.lean:60` theorem `row_final` | `(i : Nat) (hlo : 33 ≤ i) (hhi : i < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L) (m : SelectedTranscriptParams.Message) : UnifiedSampler.samp p hD i P (.payload m) = DuplexSample…` | U |
| `AspisRows40Protocol.lean:69` theorem `final_eval` | `(i : Nat) (hlo : 33 ≤ i) (hhi : i < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L) (m : SelectedTranscriptParams.Message) (H : Addr L → State) : let a` | U |
| `AspisRows40Protocol.lean:89` theorem `absorb_bytes` | `(i : Nat) (hi : i < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L) (m : SelectedTranscriptParams.Message) : (UnifiedSampler.absorb p i P m).toBytes = bytes (UnifiedSampler.stateOf …` | U |
| `AspisRows40Protocol.lean:99` theorem `squeeze_bytes` | `(s : State) : (squeezeA p s).toBytes = bytes s ++ [1]` | U |
| `AspisRows40Protocol.lean:102` theorem `advance_bytes` | `(s : State) : (advanceA p s).toBytes = bytes s ++ [2]` | U |
| `AspisRows40Protocol.lean:108` def `u32le` | `(x : Nat) : Bytes` | U |
| `AspisRows40Protocol.lean:110` theorem `u32le_length` | `(x : Nat) : (u32le x).length = 4` | U |
| `AspisRows40Protocol.lean:114` def `wideBytes` | `(limbs : List Nat) : Bytes` | U |
| `AspisRows40Protocol.lean:116` theorem `wideBytes_length` | `(limbs : List Nat) : (wideBytes limbs).length = 4 * limbs.length` | U |
| `AspisRows40Protocol.lean:126` def `Canonical` | `(limbs : List Nat) : Prop` | U |
| `AspisRows40Protocol.lean:129` def `claimsPayload` | `(claim rhs2 : List Nat) : Bytes` | U |
| `AspisRows40Protocol.lean:134` def `roundPayload` | `(c0 c2 : List Nat) : Bytes` | U |
| `AspisRows40Protocol.lean:136` theorem `pair_length` | `(x y : List Nat) (hx : x.length = 8) (hy : y.length = 8) : (wideBytes x ++ wideBytes y).length = 64` | U |
| `AspisRows40Protocol.lean:141` def `finalMessage` | `(payload : Bytes) (h : payload.length = 64) : SelectedTranscriptParams.Message` | U |
| `AspisRows40Protocol.lean:146` theorem `length64` | `: PublicInitFrame.lengthBytes 64 = [64, 0, 0, 0]` | U |
| `AspisRows40Protocol.lean:150` theorem `final_absorb_bytes` | `(i : Nat) (hi : i < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L) (payload : Bytes) (h : payload.length = 64) : (UnifiedSampler.absorb p i P (finalMessage payload h)).toBytes = by…` | U |
| `AspisRows40Protocol.lean:164` def `protocol` | `(decoder : LiteralByteProtocol.Decoder) (extractor : LiteralByteProtocol.Extractor` | C |
| `AspisRows40Protocol.lean:175` theorem `protocol_r` | `(D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) : (protocol D E).r = 40` | U |
| `AspisRows40Protocol.lean:178` theorem `protocol_samp` | `(D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) : (protocol D E).samp = (LiteralByteProtocol.protocol D E).samp` | U |
| `AspisRows40Protocol.lean:181` theorem `protocol_msg` | `(D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) : (protocol D E).msg = (LiteralByteProtocol.protocol D E).msg` | C |
| `AspisRows40Protocol.lean:184` theorem `protocol_decode` | `(D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) : (protocol D E).decode = (LiteralByteProtocol.protocol D E).decode` | U |
| `AspisRows40Protocol.lean:187` theorem `protocol_extract` | `(D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) : (protocol D E).extract = (LiteralByteProtocol.protocol D E).extract` | U |
| `AspisRows40Protocol.lean:191` theorem `transcript_eq` | `(D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) : (protocol D E).transcript H pub pf n = (LiteralByteP…` | C |
| `AspisRows40Protocol.lean:207` theorem `chain_eq` | `(D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (i : Nat) : (protocol D E).chain H pub pf i = (LiteralByteProtoc…` | C |
| `AspisRows40Protocol.lean:239` theorem `final_ne31` | `(i : Nat) (hlo : 33 ≤ i) : i ≠ 31` | U |
| `AspisRows40Protocol.lean:241` theorem `final_messageValid` | `(i : Nat) (hlo : 33 ≤ i) (m : SelectedTranscriptParams.Message) : UnifiedSampler.messageValid i (.payload m)` | U |
| `AspisRows40Protocol.lean:246` theorem `final_sigma_rho` | `(i : Nat) (hlo : 32 ≤ i) (s : State) : SelectedChallengeMap.rhoOf (p.σ i s) = R0P.SemSource.qm31Sample s` | U |
| `AspisRows40Protocol.lean:254` def `payloadOf` | `(m : TranscriptView.Message SelectedTranscriptParams.Message) : Option Bytes` | U |
| `AspisRows40Protocol.lean:259` theorem `payloadOf_final` | `(payload : Bytes) (h : payload.length = 64) : payloadOf (.payload (finalMessage payload h)) = some payload` | U |

### AspisRows40Literal

valid40 allows framed submitted payload at 33–39; transcript_take33 depends on global equality. Distinguish effective schedule and submitted 34–39.

Local imports: AspisRows40Protocol. Source SHA-256: `320b7590e6ffd87a06bdac3236c87773ef01ba08528b3e7d1d8ce568bedd06fd`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40Literal.lean:27` def `valid40` | `(n : Nat) (m : LiteralTranscript.Message) : Prop` | C |
| `AspisRows40Literal.lean:31` theorem `valid40_r1` | `(n : Nat) (hn : n < 33) (m : LiteralTranscript.Message) : valid40 n m ↔ LiteralTranscript.valid n m` | C |
| `AspisRows40Literal.lean:35` theorem `valid40_final` | `(n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) (payload : Bytes) (h : payload.length = 64) : valid40 n (.payload (Protocol.finalMessage payload h))` | C |
| `AspisRows40Literal.lean:44` theorem `valid40_final_payload` | `(n : Nat) (hlo : 33 ≤ n) (m : LiteralTranscript.Message) (h : valid40 n m) : ∃ b pl, m = .payload b ∧ Protocol.payloadOf (.payload b) = some pl` | C |
| `AspisRows40Literal.lean:52` theorem `enrich_final` | `(w : CanonicalCutEnrichedTranscript.Words) (n : Nat) (hlo : 33 ≤ n) (b : LiteralTranscript.BytesMessage) : LiteralDecoderEnrichment.message w n (.payload b) = .payload b` | C |
| `AspisRows40Literal.lean:58` theorem `erase_payload` | `(b : LiteralTranscript.BytesMessage) : LiteralTranscript.erase (.payload b) = .payload b` | C |
| `AspisRows40Literal.lean:66` theorem `transcript_statement` | `(pr : FS2.Protocol X M C W Pf I A) (H : I → A) (x : X) (π : Pf) (n : Nat) : (pr.transcript H x π n).statement = x` | C |
| `AspisRows40Literal.lean:72` theorem `transcript_length` | `(pr : FS2.Protocol X M C W Pf I A) (H : I → A) (x : X) (π : Pf) (n : Nat) : (pr.transcript H x π n).rounds.length = n` | C |
| `AspisRows40Literal.lean:81` theorem `transcript_take` | `(pr : FS2.Protocol X M C W Pf I A) (H : I → A) (x : X) (π : Pf) (k : Nat) : ∀ n, k ≤ n → (pr.transcript H x π n).rounds.take k = (pr.transcript H x π k).rounds` | C |
| `AspisRows40Literal.lean:102` theorem `transcript_take33` | `(D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) (hn : 33 ≤ n) : ((Protocol.protocol D E).transcript H …` | C |
| `AspisRows40Literal.lean:115` theorem `valid40_take33` | `(pf : LiteralByteProtocol.Proof) (h : ∀ i < 40, valid40 i (pf i)) : ∀ i < 33, LiteralTranscript.valid i (pf i)` | C |

### AspisAcceptanceLinkR40

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisAcceptanceLink, AspisRows40Literal. Source SHA-256: `67dc5e5d5eb7d17e0b006c6b1367810310fe56f96531da3a754a40279cbf2311`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisAcceptanceLinkR40.lean:20` theorem `aspis_relation` | `(decodePair : Codec) (decoder : LiteralByteProtocol.Decoder) (H : LiteralByteProtocol.Address → LiteralByteProtocol.State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (c : AspisChecks decodePair pub…` | R |

### AspisRowDensityGeneric

Finite-set sampler density independent of row33 provenance.

Local imports: (none). Source SHA-256: `f82ecabb6f783d431e652056e56968e276298511138099702f82e476cf74fa30`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRowDensityGeneric.lean:27` theorem `modulo_set_mass` | `{A K : Type} [Fintype A] [Fintype K] {B n : Nat} (hn : 0 < n) (input : A ≃ Fin B) (output : Fin n ≃ K) (S : Finset K) : mean (fun a : A => indicator (output (R0C.ModuloCounting.reduce hn (input a)) ∈ S)) ≤ (S.card : ℚ) *…` | U |
| `AspisRowDensityGeneric.lean:38` theorem `modulo_set_mass_le` | `{A K : Type} [Fintype A] [Fintype K] {B n : Nat} (hn : 0 < n) (input : A ≃ Fin B) (output : Fin n ≃ K) (S : Finset K) (k : Nat) (hS : S.card ≤ k) : mean (fun a : A => indicator (output (R0C.ModuloCounting.reduce hn (inpu…` | U |

### AspisRowDensityQM31

Exact capLambda/perElem constants, set/cardinality/density arithmetic unchanged.

Local imports: AspisFinalSumcheckModel, AspisRowDensityGeneric. Source SHA-256: `c0f466f74362fd81d2aaa3c8db1f2d945e0cf72354d6546936638e68450c0926`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRowDensityQM31.lean:49` abbrev `K` | `` | U |
| `AspisRowDensityQM31.lean:50` abbrev `E` | `` | U |
| `AspisRowDensityQM31.lean:52` abbrev `eK` | `: K →+* E` | U |
| `AspisRowDensityQM31.lean:58` def `perElem` | `: ℚ` | U |
| `AspisRowDensityQM31.lean:61` def `capLambda` | `: ℚ` | U |
| `AspisRowDensityQM31.lean:63` def `capRound` | `: ℚ` | U |
| `AspisRowDensityQM31.lean:65` def `capPair` | `: ℚ` | U |
| `AspisRowDensityQM31.lean:67` theorem `perElem_nonneg` | `: 0 ≤ perElem` | U |
| `AspisRowDensityQM31.lean:70` theorem `capPair_eq_rhoCap` | `: capPair = RhoSamplerBound.rhoCap` | U |
| `AspisRowDensityQM31.lean:73` theorem `perElem_eq` | `: perElem = 5444517880876220229045745149051146347265 / (2^256 : ℚ)` | U |
| `AspisRowDensityQM31.lean:77` theorem `capLambda_eq` | `: capLambda = 5444517880876220229045745149051146347265 / (2^256 : ℚ)` | U |
| `AspisRowDensityQM31.lean:81` theorem `capRound_eq` | `: capRound = 2 * 5444517880876220229045745149051146347265 / (2^256 : ℚ)` | U |
| `AspisRowDensityQM31.lean:85` theorem `capPair_eq` | `: capPair = 21 * 5444517880876220229045745149051146347265 / (2^256 : ℚ)` | U |
| `AspisRowDensityQM31.lean:89` theorem `perElem_le_slack` | `: perElem ≤ 1 / (P^4 : ℚ) + 1 / (2^256 : ℚ)` | U |
| `AspisRowDensityQM31.lean:94` theorem `two_neg_124_lt_perElem` | `: 1 / (2^124 : ℚ) < perElem` | U |
| `AspisRowDensityQM31.lean:97` theorem `capLambda_lt` | `: capLambda < 1 / (2^123 : ℚ)` | U |
| `AspisRowDensityQM31.lean:100` theorem `capRound_lt` | `: capRound < 1 / (2^122 : ℚ)` | U |
| `AspisRowDensityQM31.lean:103` theorem `capPair_lt` | `: capPair < 1 / (2^119 : ℚ)` | U |
| `AspisRowDensityQM31.lean:106` theorem `capLambda_le_capRound` | `: capLambda ≤ capRound` | U |
| `AspisRowDensityQM31.lean:109` theorem `capRound_le_capPair` | `: capRound ≤ capPair` | U |
| `AspisRowDensityQM31.lean:114` theorem `capLambda_le_rhoCap` | `: capLambda ≤ RhoSamplerBound.rhoCap` | U |
| `AspisRowDensityQM31.lean:117` theorem `capRound_le_rhoCap` | `: capRound ≤ RhoSamplerBound.rhoCap` | U |
| `AspisRowDensityQM31.lean:120` theorem `capPair_le_rhoCap` | `: capPair ≤ RhoSamplerBound.rhoCap` | U |
| `AspisRowDensityQM31.lean:127` theorem `qm31_set_mass` | `(S : Finset K) : mean (fun s : State => indicator (R0P.SemSource.qm31Sample s ∈ S)) ≤ (S.card : ℚ) * perElem` | U |
| `AspisRowDensityQM31.lean:135` theorem `qm31_set_mass_le` | `(S : Finset K) (k : Nat) (hS : S.card ≤ k) : mean (fun s : State => indicator (R0P.SemSource.qm31Sample s ∈ S)) ≤ (k : ℚ) * perElem` | U |
| `AspisRowDensityQM31.lean:145` theorem `modulo_bad_mass_recovered` | `{A K' E' : Type} [Fintype A] [Field K'] [Fintype K'] [Field E'] [Fintype E'] [DecidableEq E'] [Algebra (ZMod P) E'] {B n : Nat} (hn : 0 < n) (input : A ≃ Fin B) (output : Fin n ≃ K') (iota : K' →+* E') (d : MatchingSuppo…` | U |
| `AspisRowDensityQM31.lean:160` theorem `sigma_rho_of_ge` | `(n : Nat) (hn : 32 ≤ n) (s : State) : SelectedChallengeMap.rhoOf (SelectedChallengeMap.sigma n s) = R0P.SemSource.qm31Sample s` | U |
| `AspisRowDensityQM31.lean:174` def `setBad` | `{C X : Type} (read : C → Option X) (S : X → Finset K) (c : C) (v : E) : Prop` | U |
| `AspisRowDensityQM31.lean:180` def `setOf` | `{C X : Type} (read : C → Option X) (S : X → Finset K) (c : C) : Finset K` | U |
| `AspisRowDensityQM31.lean:185` theorem `setBad_iff` | `{C X : Type} (read : C → Option X) (S : X → Finset K) (c : C) (v : E) : setBad read S c v ↔ SelectedChallengeMap.rhoOf v ∈ setOf read S c` | U |
| `AspisRowDensityQM31.lean:192` theorem `setOf_card` | `{C X : Type} (read : C → Option X) (S : X → Finset K) (k : Nat) (hS : ∀ x, (S x).card ≤ k) (c : C) : (setOf read S c).card ≤ k` | U |
| `AspisRowDensityQM31.lean:201` theorem `row_mean` | `{C X : Type} (read : C → Option X) (S : X → Finset K) (k : Nat) (hS : ∀ x, (S x).card ≤ k) (n : Nat) (hn : 32 ≤ n) (c : C) : mean (fun s : State => indicator (setBad read S c (SelectedChallengeMap.sigma n s))) ≤ (k : ℚ) …` | U |
| `AspisRowDensityQM31.lean:213` theorem `combining_mean` | `{C X : Type} (read : C → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 1) (n : Nat) (hn : 32 ≤ n) (c : C) : mean (fun s : State => indicator (setBad read S c (SelectedChallengeMap.sigma n s))) ≤ capLambda` | U |
| `AspisRowDensityQM31.lean:221` theorem `round_mean` | `{C X : Type} (read : C → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 2) (n : Nat) (hn : 32 ≤ n) (c : C) : mean (fun s : State => indicator (setBad read S c (SelectedChallengeMap.sigma n s))) ≤ capRound` | U |
| `AspisRowDensityQM31.lean:229` theorem `pair_mean` | `{C X : Type} (read : C → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 21) (n : Nat) (hn : 32 ≤ n) (c : C) : mean (fun s : State => indicator (setBad read S c (SelectedChallengeMap.sigma n s))) ≤ capPair` | U |
| `AspisRowDensityQM31.lean:241` abbrev `RoundData` | `` | U |
| `AspisRowDensityQM31.lean:245` def `lambdaSet` | `(x : E × E) : Finset K` | U |
| `AspisRowDensityQM31.lean:248` def `roundSet` | `(x : RoundData) : Finset K` | U |
| `AspisRowDensityQM31.lean:253` def `pairSet` | `(x : (Fin 22 → E) × (Fin 22 → E)) : Finset K` | U |
| `AspisRowDensityQM31.lean:256` theorem `lambdaSet_card` | `(x : E × E) : (lambdaSet x).card ≤ 1` | U |
| `AspisRowDensityQM31.lean:259` theorem `roundSet_card` | `(x : RoundData) : (roundSet x).card ≤ 2` | U |
| `AspisRowDensityQM31.lean:262` theorem `pairSet_card` | `(x : (Fin 22 → E) × (Fin 22 → E)) : (pairSet x).card ≤ 21` | U |
| `AspisRowDensityQM31.lean:265` theorem `combining_mean_model` | `{C : Type} (read : C → Option (E × E)) (n : Nat) (hn : 32 ≤ n) (c : C) : mean (fun s : State => indicator (setBad read lambdaSet c (SelectedChallengeMap.sigma n s))) ≤ capLambda` | U |
| `AspisRowDensityQM31.lean:271` theorem `round_mean_model` | `{C : Type} (read : C → Option RoundData) (n : Nat) (hn : 32 ≤ n) (c : C) : mean (fun s : State => indicator (setBad read roundSet c (SelectedChallengeMap.sigma n s))) ≤ capRound` | U |
| `AspisRowDensityQM31.lean:277` theorem `pair_mean_model` | `{C : Type} (read : C → Option ((Fin 22 → E) × (Fin 22 → E))) (n : Nat) (hn : 32 ≤ n) (c : C) : mean (fun s : State => indicator (setBad read pairSet c (SelectedChallengeMap.sigma n s))) ≤ capPair` | U |

### AspisRowDensityCaps

Cap ordering unchanged.

Local imports: AspisRowDensityQM31. Source SHA-256: `d53896874901f9098e4e6930ceb78e334f12e81e51a104f95d79e90e730313ef`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRowDensityCaps.lean:19` theorem `budget32_eq_capPair` | `: LiteralClassifier.budget 32 = capPair` | U |
| `AspisRowDensityCaps.lean:23` theorem `capLambda_le_budget32` | `: capLambda ≤ LiteralClassifier.budget 32` | U |
| `AspisRowDensityCaps.lean:27` theorem `capRound_le_budget32` | `: capRound ≤ LiteralClassifier.budget 32` | U |
| `AspisRowDensityCaps.lean:31` theorem `capPair_le_B` | `: capPair ≤ PerAttemptEnvelope.B` | U |
| `AspisRowDensityCaps.lean:35` theorem `capRound_le_B` | `: capRound ≤ PerAttemptEnvelope.B` | U |
| `AspisRowDensityCaps.lean:38` theorem `capLambda_le_B` | `: capLambda ≤ PerAttemptEnvelope.B` | U |

### AspisClassifier40

Reads arbitrary claim/rhs2 payload at 33 and stored pair for later rounds; correct for effective transcript and broader attacker queries.

Local imports: AspisAcceptanceLink, AspisRowDensityCaps. Source SHA-256: `3a7ffd96e751fcdb39e72ecf160cdada95e3d16efa39a212f78d549db6f048ea`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisClassifier40.lean:37` def `budget40` | `(n : ℕ) : ℚ` | U |
| `AspisClassifier40.lean:44` theorem `budget40_lt32` | `(n : ℕ) (h : n < 32) : budget40 n = LiteralClassifier.budget n` | U |
| `AspisClassifier40.lean:47` theorem `budget40_32` | `: budget40 32 = LiteralClassifier.budget 32` | U |
| `AspisClassifier40.lean:52` theorem `literal_density` | `(decodePair : Codec) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (hi : P.round < 33) : independentMean (LiteralTranscript.samp P.round P m).toProgram (fun v => indicator (bad decodePair P m v.2)) ≤ bud…` | U |
| `AspisClassifier40.lean:76` theorem `erased_density` | `(decodePair : Codec) (w : Words) (P : ErasedPrefix) (m : ErasedMessage) (hi : P.round < 33) : independentMean (UnifiedSampler.samp SelectedTranscriptParams.params (by norm_num [SelectedTranscriptParams.params, SelectedTr…` | U |
| `AspisClassifier40.lean:88` abbrev `X33` | `` | U |
| `AspisClassifier40.lean:91` def `read33` | `(decodePair : Codec) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) : Option X33` | U |
| `AspisClassifier40.lean:97` def `S33` | `(x : X33) : Finset KQ` | U |
| `AspisClassifier40.lean:100` theorem `S33_card` | `(x : X33) : (S33 x).card ≤ 1` | U |
| `AspisClassifier40.lean:104` abbrev `XR` | `` | U |
| `AspisClassifier40.lean:108` def `readR` | `(decodePair : Codec) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) : Option XR` | U |
| `AspisClassifier40.lean:119` def `SR` | `(n : ℕ) (x : XR) : Finset KQ` | U |
| `AspisClassifier40.lean:123` theorem `SR_card` | `(n : ℕ) (x : XR) : (SR n x).card ≤ 2` | U |
| `AspisClassifier40.lean:128` theorem `finalEvent_iff33` | `(decodePair : Codec) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (x : KQ) (h : P.round = 33) : finalEvent decodePair P m x ↔ (match read33 decodePair P m with \| none => False \| some y => x ∈ S33 y)` | U |
| `AspisClassifier40.lean:147` theorem `finalEvent_iffR` | `(decodePair : Codec) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (x : KQ) (n : ℕ) (h : P.round = n) (hlo : 34 ≤ n) (hhi : n < 40) : finalEvent decodePair P m x ↔ (match readR decodePair P m with \| none…` | U |

### AspisRowCharge

Generic weighted charge/order bounds independent of effective-message selection.

Local imports: (none). Source SHA-256: `4e96e41dc759a0ae9f07c7e052caa25c5fdf04e599b00e53341ad1185ef590a2`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRowCharge.lean:37` def `cls` | `(n : Nat) : Nat` | U |
| `AspisRowCharge.lean:41` theorem `cls_sem` | `(k : Nat) (h0 : 0 < k) (h : k < 26) : cls k = 1` | U |
| `AspisRowCharge.lean:44` theorem `cls_open` | `(k : Nat) (hlo : 27 ≤ k) (hhi : k < 31) : cls k = 27` | U |
| `AspisRowCharge.lean:52` def `classCap` | `(n : Nat) : ℚ` | U |
| `AspisRowCharge.lean:58` theorem `classCap_congr` | `(i n : Nat) (h : cls i = cls n) : classCap i = classCap n` | U |
| `AspisRowCharge.lean:61` theorem `atom_nonneg` | `: 0 ≤ SemanticBudget.atom` | U |
| `AspisRowCharge.lean:65` theorem `sem_le` | `(i : Nat) (h0 : i ≠ 0) (hs : i < 26) : LiteralClassifier.budget i ≤ LiteralClassifier.budget 1` | U |
| `AspisRowCharge.lean:91` theorem `opening_parts` | `: OpeningSamplerBound.openingCap = LiteralOpeningDensity.gammaBudget + LiteralOpeningDensity.kappaBudget + 2 * LiteralOpeningDensity.foldBudget` | U |
| `AspisRowCharge.lean:98` theorem `open_le` | `(i : Nat) (hlo : 27 ≤ i) (hhi : i < 31) : LiteralClassifier.budget i ≤ OpeningSamplerBound.openingCap` | U |
| `AspisRowCharge.lean:119` theorem `classCap_of_one` | `(n : Nat) (h : cls n = 1) : classCap n = LiteralClassifier.budget 1` | U |
| `AspisRowCharge.lean:123` theorem `classCap_of_27` | `(n : Nat) (h : cls n = 27) : classCap n = OpeningSamplerBound.openingCap` | U |
| `AspisRowCharge.lean:127` theorem `classCap_of_single` | `(n k : Nat) (h : cls n = k) (h1 : k ≠ 1) (h27 : k ≠ 27) (h33 : k ≠ 33) : classCap n = LiteralClassifier.budget k` | U |
| `AspisRowCharge.lean:132` theorem `budget_le_own` | `(i : Nat) (hi : i < 33) : LiteralClassifier.budget i ≤ classCap i` | U |
| `AspisRowCharge.lean:160` theorem `budget_le_classCap` | `(i n : Nat) (hi : i < 33) (h : cls i = cls n) : LiteralClassifier.budget i ≤ classCap n` | U |
| `AspisRowCharge.lean:170` def `rowOf` | `(pub : UnifiedSampler.Public L) (a : Addr L) : Nat` | U |
| `AspisRowCharge.lean:176` theorem `decode_component` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (a : Addr L) (T : Table (Addr L) State) (own : BS (Addr L) State (List State)) (pend : List (Addr L × Option State)) (g : List State → List State → Joint…` | U |
| `AspisRowCharge.lean:202` theorem `component_bound_class` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (n : Nat) (hn : n < 33) (a : Addr L) (T : Table (Addr L) State) (own : BS (Addr L) State (List State)) (pend : List (Addr L × Option State)) (g : List St…` | U |
| `AspisRowCharge.lean:364` theorem `decoded_bound_class` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (a : Addr L) (T : Table (Addr L) State) (own : BS (Addr L) State (List State)) (pend : List (Addr L × Option State)) (g : List State → List State → Joint…` | U |
| `AspisRowCharge.lean:380` def `rawRow` | `(pub : UnifiedSampler.Public L) (a : Bytes) : Nat` | U |
| `AspisRowCharge.lean:386` theorem `raw_decoded_bound_class` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (a : Bytes) (T : Table Bytes State) (s : BS Bytes State (List State)) (ps : List (Bytes × Option State)) (g : List State → List State → JointTranscriptVi…` | U |
| `AspisRowCharge.lean:420` theorem `literal_decoded_classifier_le_class` | `(choose : WordChoice) (pub : LiteralTranscript.Public) (a : Bytes) (T : Table Bytes State) own pend g (hd : RawLiteralDecoderDensity.decode choose pub a T = some (own, pend, g)) : blaw g (fun out => indicator (RawAdaptiv…` | U |
| `AspisRowCharge.lean:450` def `charge` | `(pubChoice : RawAdaptiveLiteralDecoder.PublicChoice) (a : Bytes) (T : Table Bytes State) : ℚ` | U |
| `AspisRowCharge.lean:457` theorem `adaptive_decoded_classifier_le_charge` | `(pubChoice : RawAdaptiveLiteralDecoder.PublicChoice) (words : WordChoice) (a : Bytes) (T : Table Bytes State) own pend g (hd : RawAdaptiveLiteralDecoder.decode pubChoice words a T = some (own, pend, g)) : blaw g (fun out…` | U |
| `AspisRowCharge.lean:474` theorem `classCap_le_B` | `(n : Nat) : classCap n ≤ PerAttemptEnvelope.B` | U |
| `AspisRowCharge.lean:485` theorem `charge_le_B` | `(pubChoice : RawAdaptiveLiteralDecoder.PublicChoice) (a : Bytes) (T : Table Bytes State) : charge pubChoice a T ≤ PerAttemptEnvelope.B` | U |
| `AspisRowCharge.lean:493` theorem `adaptive_decoded_classifier_le_via_charge` | `(pubChoice : RawAdaptiveLiteralDecoder.PublicChoice) (words : WordChoice) (a : Bytes) (T : Table Bytes State) own pend g (hd : RawAdaptiveLiteralDecoder.decode pubChoice words a T = some (own, pend, g)) : blaw g (fun out…` | U |

### AspisRows40Context

Parses arbitrary row-33 frame by backward walk into row32; do not add computed-pair filter.

Local imports: AspisRows40Labels. Source SHA-256: `7050df5b6ea42d45b5c73fc5fb3bc9c390a6b64cdfff06ec8187a0dc38ab1518`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40Context.lean:27` structure `Context` | `(M : Type) (L : Nat)` | U |
| `AspisRows40Context.lean:41` def `back` | `(p : Params M Cv L) (T : Table (Addr L) State) : Nat → State → Option (Addr L × List (Addr L)) \| 0, x => (DuplexSeek.seek p T 2 x).map fun r => (r.1, []) \| k + 1, x => (DuplexSeek.seek p T 2 x).bind fun r => (parseAbsorb…` | U |
| `AspisRows40Context.lean:49` def `readTail` | `(p : Params M Cv L) : Nat → List (Addr L) → Option (List (Addr L × M)) \| _, [] => some [] \| j, a :: as => (parseAbsorb a).bind fun parsed => (IndexedMessage.read p j parsed.2.1 parsed.2.2).bind fun m => (readTail p (j + …` | U |
| `AspisRows40Context.lean:56` def `parse` | `(p : Params M Cv L) (pubBytes : Bytes) (tag : Byte) (n : Nat) (c : Addr L) (T : Table (Addr L) State) : Option (Context M L)` | U |
| `AspisRows40Context.lean:65` theorem `back_length` | `(p : Params M Cv L) (T : Table (Addr L) State) : ∀ (k : Nat) (x : State) (a32 : Addr L) (as : List (Addr L)), back p T k x = some (a32, as) → as.length = k` | U |
| `AspisRows40Context.lean:93` theorem `readTail_length` | `(p : Params M Cv L) : ∀ (as : List (Addr L)) (j : Nat) (out : List (Addr L × M)), readTail p j as = some out → out.length = as.length ∧ out.map Prod.fst = as` | U |
| `AspisRows40Context.lean:121` theorem `parse_sound` | `(p : Params M Cv L) (pubBytes : Bytes) (tag : Byte) (n : Nat) (c : Addr L) (T : Table (Addr L) State) (ctx : Context M L) (h : parse p pubBytes tag n c T = some ctx) : (∃ d, parseAbsorb c = some (ctx.endpoint, p.lbl n, d…` | U |
| `AspisRows40Context.lean:164` theorem `parse_row33` | `(p : Params M Cv L) (pubBytes : Bytes) (tag : Byte) (T : Table (Addr L) State) (x : State) (m : M) (a32 : Addr L) (xs : List State) (jc : JointContext.Context M L) (hs : DuplexSeek.seek p T 2 x = some (a32, xs)) (hj : Jo…` | U |

### AspisRows40Decoder

Generic dispatch for arbitrary final components and labels; retain unchanged.

Local imports: AspisRows40Labels. Source SHA-256: `89492450e1b8558f3873d6111e6877b7638a5b6f539dec1c35ea5542602ba80a`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40Decoder.lean:34` abbrev `UDec` | `(M Cv : Type) (L : Nat)` | U |
| `AspisRows40Decoder.lean:37` def `component` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (n : Nat) : UDec M Cv L` | U |
| `AspisRows40Decoder.lean:43` def `decode` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) : UDec M Cv L` | U |
| `AspisRows40Decoder.lean:54` def `rowOf` | `(pub : UnifiedSampler.Public L) (a : Addr L) : Option Nat` | U |
| `AspisRows40Decoder.lean:58` theorem `component_r1` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (n : Nat) (hn : n < 33) : component p hD pub fin n = UnifiedDecoder.component p hD pub n` | U |
| `AspisRows40Decoder.lean:63` theorem `component_final` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) : component p hD pub fin n = fin n` | U |
| `AspisRows40Decoder.lean:69` theorem `component_none` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (n : Nat) (hn : 40 ≤ n) : component p hD pub fin n = fun _ _ => none` | U |
| `AspisRows40Decoder.lean:75` theorem `decode_of_init_parse` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (a : Addr L) (T : Table (Addr L) State) (c1 : State) (hparse : PublicInitParse.parse pub.pubBytes a = some c1) : decode p hD pu…` | U |
| `AspisRows40Decoder.lean:82` theorem `decode_of_absorb` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (T : Table (Addr L) State) (s : State) (n : Nat) (data : Bytes) (hdata : data.length ≤ p.D) (hn : n < 40) (hl : p.lbl n = Unifi…` | U |
| `AspisRows40Decoder.lean:95` theorem `rowOf_absorb` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (s : State) (n : Nat) (data : Bytes) (hdata : data.length ≤ p.D) (hn : n < 40) (hl : p.lbl n = UnifiedLabels.label n) : rowOf pub (absorbA p s (p.lbl n) data hdata) = s…` | U |
| `AspisRows40Decoder.lean:107` theorem `decode_sound` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (a : Addr L) (T : Table (Addr L) State) (own : BS (Addr L) State (List State)) (pend : List (Addr L × Option State)) (g : List …` | U |
| `AspisRows40Decoder.lean:137` theorem `init_none_of_short` | `(pubBytes : Bytes) (a : Addr L) (h : a.toBytes.length < 75) : PublicInitParse.parse pubBytes a = none` | U |
| `AspisRows40Decoder.lean:148` theorem `decode_none_of_short` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (a : Addr L) (T : Table (Addr L) State) (hshort : a.toBytes.length < 34) : decode p hD pub fin a T = none` | U |
| `AspisRows40Decoder.lean:158` theorem `squeeze_none` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (s : State) (T : Table (Addr L) State) : decode p hD pub fin (squeezeA p s) T = none` | U |
| `AspisRows40Decoder.lean:165` theorem `advance_none` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (s : State) (T : Table (Addr L) State) : decode p hD pub fin (advanceA p s) T = none` | U |
| `AspisRows40Decoder.lean:175` theorem `r1_none_of_final` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (a : Addr L) (T : Table (Addr L) State) (s : State) (label : Byte) (data : Bytes) (hp : parseAbsorb a = some (s, label, data)) (hrow : 33 ≤ UnifiedLabels…` | U |
| `AspisRows40Decoder.lean:191` theorem `decode_eq_r1` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (a : Addr L) (T : Table (Addr L) State) (hrow : ∀ n, rowOf pub a = some n → n < 33) : decode p hD pub fin a T = UnifiedDecoder.…` | U |
| `AspisRows40Decoder.lean:211` theorem `decode_final` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (fin : Nat → UDec M Cv L) (a : Addr L) (T : Table (Addr L) State) (s : State) (label : Byte) (data : Bytes) (hp : parseAbsorb a = some (s, label, data)) …` | U |

### AspisRows40Final

Generic own/pending/output completion for arbitrary payloads; instantiate on actual derived frame.

Local imports: AspisRows40Context, AspisRows40Decoder. Source SHA-256: `fc45718161c029320de0b204861fed306851c28fb8436e1f0c202b399454930c`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40Final.lean:45` def `frameState` | `(a : Addr L) : State` | U |
| `AspisRows40Final.lean:48` def `frames` | `(ctx : Context.Context M L) : List (Addr L)` | U |
| `AspisRows40Final.lean:51` def `messages` | `(ctx : Context.Context M L) : List M` | U |
| `AspisRows40Final.lean:54` def `nexts` | `(ctx : Context.Context M L) : List State` | U |
| `AspisRows40Final.lean:58` def `squeezes` | `(p : Params M Cv L) (T : Table (Addr L) State) (ctx : Context.Context M L) : List (Addr L)` | U |
| `AspisRows40Final.lean:62` def `jointMissing` | `(p : Params M Cv L) (T : Table (Addr L) State) (ctx : Context.Context M L) : List (Addr L)` | U |
| `AspisRows40Final.lean:66` def `newMissing` | `(p : Params M Cv L) (T : Table (Addr L) State) (ctx : Context.Context M L) : List (Addr L)` | U |
| `AspisRows40Final.lean:70` def `missing` | `(p : Params M Cv L) (T : Table (Addr L) State) (ctx : Context.Context M L) : List (Addr L)` | U |
| `AspisRows40Final.lean:75` def `laterRows` | `(σ : Nat → State → Cv) (ans : Addr L → State) : Nat → List (M × Addr L × State) → List (M × Chal Cv) \| _, [] => [] \| i, (m, sq, x) :: rest => (m, (σ i (ans sq), x)) :: laterRows σ ans (i + 1) rest theorem laterRows_lengt…` | U |
| `AspisRows40Final.lean:80` theorem `laterRows_length` | `(σ : Nat → State → Cv) (ans : Addr L → State) : ∀ (i : Nat) (xs : List (M × Addr L × State)), (laterRows σ ans i xs).length = xs.length` | U |
| `AspisRows40Final.lean:90` def `prefixOf` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (T : Table (Addr L) State) (ctx : Context.Context M L) (as : List State) : UnifiedSampler.Prefix M Cv L` | U |
| `AspisRows40Final.lean:99` def `output` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (T : Table (Addr L) State) (n : Nat) (ctx : Context.Context M L) (x : State) (as : List State) : JointTranscriptView.Output M Cv L` | U |
| `AspisRows40Final.lean:108` def `decode` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (n : Nat) : Dec (UnifiedSampler.Public L) (Message M) (Challenge Cv) (Addr L) State State` | U |
| `AspisRows40Final.lean:114` def `component` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (n : Nat) : Decoder.UDec M Cv L` | U |
| `AspisRows40Final.lean:118` theorem `decode_of_parse` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (n : Nat) (c : Addr L) (T : Table (Addr L) State) (ctx : Context.Context M L) (h : Context.parse p pub.pubBytes pub.tag n c T = some ctx) : decode p pub n c T = some (Q…` | U |
| `AspisRows40Final.lean:125` theorem `decode_sound` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (n : Nat) (c : Addr L) (T : Table (Addr L) State) (own : BS (Addr L) State State) (pend : List (Addr L × Option State)) (g : State → List State → JointTranscriptView.Ou…` | U |
| `AspisRows40Final.lean:142` theorem `prefixOf_length` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (T : Table (Addr L) State) (n : Nat) (hlo : 33 ≤ n) (c : Addr L) (ctx : Context.Context M L) (hp : Context.parse p pub.pubBytes pub.tag n c T = some ctx) (as : List Sta…` | U |
| `AspisRows40Final.lean:157` theorem `messageValid_final` | `(n : Nat) (hlo : 33 ≤ n) (m : M) : UnifiedSampler.messageValid n (.payload m)` | U |
| `AspisRows40Final.lean:162` theorem `output_append` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (T : Table (Addr L) State) (n : Nat) (ctx : Context.Context M L) (as bs : List State) (x : State) (hlen : as.length = (missing p T ctx).length) : output p pub T n ctx x…` | U |
| `AspisRows40Final.lean:174` theorem `background_sampler_law` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (T : Table (Addr L) State) (n : Nat) (hlo : 33 ≤ n) (ctx : Context.Context M L) (c : Addr L) (obs : JointTranscriptView.Output M Cv L → ℚ) : blaw (output…` | U |
| `AspisRows40Final.lean:206` theorem `decoded_bound` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (n : Nat) (hlo : 33 ≤ n) (c : Addr L) (T : Table (Addr L) State) (own : BS (Addr L) State State) (pend : List (Addr L × Option State)) (g : State → List …` | U |
| `AspisRows40Final.lean:230` theorem `component_bound` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L) (n : Nat) (hlo : 33 ≤ n) (c : Addr L) (T : Table (Addr L) State) (own : BS (Addr L) State (List State)) (pend : List (Addr L × Option State)) (g : List S…` | U |
| `AspisRows40Final.lean:252` theorem `missing_canonical` | `(p : Params M Cv L) (T : Table (Addr L) State) (ctx : Context.Context M L) (a : Addr L) (ha : a ∈ missing p T ctx) : Canonical a` | U |
| `AspisRows40Final.lean:261` theorem `decode_good` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (n : Nat) (c : Addr L) (hc : Canonical c) (T : Table (Addr L) State) (own : BS (Addr L) State State) (pend : List (Addr L × Option State)) (g : State → List State → Joi…` | U |
| `AspisRows40Final.lean:270` theorem `component_good` | `(p : Params M Cv L) (pub : UnifiedSampler.Public L) (n : Nat) (c : Addr L) (hc : Canonical c) (T : Table (Addr L) State) (own : BS (Addr L) State (List State)) (pend : List (Addr L × Option State)) (g : List State → List…` | U |

### AspisRows40FinalByte

Byte decoder remains broad for adversarial prequeries; no provenance filter.

Local imports: AspisRows40Final. Source SHA-256: `d19ccb79736e71c02b14a14b253ea9bdf850cb07edba898c6e62ddc91e355e0c`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40FinalByte.lean:34` abbrev `p` | `` | U |
| `AspisRows40FinalByte.lean:35` abbrev `L` | `` | U |
| `AspisRows40FinalByte.lean:37` theorem `hD` | `: 5 ≤ p.D` | U |
| `AspisRows40FinalByte.lean:40` abbrev `BDec` | `` | U |
| `AspisRows40FinalByte.lean:44` def `select` | `(n : Nat) (a : Addr L) (T : Table (Addr L) State) : Option (UnifiedSampler.Public L)` | U |
| `AspisRows40FinalByte.lean:49` def `atCanonical` | `(pub : UnifiedSampler.Public L) (n : Nat) (a : AddrC L) (T : Table Bytes State) : Option (RawUnifiedDecoder.Completion SelectedTranscriptParams.Message LiteralTranscript.E L)` | U |
| `AspisRows40FinalByte.lean:58` def `fin` | `(n : Nat) : BDec` | U |
| `AspisRows40FinalByte.lean:64` theorem `atCanonical_of_component` | `(pub : UnifiedSampler.Public L) (n : Nat) (a : AddrC L) (T : Table Bytes State) (s : BS (Addr L) State (List State)) (ps : List (Addr L × Option State)) (g : List State → List State → JointTranscriptView.Output SelectedT…` | U |
| `AspisRows40FinalByte.lean:88` theorem `fin_bound` | `(n : Nat) (hlo : 33 ≤ n) (a : Bytes) (T : Table Bytes State) (own : BS Bytes State (List State)) (pend : List (Bytes × Option State)) (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput) (hd : fin n a T…` | U |
| `AspisRows40FinalByte.lean:134` theorem `fin_isSome` | `(n : Nat) (c : Addr L) (T : Table Bytes State) (pub : UnifiedSampler.Public L) (ctx : Context.Context SelectedTranscriptParams.Message L) (hc : CanonicalByteAddress.Canonical c) (hs : select n c (RawBoundedTrace.table L …` | U |

### AspisRowDensitySampler

Fixed-prefix/hypothetical-message density; same sampler applied to computed payload.

Local imports: AspisRowDensityQM31. Source SHA-256: `556cd7d7ca803b0a81fcb8ab83a55837205a82a118d3dc367758d33ab8370ffd`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRowDensitySampler.lean:46` def `ordEvent` | `(bad : E → Prop) (ch : TranscriptView.Challenge E) : Prop` | U |
| `AspisRowDensitySampler.lean:52` theorem `selected_sigma_rho` | `(i : Nat) (hi : 32 ≤ i) (s : State) : SelectedChallengeMap.rhoOf (SelectedTranscriptParams.params.σ i s) = R0P.SemSource.qm31Sample s` | U |
| `AspisRowDensitySampler.lean:59` theorem `unified_row_density` | `{M : Type} {L : Nat} (p : FS2.Duplex.Params M E L) (hD : 5 ≤ p.D) (i : Nat) (P : UnifiedSampler.Prefix M E L) (m : TranscriptView.Message M) (hi31 : i ≠ 31) (hm : UnifiedSampler.messageValid i m) (hσ : ∀ s, SelectedChall…` | U |
| `AspisRowDensitySampler.lean:74` theorem `unified_read_density` | `{M : Type} {L : Nat} {X : Type} (read : UnifiedSampler.Prefix M E L × TranscriptView.Message M → Option X) (S : X → Finset K) (k : Nat) (hS : ∀ x, (S x).card ≤ k) (p : FS2.Duplex.Params M E L) (hD : 5 ≤ p.D) (i : Nat) (P…` | U |
| `AspisRowDensitySampler.lean:90` theorem `combining_unified_density` | `{M : Type} {L : Nat} {X : Type} (read : UnifiedSampler.Prefix M E L × TranscriptView.Message M → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 1) (p : FS2.Duplex.Params M E L) (hD : 5 ≤ p.D) (i : Nat) (P : Unified…` | U |
| `AspisRowDensitySampler.lean:102` theorem `round_unified_density` | `{M : Type} {L : Nat} {X : Type} (read : UnifiedSampler.Prefix M E L × TranscriptView.Message M → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 2) (p : FS2.Duplex.Params M E L) (hD : 5 ≤ p.D) (i : Nat) (P : Unified…` | U |
| `AspisRowDensitySampler.lean:114` theorem `pair_unified_density` | `{M : Type} {L : Nat} {X : Type} (read : UnifiedSampler.Prefix M E L × TranscriptView.Message M → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 21) (p : FS2.Duplex.Params M E L) (hD : 5 ≤ p.D) (i : Nat) (P : Unifie…` | U |
| `AspisRowDensitySampler.lean:128` theorem `pair_row32_density` | `{X : Type} (read : LiteralTranscript.Prefix → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 21) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (hround : P.round = 32) : independentMean (LiteralTran…` | U |
| `AspisRowDensitySampler.lean:142` theorem `rho_bad_eq` | `(P : LiteralTranscript.Prefix) : LiteralRhoDensity.bad P = setBad LiteralRhoDensity.read (fun dq => QueryResidualBridge.rhoBad LiteralOpeningView.eK dq.1 dq.2) P` | U |
| `AspisRowDensitySampler.lean:152` theorem `rho_mean_recovered` | `(P : LiteralTranscript.Prefix) : mean (fun s : State => indicator (LiteralRhoDensity.bad P (SelectedChallengeMap.sigma 32 s))) ≤ RhoSamplerBound.rhoCap` | U |
| `AspisRowDensitySampler.lean:161` theorem `row32_density_recovered` | `(P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (hround : P.round = 32) : independentMean (LiteralTranscript.samp P.round P m).toProgram (fun v => indicator (LiteralOrdinaryDensity.event P m (LiteralRhoDen…` | U |

### AspisRows40FinalDensity

Broad decoded/component capLambda/cardinality≤1 and capRound laws; retain for arbitrary prequeried pairs.

Local imports: AspisRowDensitySampler, AspisRows40Final. Source SHA-256: `b5e8487fc4072c988a4be17a72a6b08cd8518561e799d0bcaea5be94dc792acd`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40FinalDensity.lean:28` theorem `combining_decoded` | `{M : Type} {L : Nat} {X : Type} (read : UnifiedSampler.Prefix M E L × TranscriptView.Message M → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 1) (p : FS2.Duplex.Params M E L) (hD : 5 ≤ p.D) (hσ : ∀ s, SelectedCha…` | U |
| `AspisRows40FinalDensity.lean:44` theorem `round_decoded` | `{M : Type} {L : Nat} {X : Type} (read : UnifiedSampler.Prefix M E L × TranscriptView.Message M → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 2) (p : FS2.Duplex.Params M E L) (hD : 5 ≤ p.D) (n : Nat) (hlo : 34 ≤ …` | U |
| `AspisRows40FinalDensity.lean:60` theorem `combining_component` | `{M : Type} {L : Nat} {X : Type} (read : UnifiedSampler.Prefix M E L × TranscriptView.Message M → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 1) (p : FS2.Duplex.Params M E L) (hD : 5 ≤ p.D) (hσ : ∀ s, SelectedCha…` | U |
| `AspisRows40FinalDensity.lean:75` theorem `round_component` | `{M : Type} {L : Nat} {X : Type} (read : UnifiedSampler.Prefix M E L × TranscriptView.Message M → Option X) (S : X → Finset K) (hS : ∀ x, (S x).card ≤ 2) (p : FS2.Duplex.Params M E L) (hD : 5 ≤ p.D) (n : Nat) (hlo : 34 ≤ …` | U |

### AspisWeightedFirstRead

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: (none). Source SHA-256: `6a7d07152294d78bb93c7d02fce560f5023ce564e65d31bbf6aeed337f311a1e`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisWeightedFirstRead.lean:41` def `WeightedReadsBound` | `{X M C I A Y O : Type} [DecidableEq I] (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) : Program I A O → Table I A → ℚ → Prop \| .done _, _, W => 0 ≤ W \| .ask i next, t, W => match t i with \| some a => WeightedReadsBound…` | U |
| `AspisWeightedFirstRead.lean:55` theorem `weighted_decoded_first_read_bound` | `{X M C Pf I A Y : Type} [DecidableEq I] [Inhabited A] [Fintype A] [Nonempty A] (dec : Dec X M C I A Y) (bad : Prefix X M C → M → Table I A → C → Prop) (wt : I → Table I A → ℚ) (q : Program I A (Pf × Bool)) (t : Table I A…` | U |
| `AspisWeightedFirstRead.lean:161` theorem `uniform_weighted_of_count` | `{X M C I A Y O : Type} [DecidableEq I] (dec : Dec X M C I A Y) (ε : ℚ) (hε : 0 ≤ ε) : ∀ (q : Program I A O) (t : Table I A) (N : Nat), DecoderReadsBound dec q t N → WeightedReadsBound dec (fun _ _ => ε) q t ((N : ℚ) * ε)` | U |
| `AspisWeightedFirstRead.lean:194` theorem `decoded_first_read_bound_via_weighted` | `{X M C Pf I A Y : Type} [DecidableEq I] [Inhabited A] [Fintype A] [Nonempty A] (dec : Dec X M C I A Y) (bad : Prefix X M C → M → Table I A → C → Prop) (ε : ℚ) (q : Program I A (Pf × Bool)) (t : Table I A) (N : Nat) (hε :…` | U |
| `AspisWeightedFirstRead.lean:206` def `decoderFirstWeight` | `{X M C I A Y : Type} [DecidableEq I] (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) : Table I A → List (I × A) → ℚ \| _, [] => 0 \| t, (i, a) :: rest => (if t i = none ∧ dec i t ≠ none then wt i t else 0) + decoderFirstW…` | U |
| `AspisWeightedFirstRead.lean:215` theorem `weightedReadsBound_of_traces` | `{X M C I A Y O : Type} [DecidableEq I] [Nonempty A] (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (p : Program I A O) : ∀ (t : Table I A) (W : ℚ), (∀ H : I → A, decoderFirstWeight dec wt t (eval (complete t H) p).1 ≤ …` | U |
| `AspisWeightedFirstRead.lean:263` theorem `decoderFirstWeight_append` | `{X M C I A Y : Type} [DecidableEq I] (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (t : Table I A) (pre tail : List (I × A)) : decoderFirstWeight dec wt t (pre ++ tail) = decoderFirstWeight dec wt t pre + decoderFirst…` | U |
| `AspisWeightedFirstRead.lean:278` theorem `decoderFirstWeight_le_count_mul` | `{X M C I A Y : Type} [DecidableEq I] (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (w : ℚ) (hwt : ∀ i t, wt i t ≤ w) : ∀ (t : Table I A) (tr : List (I × A)), decoderFirstWeight dec wt t tr ≤ (decoderFirstReads dec t t…` | U |
| `AspisWeightedFirstRead.lean:300` theorem `decoderFirstWeight_const` | `{X M C I A Y : Type} [DecidableEq I] (dec : Dec X M C I A Y) (ε : ℚ) : ∀ (t : Table I A) (tr : List (I × A)), decoderFirstWeight dec (fun _ _ => ε) t tr = (decoderFirstReads dec t tr : ℚ) * ε` | U |

### AspisRows40Starts

Starts verifier uses fixed-message protocol; start bounds must instantiate actual derived row-33 message.

Local imports: AspisRows40Decoder, AspisRows40Protocol, AspisWeightedFirstRead. Source SHA-256: `7072777dff57cd6e7e552a28944bb49b110dd2032c57993ea0c77294fdcb46bf`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40Starts.lean:37` abbrev `BDec` | `` | C |
| `AspisRows40Starts.lean:43` def `parseBytes` | `(b : Bytes) : Option (State × AspisV8R19.DuplexFrames.Byte × Bytes)` | C |
| `AspisRows40Starts.lean:46` theorem `parseAbsorb_eq` | `(a : Addr L) : parseAbsorb a = parseBytes a.toBytes` | C |
| `AspisRows40Starts.lean:49` def `finalRow` | `(a : Bytes) : Option Nat` | C |
| `AspisRows40Starts.lean:54` theorem `finalRow_sound` | `(a : Bytes) (n : Nat) (h : finalRow a = some n) : ∃ s label data, parseBytes a = some (s, label, data) ∧ UnifiedLabels.row label = n ∧ 33 ≤ n ∧ n < 40` | C |
| `AspisRows40Starts.lean:70` theorem `finalRow_absorb` | `(s : State) (n : Nat) (hn : n < 40) (data : Bytes) (hd : data.length ≤ p.D) : finalRow (absorbA p s (p.lbl n) data hd).toBytes = if 33 ≤ n then some n else none` | C |
| `AspisRows40Starts.lean:81` theorem `finalRow_short` | `(a : Bytes) (h : a.length < 34) : finalRow a = none` | C |
| `AspisRows40Starts.lean:87` theorem `dec_none_of_finalRow` | `(a : Bytes) (T : Table Bytes State) (n : Nat) (h : finalRow a = some n) : dec a T = none` | C |
| `AspisRows40Starts.lean:111` def `decAspis` | `(fin : Nat → BDec) : BDec` | C |
| `AspisRows40Starts.lean:119` theorem `decAspis_of_r1` | `(fin : Nat → BDec) (a : Bytes) (T : Table Bytes State) (h : dec a T ≠ none) : decAspis fin a T = dec a T` | C |
| `AspisRows40Starts.lean:126` theorem `decAspis_final` | `(fin : Nat → BDec) (a : Bytes) (T : Table Bytes State) (n : Nat) (h : finalRow a = some n) : decAspis fin a T = fin n a T` | C |
| `AspisRows40Starts.lean:132` theorem `decAspis_none` | `(fin : Nat → BDec) (a : Bytes) (T : Table Bytes State) (hd : dec a T = none) (hf : finalRow a = none) : decAspis fin a T = none` | C |
| `AspisRows40Starts.lean:138` theorem `aspis_squeeze` | `(fin : Nat → BDec) (s : State) (T : Table Bytes State) : decAspis fin (squeezeA p s).toBytes T = none` | C |
| `AspisRows40Starts.lean:143` theorem `aspis_advance` | `(fin : Nat → BDec) (s : State) (T : Table Bytes State) : decAspis fin (advanceA p s).toBytes T = none` | C |
| `AspisRows40Starts.lean:148` theorem `aspis_row_zero` | `(fin : Nat → BDec) (s : State) (T : Table Bytes State) : decAspis fin (PublicInitFrame.row0 p (by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]) s).toBytes T = none` | C |
| `AspisRows40Starts.lean:160` theorem `query_tail_zero` | `{C : Type} (fin : Nat → BDec) (H : Addr L → State) (out : List State → List State → C) (n : Nat) (s : State) (bs xs : List State) (T : Table Bytes State) : decoderFirstReads (decAspis fin) T (raw (eval H (QuerySampler.ch…` | C |
| `AspisRows40Starts.lean:174` theorem `sampler_starts` | `(fin : Nat → BDec) (H : Addr L → State) (n : Nat) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L) (m : TranscriptView.Message SelectedTranscriptParams.Message) (T : Table Bytes State) :…` | C |
| `AspisRows40Starts.lean:222` theorem `final_row_weight` | `(fin : Nat → BDec) (wt : Bytes → Table Bytes State → ℚ) (H : Addr L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L) (msg : SelectedTrans…` | C |
| `AspisRows40Starts.lean:244` theorem `final_row_starts` | `(fin : Nat → BDec) (H : Addr L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L) (msg : SelectedTranscriptParams.Message) (T : Table Bytes…` | U |
| `AspisRows40Starts.lean:267` def `verifier` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) : LiteralTranscript.Public → RawCutProverCompiler.Proof → Program Bytes State Bool` | C |
| `AspisRows40Starts.lean:272` theorem `row_starts` | `(fin : Nat → BDec) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (n : Nat) (T : Table Bytes State) : decoderFirstReads (decAspis fin) T (eval H (…` | C |
| `AspisRows40Starts.lean:283` theorem `rows_bound` | `(fin : Nat → BDec) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (ns : List Nat) (hn : ns.Nodup) (T : Table Bytes State) : decoderFirstReads (dec…` | C |
| `AspisRows40Starts.lean:308` theorem `verifier_starts` | `(fin : Nat → BDec) (D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof…` | C |

### AspisRows40FinalStarts

Generic counts/row33_one apply to any payload; NEW verifier_starts execution needs adaptation; freshness stays explicit.

Local imports: AspisRows40FinalByte, AspisRows40Starts. Source SHA-256: `eda02be55e2f3e629abb07d7e31211266464faacb1a7e395c8a3ba67f027fb20`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRows40FinalStarts.lean:30` def `decFinal` | `: Starts.BDec` | R |
| `AspisRows40FinalStarts.lean:32` theorem `verifier_starts` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (T : Table Bytes …` | R |
| `AspisRows40FinalStarts.lean:39` theorem `final_row_starts` | `(H : Addr BinHonestStartFrames.L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E BinHonestStartFrames.L) (msg : SelectedTranscriptParams.Me…` | U |
| `AspisRows40FinalStarts.lean:49` theorem `final_row_one` | `(H : Addr BinHonestStartFrames.L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E BinHonestStartFrames.L) (msg : SelectedTranscriptParams.Me…` | U |
| `AspisRows40FinalStarts.lean:60` theorem `final_row_one_of_parse` | `(H : Addr BinHonestStartFrames.L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E BinHonestStartFrames.L) (msg : SelectedTranscriptParams.Me…` | U |
| `AspisRows40FinalStarts.lean:81` theorem `row33_one` | `(H : Addr BinHonestStartFrames.L → State) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E BinHonestStartFrames.L) (msg : SelectedTranscriptParams.Message) (T : Table Bytes State) (pub : Un…` | U |

### AspisCharge40

Unrestricted decoder charge, finalCap and capLambda; retain for hypothetical framed claims, no new query term.

Local imports: AspisClassifier40, AspisRowCharge, AspisRows40FinalByte, AspisRows40FinalDensity, AspisRows40FinalStarts. Source SHA-256: `0b0bf570f4706d9e4fb17e82ca3d51a47e1276a7106f3abeb892f17aab98e4eb`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisCharge40.lean:42` def `classifier40` | `(decodePair : Codec) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (_T : Table Bytes State) (c : LiteralTranscript.Challenge) : Prop` | U |
| `AspisCharge40.lean:47` theorem `budget40_le_classCap` | `(i n : Nat) (hi : i < 33) (h : cls i = cls n) : budget40 i ≤ classCap n` | U |
| `AspisCharge40.lean:59` theorem `literal_le_class` | `(decodePair : Codec) (choose : WordChoice) (pub : LiteralTranscript.Public) (a : Bytes) (T : Table Bytes State) own pend g (hd : RawLiteralDecoderDensity.decode choose pub a T = some (own, pend, g)) : blaw g (fun out => …` | U |
| `AspisCharge40.lean:87` theorem `adaptive_le_charge` | `(decodePair : Codec) (pubChoice : RawAdaptiveLiteralDecoder.PublicChoice) (words : RawLiteralDecoderDensity.WordChoice) (a : Bytes) (T : Table Bytes State) own pend g (hd : RawAdaptiveLiteralDecoder.decode pubChoice word…` | U |
| `AspisCharge40.lean:102` def `finalCap` | `(n : Nat) : ℚ` | U |
| `AspisCharge40.lean:106` def `read33'` | `(decodePair : Codec) (a : Bytes) (T : Table Bytes State) (Pm : ErasedPrefix × ErasedMessage) : Option X33` | U |
| `AspisCharge40.lean:113` def `readR'` | `(decodePair : Codec) (a : Bytes) (T : Table Bytes State) (Pm : ErasedPrefix × ErasedMessage) : Option XR` | U |
| `AspisCharge40.lean:121` theorem `fin_le` | `(decodePair : Codec) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) (a : Bytes) (T : Table Bytes State) (own : BS Bytes State (List State)) (pend : List (Bytes × Option State)) (g : List State → List State → RawLiteralDecoderDe…` | U |
| `AspisCharge40.lean:204` def `charge40` | `(a : Bytes) (T : Table Bytes State) : ℚ` | U |
| `AspisCharge40.lean:210` theorem `decFinal_le_charge40` | `(decodePair : Codec) (a : Bytes) (T : Table Bytes State) own pend g (hd : AspisRows40.FinalStarts.decFinal a T = some (own, pend, g)) : blaw g (fun out => indicator (classifier40 decodePair out.1 out.2.1 T out.2.2)) own …` | U |

### AspisRowStarts

33-row charge definitions/R1 constants unchanged; prefix identity retained.

Local imports: AspisRowCharge, AspisWeightedFirstRead. Source SHA-256: `1a5bb8ff84a6285a0e56307c872ac7f1c9d5a5c4dcef7b1717c2d79f82133fc3`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRowStarts.lean:31` theorem `atom_nonneg` | `: 0 ≤ SemanticBudget.atom` | U |
| `AspisRowStarts.lean:35` theorem `sem_budget_nonneg` | `(i : Nat) (h : i < 25) : 0 ≤ LiteralClassifier.budget i` | U |
| `AspisRowStarts.lean:40` theorem `budget26_nonneg` | `: 0 ≤ LiteralClassifier.budget 26` | U |
| `AspisRowStarts.lean:46` theorem `budget31_nonneg` | `: 0 ≤ LiteralClassifier.budget 31` | U |
| `AspisRowStarts.lean:51` theorem `budget32_nonneg` | `: 0 ≤ LiteralClassifier.budget 32` | U |
| `AspisRowStarts.lean:56` theorem `openingCap_nonneg` | `: 0 ≤ OpeningSamplerBound.openingCap` | U |
| `AspisRowStarts.lean:67` theorem `cls_cases` | `(n : Nat) : cls n = 0 ∨ cls n = 1 ∨ cls n = 26 ∨ cls n = 27 ∨ cls n = 31 ∨ cls n = 32 ∨ cls n = 33` | U |
| `AspisRowStarts.lean:73` def `capMax` | `: ℚ` | U |
| `AspisRowStarts.lean:78` theorem `capMax_nonneg` | `: 0 ≤ capMax` | U |
| `AspisRowStarts.lean:81` theorem `classCap_nonneg` | `(n : Nat) : 0 ≤ classCap n` | U |
| `AspisRowStarts.lean:96` theorem `classCap_le_capMax` | `(n : Nat) : classCap n ≤ capMax` | U |
| `AspisRowStarts.lean:116` abbrev `wt` | `: Bytes → Table Bytes State → ℚ` | U |
| `AspisRowStarts.lean:118` theorem `wt_nonneg` | `(a : Bytes) (T : Table Bytes State) : 0 ≤ wt a T` | U |
| `AspisRowStarts.lean:124` theorem `wt_le_capMax` | `(a : Bytes) (T : Table Bytes State) : wt a T ≤ capMax` | U |
| `AspisRowStarts.lean:132` theorem `classCap_33` | `: classCap 33 = 0` | U |
| `AspisRowStarts.lean:137` theorem `wt_absorb` | `(s : State) (n : Nat) (hn : n < 33) (data : Bytes) (hd : data.length ≤ p.D) (T : Table Bytes State) : wt (absorbA p s (p.lbl n) data hd).toBytes T ≤ classCap n` | U |
| `AspisRowStarts.lean:162` theorem `wt_init` | `(pubBytes : Bytes) (hL : 75 + pubBytes.length ≤ L) (c1 : State) (T : Table Bytes State) : wt (PublicInitFrame.addr pubBytes hL c1).toBytes T ≤ classCap 0` | U |
| `AspisRowStarts.lean:203` def `rowCharge` | `(n : Nat) : ℚ` | U |
| `AspisRowStarts.lean:206` def `verifierCharge` | `: ℚ` | U |
| `AspisRowStarts.lean:208` theorem `sum_indicator26` | `(c : ℚ) : ∀ N : Nat, ((List.range N).map (fun n => if n = 26 then c else 0)).sum = if 26 < N then c else 0 \| 0 => by simp \| N + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_indicator26 c N] simp onl…` | U |
| `AspisRowStarts.lean:218` theorem `verifierCharge_eq` | `: verifierCharge = ((List.range 33).map classCap).sum + capMax` | U |

### AspisRowStarts33

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisRowStarts. Source SHA-256: `858ef4dc50858df2e6746afb4e89df55af573a205720c22b5f5edd2f12454634`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRowStarts33.lean:31` theorem `ite_le` | `{c : Prop} {d : Decidable c} (x y : ℚ) (hx : x ≤ y) (hy : 0 ≤ y) : @ite ℚ c d x 0 ≤ y` | U |
| `AspisRowStarts33.lean:37` theorem `weight_le_zero_of_count` | `(T : Table Bytes State) (tr : List (Bytes × State)) (h : decoderFirstReads dec T tr = 0) : decoderFirstWeight dec wt T tr ≤ 0` | U |
| `AspisRowStarts33.lean:44` theorem `sampler_weight` | `(H : Addr L → State) (n : Nat) (hn : n < 33) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L) (m : TranscriptView.Message SelectedTranscriptParams.Message) (T : Table Bytes State) : deco…` | U |
| `AspisRowStarts33.lean:107` theorem `row_weight` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (n : Nat) (hn : n < 33) (T : Table Bytes State) : decoderFirstWeight dec wt T (eval H ((LiteralByte…` | U |
| `AspisRowStarts33.lean:118` theorem `rows_weight` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (ns : List Nat) (hns : ∀ n ∈ ns, n < 33) (T : Table Bytes State) : decoderFirstWeight dec wt T (ns.…` | U |
| `AspisRowStarts33.lean:134` theorem `verifier_weight` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (T : Table Bytes …` | U |

### AspisChargedWeight

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisRowStarts33. Source SHA-256: `b6fc1f58a8ac3539bef310c145d8fc6d7788047c2e9883227ce114d63fc4a0d3`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisChargedWeight.lean:26` theorem `charged_weight` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) : decoderFirstWeight dec wt emptyTable (eval H (charged D P)).1 ≤ (Q : ℚ) * capMax + verifi…` | U |

### AspisChargedHitMass

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisChargedWeight. Source SHA-256: `2e99bc674e7603bd2f92309ec93ef10da7c955045ef8899ff3df1f61d21e0d24`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisChargedHitMass.lean:27` theorem `restricted_union_bound_weighted` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : lazyMean (projected D P) emptyTable (fun run => indicator (prefixHit D P run)) ≤ (Q : ℚ) * capMax + verifierC…` | U |

### AspisRec40Compiler

Compiler uses fixed-message FS2 verifier; new causal runner requires local compilation/evaluation transport.

Local imports: AspisRows40Starts. Source SHA-256: `11c3510392da9eb8158d9f87360febe9c6232efa85dba7a93d412b179bee7536`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40Compiler.lean:22` def `compiled` | `(decoder : LiteralByteProtocol.Decoder) (d : ErasedPrefix → ErasedMessage → Bool) (buildWords : RunView → Words) (P : Prover) : Prover` | C |
| `AspisRec40Compiler.lean:29` theorem `eval_compiled` | `(decoder : LiteralByteProtocol.Decoder) (d : ErasedPrefix → ErasedMessage → Bool) (buildWords : RunView → Words) (P : Prover) (H : Bytes → State) : eval H (compiled decoder d buildWords P) = let v` | C |

### AspisRec40ChargePrefix

Charged prefix includes prover then 40 verifier rows; same contracts on NEW run, including prior first queries.

Local imports: AspisRec40Compiler, AspisRows40FinalStarts. Source SHA-256: `4d9633e95348792f0cf04f3ba00762a7a278e537ca069251f74be181c8091eac`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40ChargePrefix.lean:40` abbrev `prover` | `(P : Prover)` | R |
| `AspisRec40ChargePrefix.lean:43` abbrev `base` | `(D : LiteralByteProtocol.Decoder) (P : Prover)` | R |
| `AspisRec40ChargePrefix.lean:47` def `charged` | `(D : LiteralByteProtocol.Decoder) (P : Prover) : RawRecordedOracleExtractionMassBin.Experiment` | R |
| `AspisRec40ChargePrefix.lean:53` theorem `charged_eval` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) : eval H (charged D P) = ((eval H (base D P)).1, (((eval H (base D P)).2.1.1, RawCutTranscriptRun.proof (BinCompiledRunWordStability.wordsFromRun D (eval…` | R |
| `AspisRec40ChargePrefix.lean:62` theorem `prover_eval` | `(P : Prover) (H : Bytes → State) : eval H (prover P) = ((eval H P).1, ((eval H P).2.statement,R16CanonReduction.proof (eval H P).2.proof))` | R |
| `AspisRec40ChargePrefix.lean:69` theorem `starts` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) : DecodedFirstReadUnionBound.decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable …` | R |

### AspisRowStarts40

Pointwise sampler_weight stays generic; row/rows/verifier weights instantiate NEW protocol. Constants unchanged.

Local imports: AspisCharge40, AspisRowStarts, AspisRows40Starts. Source SHA-256: `933c44207cd0ab8310110762e06ffed347abe2c048519faf9f2f8d6928fa2dfd`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRowStarts40.lean:35` theorem `finalCap_le_capMax` | `(n : Nat) : finalCap n ≤ capMax` | U |
| `AspisRowStarts40.lean:46` theorem `charge40_le_capMax` | `(a : Bytes) (T : Table Bytes State) : charge40 a T ≤ capMax` | U |
| `AspisRowStarts40.lean:52` theorem `finalCap_nonneg` | `(n : Nat) : 0 ≤ finalCap n` | U |
| `AspisRowStarts40.lean:60` theorem `charge40_nonneg` | `(a : Bytes) (T : Table Bytes State) : 0 ≤ charge40 a T` | U |
| `AspisRowStarts40.lean:67` theorem `charge40_absorb` | `(s : State) (n : Nat) (hn : n < 33) (data : Bytes) (hd : data.length ≤ p.D) (T : Table Bytes State) : charge40 (absorbA p s (p.lbl n) data hd).toBytes T ≤ classCap n` | U |
| `AspisRowStarts40.lean:77` theorem `charge40_init` | `(pubBytes : Bytes) (hL : 75 + pubBytes.length ≤ L) (c1 : State) (T : Table Bytes State) : charge40 (PublicInitFrame.addr pubBytes hL c1).toBytes T ≤ classCap 0` | U |
| `AspisRowStarts40.lean:99` def `rowCharge40` | `(n : Nat) : ℚ` | U |
| `AspisRowStarts40.lean:101` theorem `rowCharge40_26` | `: rowCharge40 26 = classCap 26 + capMax` | U |
| `AspisRowStarts40.lean:105` theorem `ite_le` | `{c : Prop} {d : Decidable c} (x y : ℚ) (hx : x ≤ y) (hy : 0 ≤ y) : @ite ℚ c d x 0 ≤ y` | R |
| `AspisRowStarts40.lean:111` theorem `weight_le_zero_of_count` | `(T : Table Bytes State) (tr : List (Bytes × State)) (h : decoderFirstReads AspisRows40.FinalStarts.decFinal T tr = 0) : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T tr ≤ 0` | R |
| `AspisRowStarts40.lean:120` theorem `sampler_weight40` | `(H : Addr L → State) (n : Nat) (hn : n < 40) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L) (m : TranscriptView.Message SelectedTranscriptParams.Message) (T : Table Bytes State) : deco…` | U |
| `AspisRowStarts40.lean:211` theorem `row_weight40` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (n : Nat) (hn : n < 40) (T : Table Bytes State) : decoderFirstWeight AspisRows40.FinalStarts.decFin…` | R |
| `AspisRowStarts40.lean:221` theorem `rows_weight40` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (ns : List Nat) (hns : ∀ n ∈ ns, n < 40) (T : Table Bytes State) : decoderFirstWeight AspisRows40.F…` | R |
| `AspisRowStarts40.lean:238` def `verifierCharge40` | `: ℚ` | U |
| `AspisRowStarts40.lean:241` theorem `verifier_weight40` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (T : Table Bytes …` | R |
| `AspisRowStarts40.lean:251` theorem `rowCharge40_33` | `: rowCharge40 33 = capLambda` | U |
| `AspisRowStarts40.lean:255` theorem `rowCharge40_round` | `(n : Nat) (h : 33 < n) : rowCharge40 n = capRound` | U |
| `AspisRowStarts40.lean:260` theorem `verifierCharge40_eq` | `: verifierCharge40 = verifierCharge + capLambda + 6 * capRound` | U |

### AspisChargedWeight40

Weighted first reads of charged experiment; same Q*capMax+verifierCharge40 on NEW execution.

Local imports: AspisRec40ChargePrefix, AspisRowStarts40. Source SHA-256: `934045c899af9bcf4d369fd90aa94820b2ed208ba333aa514443bf7751f1e404`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisChargedWeight40.lean:27` theorem `charged_weight40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable (eval H (AspisRec…` | R |

### AspisRec40Decision

Decision wrapper constructs all 40 fixed-message rows before terminal work; replace row execution and retain terminal ordering.

Local imports: AspisRec40ChargePrefix. Source SHA-256: `c5f31e1eb34b970002963e133ce769bb9556bb3499e6923da488b6c5fce51d32`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40Decision.lean:28` abbrev `pr` | `(D : LiteralByteProtocol.Decoder)` | C |
| `AspisRec40Decision.lean:31` def `verifierFrom` | `(D : LiteralByteProtocol.Decoder) (dO : Decision) (pf : Proof) : Nat → LiteralTranscript.Prefix → Program Bytes State Bool \| 0, p => onBytes dO p (pf 40) \| n + 1, p => bind (LiteralByteSampler.samp (40 - (n + 1)) p (pf (…` | C |
| `AspisRec40Decision.lean:38` def `verifier` | `(D : LiteralByteProtocol.Decoder) (dO : Decision) (pub : Public) (pf : Proof) : Program Bytes State Bool` | C |
| `AspisRec40Decision.lean:42` def `original` | `(D : LiteralByteProtocol.Decoder) (dO : Decision) (P : Prover)` | C |
| `AspisRec40Decision.lean:46` theorem `from_eval` | `(D : LiteralByteProtocol.Decoder) (dO : Decision) (H : Bytes → State) (pub : Public) (pf : Proof) : ∀ n, n ≤ 40 → eval H (verifierFrom D dO pf n ((pr D).transcript H pub pf (40 - n))) = let final` | C |
| `AspisRec40Decision.lean:86` theorem `verifier_eval` | `(D : LiteralByteProtocol.Decoder) (dO : Decision) (H : Bytes → State) (pub : Public) (pf : Proof) : eval H (verifier D dO pub pf) = let final` | C |
| `AspisRec40Decision.lean:96` theorem `verifierFrom_eq` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (w : Words) (pf : LiteralProtocol.Proof) (n : Nat) (P : LiteralTranscript.Prefix) : verifierFrom D d (proof w pf) n (enrichPrefix w P) = verifierFrom D d pf n P` | C |
| `AspisRec40Decision.lean:118` theorem `verifier_eq` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (w : Words) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) : verifier D d pub (proof w pf) = verifier D d pub pf` | C |
| `AspisRec40Decision.lean:124` def `compiled` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (buildWords : RunView → Words) (P : Prover) : Prover` | C |
| `AspisRec40Decision.lean:129` theorem `eval_compiled` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (buildWords : RunView → Words) (P : Prover) (H : Bytes → State) : eval H (compiled D d buildWords P) = let v` | C |
| `AspisRec40Decision.lean:138` theorem `compiled_experiment_eval` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (buildWords : RunView → Words) (P : Prover) (H : Bytes → State) : eval H (experiment (compiled D d buildWords P) (verifier D d)) = let v` | C |
| `AspisRec40Decision.lean:158` def `annotated` | `(D : LiteralByteProtocol.Decoder) (dO : Decision) (words : RunView → Words) (P : Prover)` | C |
| `AspisRec40Decision.lean:163` abbrev `recorded` | `(D : LiteralByteProtocol.Decoder) (dO : Decision) (P : Prover)` | C |
| `AspisRec40Decision.lean:168` abbrev `base` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) : RunView` | C |
| `AspisRec40Decision.lean:172` abbrev `terminal` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State)` | C |
| `AspisRec40Decision.lean:179` theorem `split_trace` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : (eval H (original D d P)).1 = (base D P H).1 ++ terminal D d P H` | C |

### AspisRec40HitMass

Recorded/projected/recovered experiments and prefix hits depend on fixed-message verifier; same carriers, NEW law.

Local imports: AspisRec40Decision. Source SHA-256: `8d4e0ec6f88cec7d44e2fc42214f160b2594e853dd3d92ea8f5922270c43563f`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40HitMass.lean:37` def `verifier` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (i : Input) : Program Bytes State Bool` | R |
| `AspisRec40HitMass.lean:41` def `original` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) : Program Bytes State (Input × Bool)` | R |
| `AspisRec40HitMass.lean:45` def `compiled` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover) : Prover` | R |
| `AspisRec40HitMass.lean:51` def `recorded` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover)` | R |
| `AspisRec40HitMass.lean:56` abbrev `annotated` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)` | R |
| `AspisRec40HitMass.lean:60` def `projected` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) : RawRecordedOracleExtractionMassBin.Experiment` | R |
| `AspisRec40HitMass.lean:64` theorem `original_eval` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : eval H (original D d P) = ((eval H P).1 ++ (eval H (verifier D d (eval H P).2)).1, ((eval H P).2,(eval H (verifier D d (eval H P).2)).2)…` | R |
| `AspisRec40HitMass.lean:71` theorem `compiled_eval` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover) (H : Bytes → State) : eval H (compiled D d build P) = let v` | R |
| `AspisRec40HitMass.lean:80` theorem `projected_trace` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : ∃ tail, (eval H (projected D d P)).1 = (eval H (original D d (canon P))).1 ++ tail` | R |
| `AspisRec40HitMass.lean:89` theorem `original_canon_trace` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : (eval H (original D d (canon P))).1 = (eval H (AspisRec40.Decision.original D (d (eval H P).2.stored) (AspisRec40.ChargePrefix.prover P)…` | R |
| `AspisRec40HitMass.lean:100` theorem `chronological_prefix` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : ∃ tail, (eval H (projected D d P)).1 = (eval H (AspisRec40.ChargePrefix.charged D P)).1 ++ tail` | R |
| `AspisRec40HitMass.lean:110` def `recovered` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (run : RawCutProverCompiler.RunView) : RawCutProverCompiler.RunView` | R |
| `AspisRec40HitMass.lean:115` theorem `recovered_eval` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : recovered D P (eval H (projected D d P)) = eval H (AspisRec40.ChargePrefix.charged D P)` | R |
| `AspisRec40HitMass.lean:125` abbrev `Classifier` | `` | R |
| `AspisRec40HitMass.lean:129` abbrev `prefixHit` | `(cls : Classifier) (D : LiteralByteProtocol.Decoder) (P : Prover) (run : RawCutProverCompiler.RunView) : Prop` | R |
| `AspisRec40HitMass.lean:135` theorem `hit_mass` | `(cls : Classifier) (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) : lazyMean (projected D d P) emptyTable (fun run => indicator (prefixHit cls D P run)) = lazyMean (AspisRec40.ChargePrefix.charged D P) emp…` | R |
| `AspisRec40HitMass.lean:146` theorem `mass_of_recovered` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (f : RawCutProverCompiler.RunView → ℚ) : lazyMean (projected D d P) emptyTable (fun run => f (recovered D P run)) = lazyMean (AspisRec40.ChargePrefix.charged …` | R |
| `AspisRec40HitMass.lean:155` theorem `decision_type` | `: Decision = (Bytes → OracleDecisionFeasibilityCore.Decision)` | R |

### AspisChargedHitMass40

Causal hit union bound consumes charged prefix; reprove NEW run, especially cached/prequeried row33.

Local imports: AspisChargedWeight40, AspisRec40HitMass. Source SHA-256: `7b9954b48c27842949158cbeddb6b148066b6f3318c3a363aa328cfc54664787`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisChargedHitMass40.lean:24` theorem `restricted_union_bound_weighted40` | `(decodePair : AspisAcceptance.Codec) (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : lazyMean (AspisRec40.HitMass.projected D d P) emptyTable …` | R |

### AspisChargedHitMassCheck

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisChargedHitMass. Source SHA-256: `9eaa55a73d4cc1305fb81771433bd673c6d6e7dd2a882706da35c7b3df1fd303`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisChargedHitMassCheck.lean:28` theorem `capMax_le_B` | `: capMax ≤ PerAttemptEnvelope.B` | U |
| `AspisChargedHitMassCheck.lean:37` theorem `classCaps_sum_le` | `: ((List.range 33).map classCap).sum ≤ 33 * PerAttemptEnvelope.B` | U |
| `AspisChargedHitMassCheck.lean:46` theorem `verifierCharge_le` | `: verifierCharge ≤ 34 * PerAttemptEnvelope.B` | U |
| `AspisChargedHitMassCheck.lean:53` theorem `weighted_le_uniform` | `(Q : Nat) : (Q : ℚ) * capMax + verifierCharge ≤ ((Q + 34 : Nat) : ℚ) * PerAttemptEnvelope.B` | U |
| `AspisChargedHitMassCheck.lean:64` theorem `restricted_union_bound_via_weighted` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : lazyMean (projected D P) emptyTable (fun run => indicator (prefixHit D P run)) ≤ ((Q + 34 : Nat) : ℚ) * PerAt…` | U |

### AspisOneTxSummedLayout

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: (none). Source SHA-256: `081883a481dfe7601047b9e0d783ae1ec8a24c117b8e69fdac7f23647d4927b9`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisOneTxSummedLayout.lean:23` def `summedMagic` | `: Bytes` | U |
| `AspisOneTxSummedLayout.lean:26` def `acceptsSummed` | `(proof : Bytes) : Bool` | U |
| `AspisOneTxSummedLayout.lean:30` theorem `acceptsSummed_iff` | `(proof : Bytes) : acceptsSummed proof = true ↔ proof.length = 55815 ∧ proof.take 8 = summedMagic ∧ proof[8]? = some 2 ∧ (proof.drop 9).take 7 = List.replicate 7 0` | U |
| `AspisOneTxSummedLayout.lean:39` def `parseSummed` | `(b : Bytes) : Option Parsed` | U |
| `AspisOneTxSummedLayout.lean:46` def `mergedCapacity` | `(kind : Nat) : Nat` | U |
| `AspisOneTxSummedLayout.lean:49` def `mergedStart` | `(kind : Nat) : Nat` | U |
| `AspisOneTxSummedLayout.lean:51` def `certificateStart` | `: Nat` | U |
| `AspisOneTxSummedLayout.lean:53` theorem `nodes_offset` | `: 10055 + 22*832 = 28359` | U |
| `AspisOneTxSummedLayout.lean:54` theorem `mergedStart_values` | `: mergedStart 0 = 28359 ∧ mergedStart 1 = 37831 ∧ mergedStart 2 = 47303` | U |
| `AspisOneTxSummedLayout.lean:56` theorem `certificateStart_eq` | `: certificateStart = 55431` | U |
| `AspisOneTxSummedLayout.lean:57` theorem `summed_total` | `: certificateStart + 384 = 55815` | U |
| `AspisOneTxSummedLayout.lean:59` theorem `parseSummed_header` | `(b : Bytes) (p : Parsed) (h : parseSummed b = some p) : acceptsSummed b = true ∧ p.wire = b` | U |
| `AspisOneTxSummedLayout.lean:72` theorem `parsedSummed_length` | `(b : Bytes) (p : Parsed) (h : parseSummed b = some p) : p.wire.length = 55815` | U |
| `AspisOneTxSummedLayout.lean:77` theorem `slice_length` | `(b : Bytes) (offset size : Nat) (bound : offset+size ≤ b.length) : (slice b offset size).length = size` | U |
| `AspisOneTxSummedLayout.lean:83` theorem `opening_fields_summed` | `(b : Bytes) (p : Parsed) (parsed : parseSummed b = some p) (pos : Nat) (bound : pos < 22) : ((opening p pos).take 480).length = 480 ∧ (slice (opening p pos) 480 128).length = 128 ∧ (slice (opening p pos) 608 32).length =…` | U |
| `AspisOneTxSummedLayout.lean:103` theorem `merged_slot_within` | `(b : Bytes) (p : Parsed) (parsed : parseSummed b = some p) (kind : Nat) (hk : kind < 3) : mergedStart kind + 32 * mergedCapacity kind ≤ certificateStart ∧ certificateStart ≤ p.wire.length` | U |

### AspisOneTxMergedSlot

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisOneTxSummedLayout. Source SHA-256: `22d342ec80961c9edacab998ac8de3635449774a1c297263bff2088b0be22149`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisOneTxMergedSlot.lean:35` def `wellFormedB` | `(n : Nat) (is : List Nat) : Prop` | U |
| `AspisOneTxMergedSlot.lean:39` def `verifyInPlaceB` | `(n : Nat) (root : State) (live : Live) (nodes : Bytes) : Program Bytes State Bool` | U |
| `AspisOneTxMergedSlot.lean:48` def `tailB` | `(n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live) : Program Bytes State Bool` | U |
| `AspisOneTxMergedSlot.lean:61` def `slotB` | `(n cap start : Nat) (ps : List Nat) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) : Program Bytes State Bool` | U |
| `AspisOneTxMergedSlot.lean:69` theorem `r1_slot_instance` | `(p : Parsed) (q : Fin 22 → Fin 262144) (batch kind : Nat) : verifySlot_frozen p q batch kind = slotB 16 (capacity (3*batch+kind)) (slotStart (3*batch+kind)) (sortedPositions q batch kind) p q kind` | U |
| `AspisOneTxMergedSlot.lean:76` def `sortedAll` | `(q : Fin 22 → Fin 262144) (kind : Nat) : List Nat` | U |
| `AspisOneTxMergedSlot.lean:81` def `verifyMerged` | `(p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) : Program Bytes State Bool` | U |
| `AspisOneTxMergedSlot.lean:85` def `mergedPrograms` | `(p : Parsed) (q : Fin 22 → Fin 262144) : List (Program Bytes State Bool)` | U |
| `AspisOneTxMergedSlot.lean:90` def `verifyMergedAll` | `(p : Parsed) (q : Fin 22 → Fin 262144) : Program Bytes State Bool` | U |
| `AspisOneTxMergedSlot.lean:93` theorem `sortedAll_mem` | `(q : Fin 22 → Fin 262144) (kind pos : Nat) (h : pos < 22) : pos ∈ sortedAll q kind` | U |
| `AspisOneTxMergedSlot.lean:99` theorem `inPlaceB_success` | `(n : Nat) (H : Bytes → State) (root : State) (live : Live) (nodes : Bytes) (accepted : (eval H (verifyInPlaceB n root live nodes)).2 = true) : (eval H (runLevels 18 live nodes)).2 = some ([(0,root)],[])` | U |
| `AspisOneTxMergedSlot.lean:113` theorem `inPlaceB_path` | `(n : Nat) (H : Bytes → State) (root : State) (live : Live) (nodes : Bytes) (accepted : (eval H (verifyInPlaceB n root live nodes)).2 = true) (i : Nat) (v : State) (member : (i,v) ∈ live) : ∃ path : Path (BinMultiproof.sl…` | U |
| `AspisOneTxMergedSlot.lean:128` theorem `slotB_path` | `(n cap start : Nat) (ps : List Nat) (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind pos : Nat) (member : pos ∈ ps) (accepted : (eval H (slotB n cap start ps p q kind)).2 = true) : ∃ path : Path (BinMulti…` | U |
| `AspisOneTxMergedSlot.lean:164` theorem `r1_slot_path_check` | `(H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (batch kind pos : Nat) (member : pos ∈ batchPositions batch) (accepted : (eval H (verifySlot_frozen p q batch kind)).2 = true) : ∃ path : Path (BinMultiproof.slo…` | U |
| `AspisOneTxMergedSlot.lean:177` theorem `slotB_recovery_at_index` | `(n cap start : Nat) (ps : List Nat) (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind pos : Nat) (member : pos ∈ ps) (accepted : (eval H (slotB n cap start ps p q kind)).2 = true) (tr : List (Bytes × State…` | U |
| `AspisOneTxMergedSlot.lean:210` theorem `r1_recovery_at_index_check` | `(H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (batch kind pos : Nat) (member : pos ∈ batchPositions batch) (accepted : (eval H (verifySlot_frozen p q batch kind)).2 = true) (tr : List (Bytes × State)) (Q : N…` | U |
| `AspisOneTxMergedSlot.lean:233` theorem `merged_recovery_at_index` | `(H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind pos : Nat) (posBound : pos < 22) (accepted : (eval H (verifyMerged p q kind)).2 = true) (tr : List (Bytes × State)) (Q : Nat) (consistent : ∀ a ∈ tr, a.2 =…` | U |

### AspisOneTxMergedBudget

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisOneTxMergedSlot. Source SHA-256: `94290bae4f7d8aa5839c66967428a94086bd83271176f94be07503a5bb6567a4`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisOneTxMergedBudget.lean:29` theorem `inPlaceB_bound` | `(n : Nat) (H : Bytes → State) (root : State) (live : Live) (nodes : Bytes) (nonempty : live ≠ []) : (eval H (verifyInPlaceB n root live nodes)).1.length + 1 ≤ live.length + nodes.length / 32` | U |
| `AspisOneTxMergedBudget.lean:41` theorem `tailB_bound_strict` | `(n cap start : Nat) (H : Bytes → State) (p : Parsed) (kind : Nat) (live : Live) (cap_pos : 0 < cap) : (eval H (tailB n cap start p kind live)).1.length + 1 ≤ live.length + cap` | U |
| `AspisOneTxMergedBudget.lean:63` theorem `slotB_bound` | `(n cap start : Nat) (ps : List Nat) (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) (cap_pos : 0 < cap) : (eval H (slotB n cap start ps p q kind)).1.length + 1 ≤ 2*ps.length + cap` | U |
| `AspisOneTxMergedBudget.lean:77` theorem `r1_slot_bound_check` | `(H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (batch kind : Nat) (cap : 0 < capacity (3*batch+kind)) : (eval H (verifySlot_frozen p q batch kind)).1.length + 1 ≤ 2*(batchPositions batch).length + capacity (3…` | U |
| `AspisOneTxMergedBudget.lean:86` theorem `sortedAll_length` | `(q : Fin 22 → Fin 262144) (kind : Nat) : (sortedAll q kind).length = 22` | U |
| `AspisOneTxMergedBudget.lean:90` theorem `merged_bound` | `(H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) (hk : kind < 3) : (eval H (verifyMerged p q kind)).1.length + 1 ≤ 44 + mergedCapacity kind` | U |
| `AspisOneTxMergedBudget.lean:98` theorem `merged_bound_values` | `(H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) : (eval H (verifyMerged p q 0)).1.length ≤ 339 ∧ (eval H (verifyMerged p q 1)).1.length ≤ 339 ∧ (eval H (verifyMerged p q 2)).1.length ≤ 297` | U |
| `AspisOneTxMergedBudget.lean:112` theorem `short_length` | `(H : Bytes → State) (ps : List (Program Bytes State Bool)) : (eval H (OraclePortShortCircuit.short ps)).1.length ≤ (ps.map fun x => (eval H x).1.length).sum` | U |
| `AspisOneTxMergedBudget.lean:125` theorem `mergedAll_budget` | `(H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) : (eval H (verifyMergedAll p q)).1.length ≤ 975` | U |

### AspisOneTxMergedRecovery

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisOneTxMergedSlot. Source SHA-256: `3cbbf64ec03a59fdf326797537cae1ae1a4e78ec2b537e826b159f9ca2cd029f`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisOneTxMergedRecovery.lean:31` theorem `short_accepted` | `(H : Bytes → State) (ps : List (Program Bytes State Bool)) (accepted : (eval H (OraclePortShortCircuit.short ps)).2 = true) (x : Program Bytes State Bool) (member : x ∈ ps) : (eval H x).2 = true` | U |
| `AspisOneTxMergedRecovery.lean:46` theorem `short_read` | `(H : Bytes → State) (ps : List (Program Bytes State Bool)) (accepted : (eval H (OraclePortShortCircuit.short ps)).2 = true) (x : Program Bytes State Bool) (member : x ∈ ps) (a : Bytes) (read : Read (eval H x).1 a) : Read…` | U |
| `AspisOneTxMergedRecovery.lean:63` theorem `merged_member` | `(p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) (hk : kind < 3) : verifyMerged p q kind ∈ mergedPrograms p q` | U |
| `AspisOneTxMergedRecovery.lean:69` theorem `leaf_fields_summed` | `(stored : Bytes) (p : Parsed) (parsed : parseSummed stored = some p) (kind pos : Nat) (kindBound : kind < 3) (posBound : pos < 22) : leaf p kind pos = BinMerkle32Leaf.leafInput (tag kind) (OraclePortPackedChoiceC4.payloa…` | U |
| `AspisOneTxMergedRecovery.lean:85` theorem `authenticated_merged` | `(H : Bytes → State) (stored : Bytes) (p : Parsed) (parsed : parseSummed stored = some p) (q : Fin 22 → Fin 262144) (accepted : (eval H (verifyMergedAll p q)).2 = true) (log : List (Bytes × State)) (Q : Nat) (consistent :…` | U |
| `AspisOneTxMergedRecovery.lean:114` theorem `no_second_opening_merged` | `(H : Bytes → State) (stored stored' : Bytes) (p p' : Parsed) (parsed : parseSummed stored = some p) (parsed' : parseSummed stored' = some p') (q q' : Fin 22 → Fin 262144) (accepted : (eval H (verifyMergedAll p q)).2 = tr…` | U |

### AspisOneTxDecision

FinalPart reads rs[33], decodes submitted pair; replace by canonical computed pair, keep terminal budget 975.

Local imports: AspisAcceptanceLink, AspisOneTxMergedBudget, AspisOneTxMergedRecovery, AspisRows40Protocol. Source SHA-256: `0390bca5c7ea73d4347392e0cee2fb0d78d4713200b965d9051b97a7f1eff5e6`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisOneTxDecision.lean:55` def `decodePairS` | `(m : LiteralTranscript.Message) : Option (EW × EW)` | U |
| `AspisOneTxDecision.lean:60` theorem `decodePairS_enrich` | `(w : CanonicalCutEnrichedTranscript.Words) (m : LiteralTranscript.Message) : decodePairS (CanonicalCutEnrichedTranscript.enrichMessage w m) = decodePairS m` | U |
| `AspisOneTxDecision.lean:65` theorem `decodePairS_canonical` | `(m : LiteralTranscript.Message) (x y : EW) (h : decodePairS m = some (x, y)) : ∃ pl xs, AspisRows40.Protocol.payloadOf (LiteralTranscript.erase m) = some pl ∧ SelectedFieldSequenceCodec.decodeWide 2 pl = some xs ∧ xs 0 =…` | U |
| `AspisOneTxDecision.lean:86` def `Boundaries` | `(data : MatchingSupport.Data EW) : Prop` | U |
| `AspisOneTxDecision.lean:95` def `FinalPart` | `(rs : Rounds) (data : MatchingSupport.Data EW) (q : Fin 22 → Fin 262144) (rho : KQ) : Prop` | C |
| `AspisOneTxDecision.lean:113` def `verifyS` | `(rs : Rounds) (i : SourceInputs) : Bool` | C |
| `AspisOneTxDecision.lean:124` theorem `verifyS_accepted` | `(rs : Rounds) (i : SourceInputs) (h : verifyS rs i = true) : LiteralMatchingData.read (rs.take 33) = some i.data ∧ Boundaries i.data ∧ R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data ∧ ∀ q : Fin 2…` | C |
| `AspisOneTxDecision.lean:143` def `take33` | `(tr : ErasedPrefix) : ErasedPrefix` | U |
| `AspisOneTxDecision.lean:147` def `AlignedCert` | `(p : Parsed) (tr : ErasedPrefix) : Prop` | U |
| `AspisOneTxDecision.lean:151` def `parseReachedS` | `(stored : Bytes) (tr : ErasedPrefix) : Option Parsed` | U |
| `AspisOneTxDecision.lean:155` theorem `parsedS` | `(stored : Bytes) (tr : ErasedPrefix) (p : Parsed) (h : parseReachedS stored tr = some p) : parseSummed stored = some p ∧ p.wire = stored ∧ Aligned p (take33 tr) ∧ AlignedCert p tr` | U |
| `AspisOneTxDecision.lean:168` def `arithmeticS` | `(p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) : Bool` | C |
| `AspisOneTxDecision.lean:174` def `dV_aspis` | `: OraclePortStoredExperimentC4.Decision` | C |
| `AspisOneTxDecision.lean:183` theorem `accepted_detailsS` | `(stored : Bytes) (tr : ErasedPrefix) (m : ErasedMessage) (H : Bytes → State) (ha : (eval H (dV_aspis stored tr m)).2 = true) : OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 ∧ ∃ p q i, parseReachedS stored…` | C |
| `AspisOneTxDecision.lean:206` theorem `decision_budgetS` | `(stored : Bytes) (H : Bytes → State) (tr : ErasedPrefix) (m : ErasedMessage) : (eval H (dV_aspis stored tr m)).1.length ≤ 975` | C |
| `AspisOneTxDecision.lean:219` theorem `decision_budget_r1` | `: OraclePortStoredExperimentC4.Budget dV_aspis` | C |

### AspisRec40CallBudget

136-row-call proof rewrites all chains to R1; replace with causal per-row bound, same constants/replay law.

Local imports: AspisRec40HitMass. Source SHA-256: `ec324a479209efb443b6a7f123c3eb74463adc7e9ae629f00932ffbc312d8340`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40CallBudget.lean:33` theorem `row_length` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (n : Nat) : (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toProgram).1.length ≤ rowB…` | C |
| `AspisRec40CallBudget.lean:40` theorem `rows_length` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (ns : List Nat) : ((ns.map fun n => (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).to…` | C |
| `AspisRec40CallBudget.lean:51` theorem `budget_sum` | `: ((List.range 40).map rowBudget).sum = 136` | U |
| `AspisRec40CallBudget.lean:54` theorem `budget_split` | `: ((List.range 40).map rowBudget).sum = ((List.range 33).map rowBudget).sum + 7 * 3` | U |
| `AspisRec40CallBudget.lean:59` theorem `transcript_length` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) : (((List.range 40).map fun n => (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toPro…` | C |
| `AspisRec40CallBudget.lean:66` theorem `sampler_verifier_length` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) : (eval H (AspisR…` | C |
| `AspisRec40CallBudget.lean:75` theorem `verifier_length` | `(D : LiteralByteProtocol.Decoder) (dO : OracleDecisionFeasibilityCore.Decision) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (B : Nat) (hterminal : (eval H (OracleDecisionFeasibi…` | C |
| `AspisRec40CallBudget.lean:85` def `Budget` | `(dO : OracleDecisionFeasibilityCore.Decision) (B : Nat) : Prop` | C |
| `AspisRec40CallBudget.lean:90` theorem `verifier_budget` | `(D : LiteralByteProtocol.Decoder) (dO : OracleDecisionFeasibilityCore.Decision) (B : Nat) (hB : Budget dO B) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) : (eval H (AspisRec40.De…` | C |
| `AspisRec40CallBudget.lean:97` theorem `firstReads_le_length` | `{I A : Type} [DecidableEq I] (t : Table I A) (tr : List (I × A)) : FS.firstReads t tr ≤ tr.length` | U |
| `AspisRec40CallBudget.lean:109` theorem `firstReads_eq` | `(D : LiteralByteProtocol.Decoder) (d : OracleDecisionFeasibilityCore.Decision) (buildWords : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : RawCutProverCompiler.Prover) (H : Bytes → State) : fi…` | C |
| `AspisRec40CallBudget.lean:122` theorem `first_reads` | `(D : LiteralByteProtocol.Decoder) (dO : OracleDecisionFeasibilityCore.Decision) (B : Nat) (hB : Budget dO B) (P : RawCutProverCompiler.Prover) (Q : Nat) (hq : DecoderQueryAccounting.AdversaryQueries P Q) (H : Bytes → Sta…` | C |
| `AspisRec40CallBudget.lean:138` theorem `verifier_enrich` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (w : CanonicalCutEnrichedTranscript.Words) (i : Input) : AspisRec40.HitMass.verifier D d (enrich w i) = AspisRec40.HitMass.verifier D d i` | C |
| `AspisRec40CallBudget.lean:144` theorem `projected_trace_eq` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : (eval H (AspisRec40.HitMass.projected D d P)).1 = ((eval H (canon P)).1 ++ (eval H (AspisRec40.HitMass.verifier D d (eval H (canon P)).2…` | C |
| `AspisRec40CallBudget.lean:159` theorem `projected_first_reads` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (B : Nat) (hB : ∀ s, Budget (d s) B) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) : firstReads emptyTable (eval H (AspisR…` | C |

### AspisRec40CallBudgetAspis

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisOneTxDecision, AspisRec40CallBudget. Source SHA-256: `c6bf2d24c76668837ef5a5ae8c1ff5f72a8748d303adc271d49619ab3dcf88d9`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40CallBudgetAspis.lean:17` theorem `dV_aspis_budget` | `(s : Bytes) : CallBudget.Budget (AspisOneTx.dV_aspis s) 975` | R |
| `AspisRec40CallBudgetAspis.lean:20` theorem `projected_first_reads` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) : firstReads emptyTable (eval H (AspisRec40.HitMass.projected …` | R |
| `AspisRec40CallBudgetAspis.lean:27` theorem `verifier_issued` | `(D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) : (eval H (AspisRec40.Decision.verifier D (AspisOneTx.dV_aspis s) pub pf)).1.length ≤ 1…` | R |

### AspisFailureBound

exp/rounds40/bad40/check/clean hypotheses and failure bound refer to NEW row execution.

Local imports: AspisAcceptanceLinkR40, AspisChargedHitMass40, AspisRec40CallBudgetAspis. Source SHA-256: `343943661c3773ca6c5cf60c19f029efd3a711174364a72c36bbd18c358f0b84`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisFailureBound.lean:48` abbrev `exp` | `(D : LiteralByteProtocol.Decoder) (P : Prover)` | R |
| `AspisFailureBound.lean:53` abbrev `expE` | `(D : LiteralByteProtocol.Decoder) (P : Prover) : Experiment` | R |
| `AspisFailureBound.lean:56` abbrev `Run` | `` | R |
| `AspisFailureBound.lean:60` abbrev `rounds40` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (run : Run)` | R |
| `AspisFailureBound.lean:65` def `bad40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (run : RawCutProverCompiler.RunView) : Prop` | R |
| `AspisFailureBound.lean:71` def `AcceptedChecks40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) : Prop` | R |
| `AspisFailureBound.lean:79` def `WordAlignment40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) : Prop` | R |
| `AspisFailureBound.lean:87` def `HitInPrefix40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) : Prop` | R |
| `AspisFailureBound.lean:98` theorem `clean_core` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof) (hw : pf' = pf) (c : AspisAcceptance.AspisChecks AspisOneTx.decodePairS pub ((AspisRows40.Protoc…` | R |
| `AspisFailureBound.lean:119` theorem `clean40_at` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (g1 : AcceptedChecks40 D P Q) (g2 : WordAlignment40 D P Q) (g3 : HitInPrefix40 D P Q) (H : Bytes → State) : (eval H (expE D P)).2.2 = true → ¬ bad40 D P Q (eval H …` | R |
| `AspisFailureBound.lean:145` theorem `clean40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (g1 : AcceptedChecks40 D P Q) (g2 : WordAlignment40 D P Q) (g3 : HitInPrefix40 D P Q) : CleanAcceptedModel D (expE D P) (bad40 D P Q)` | R |
| `AspisFailureBound.lean:152` theorem `failure_bound40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (g1 : AcceptedChecks40 D P Q) (g2 : WordAlignment40 D P Q) (g3 : HitInPrefix40 D P Q) : lazyMean (exp D P) empt…` | R |
| `AspisFailureBound.lean:174` theorem `failure_bound40P` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (g1 : AcceptedChecks40 D P Q) (g2 : WordAlignment40 D P Q) (g3 : HitInPrefix40 D P Q) : lazyMean (exp D P) empt…` | R |

### AspisPairResidualObservation

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisPairResidualBridge. Source SHA-256: `a81c216e1fa619e6a613281a3994e442786a7b1d1645de8d47d3b65662851cfd`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisPairResidualObservation.lean:31` def `pairOf` | `(o : Observation) (q : Fin 22 → Fin 262144) : (Fin 22 → AspisWideTower.WideExact) × (Fin 22 → AspisWideTower.WideExact)` | U |
| `AspisPairResidualObservation.lean:37` theorem `pair_eq_pairOf` | `(d : Data AspisWideTower.WideExact) (q : Fin 22 → Fin 262144) : (firstResiduals d q, QueryResidualBridge.residuals d q) = pairOf (observe d q) q` | U |
| `AspisPairResidualObservation.lean:45` theorem `pair_withWords` | `(d : Data AspisWideTower.WideExact) (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisWideTower.WideExact) (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisWideTower.WideExact) (q : Fin 22 → Fin…` | U |
| `AspisPairResidualObservation.lean:64` theorem `pairBad_withWords` | `(iota : K →+* AspisWideTower.WideExact) (d : Data AspisWideTower.WideExact) (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisWideTower.WideExact) (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord Asp…` | U |
| `AspisPairResidualObservation.lean:82` theorem `transport_pair` | `(iota : K →+* AspisWideTower.WideExact) (d : Data AspisWideTower.WideExact) (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisWideTower.WideExact) (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord Asp…` | U |

### AspisOneTxChecks

Converts typed FinalPart into checks; m33/enrichment proofs need derived equality.

Local imports: AspisOneTxDecision, AspisPairResidualObservation. Source SHA-256: `1f26406edc33660defb9785d500ec677726c73dfc2d8540209ff57dfcb2f04d2`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisOneTxChecks.lean:51` structure `SelChecks` | `(pub : LiteralTranscript.Public) (rs : Rounds)` | C |
| `AspisOneTxChecks.lean:78` theorem `ofTypedS` | `(pub : LiteralTranscript.Public) (rs : Rounds) (i : SourceInputs) (q : Fin 22 → Fin 262144) (hlen : rs.length = 40) (publicParsed : SemanticPublicWire.parsePublic pub.pubBytes = some i.decoded) (row31 : (rs.take 33)[31]?…` | C |
| `AspisOneTxChecks.lean:111` theorem `f_ww` | `: (withWords dd W V).f = dd.f` | C |
| `AspisOneTxChecks.lean:112` theorem `p0_ww` | `: (withWords dd W V).p0 = dd.p0` | C |
| `AspisOneTxChecks.lean:113` theorem `p1_ww` | `: (withWords dd W V).p1 = dd.p1` | C |
| `AspisOneTxChecks.lean:114` theorem `alpha0_ww` | `: (withWords dd W V).alpha0 = dd.alpha0` | C |
| `AspisOneTxChecks.lean:115` theorem `alpha1_ww` | `: (withWords dd W V).alpha1 = dd.alpha1` | C |
| `AspisOneTxChecks.lean:116` theorem `Y_ww` | `: (withWords dd W V).Y = dd.Y` | C |
| `AspisOneTxChecks.lean:117` theorem `c0_ww` | `: (withWords dd W V).c0 = dd.c0` | C |
| `AspisOneTxChecks.lean:118` theorem `gamma_ww` | `: (withWords dd W V).gamma = dd.gamma` | C |
| `AspisOneTxChecks.lean:119` theorem `kappa_ww` | `: (withWords dd W V).kappa = dd.kappa` | C |
| `AspisOneTxChecks.lean:120` theorem `F_ww` | `: (withWords dd W V).F = dd.F` | C |
| `AspisOneTxChecks.lean:121` theorem `F0_ww` | `: (withWords dd W V).F0 = dd.F0` | C |
| `AspisOneTxChecks.lean:123` theorem `observe_second` | `(q : Fin 22 → Fin 262144) : (observe dd q).second = QueryResidualBridge.values dd q` | C |
| `AspisOneTxChecks.lean:127` theorem `bnd_ww` | `: Boundaries (withWords dd W V) = Boundaries dd` | C |
| `AspisOneTxChecks.lean:131` theorem `fin_ww` | `(rounds : List (KQ × EW × EW)) (claimS rhs2 : EW) (lam rho : KQ) (q : Fin 22 → Fin 262144) : FinalCheck LiteralOpeningView.eK rounds claimS rhs2 lam rho (withWords dd W V) q = FinalCheck LiteralOpeningView.eK rounds clai…` | C |
| `AspisOneTxChecks.lean:139` theorem `values_ww` | `(dd : MatchingSupport.Data EW) (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW) (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144) (same : observe dd q = observe (withWord…` | C |
| `AspisOneTxChecks.lean:151` theorem `firstBatch_congr` | `(iota : K →+* E) (rho : K) (d d' : MatchingSupport.Data E) (q : Fin 22 → Fin 262144) (h0 : AspisPairResidual.firstResiduals d q = AspisPairResidual.firstResiduals d' q) (h : FirstBatch iota rho d q) : FirstBatch iota rho…` | C |
| `AspisOneTxChecks.lean:160` theorem `firstBatch_ww` | `(dd : MatchingSupport.Data EW) (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW) (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144) (rho : KQ) (pair1 : AspisPairResidual.fi…` | C |
| `AspisOneTxChecks.lean:168` theorem `finalPart_ww` | `(rs : Rounds) (w : CanonicalCutEnrichedTranscript.Words) (dd : MatchingSupport.Data EW) (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW) (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin …` | C |
| `AspisOneTxChecks.lean:188` theorem `late_rows` | `(w : CanonicalCutEnrichedTranscript.Words) (rs : Rounds) (m31 m32 : LiteralTranscript.Message) (queryBytes : List Nat) (state31 state32 : State) (rho : EW) (entry31 : (rs.take 33)[31]? = some (m31,(TranscriptView.Value.q…` | C |
| `AspisOneTxChecks.lean:206` theorem `transport_core` | `(pub : LiteralTranscript.Public) (rs : Rounds) (c : SelChecks pub rs) (w : CanonicalCutEnrichedTranscript.Words) (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW) (V : AspisPool.AlgorithmicCircleDecoderV…` | C |
| `AspisOneTxChecks.lean:238` theorem `transportS` | `(pub : LiteralTranscript.Public) (rs : Rounds) (c : SelChecks pub rs) (w : CanonicalCutEnrichedTranscript.Words) (initial : ∀ j lane, FirstFold.fibre (c.data.W lane) (c.queries j) = FirstFold.fibre ((LiteralTypedWords.wo…` | C |
| `AspisOneTxChecks.lean:258` theorem `toAspisChecks` | `{pub : LiteralTranscript.Public} {rs : Rounds} (c : SelChecks pub rs) : Nonempty (AspisChecks decodePairS pub rs)` | C |
| `AspisOneTxChecks.lean:290` theorem `typedRows_take` | `(p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) : (typedRows p q tr).take 33 = typedRows p q (take33 tr)` | C |
| `AspisOneTxChecks.lean:301` theorem `accepted_checks_aspis` | `(H : Bytes → State) (stored : Bytes) (tr : ErasedPrefix) (m : ErasedMessage) (p : Parsed) (q : Fin 22 → Fin 262144) (parsed : parseReachedS stored tr = some p) (query : queries (take33 tr) = some q) (accepted : (eval H (…` | C |
| `AspisOneTxChecks.lean:406` def `admitS` | `(core : OraclePortExperiment.Decision) : OraclePortExperiment.Decision` | C |
| `AspisOneTxChecks.lean:409` theorem `admitted_aspis` | `(stored : Bytes) : admitS (dV_aspis stored) = dV_aspis stored` | C |
| `AspisOneTxChecks.lean:414` theorem `accepted_guardS` | `(core : OraclePortExperiment.Decision) (H : Bytes → State) (tr : ErasedPrefix) (m : ErasedMessage) (ha : (eval H (admitS core tr m)).2 = true) : OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40` | C |

### AspisOneTxRun

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisOneTxChecks, AspisRec40CallBudgetAspis, AspisRows40Literal. Source SHA-256: `26cbb3f61f10a5f6a4c14aae485cb90549c482013947d8b5c03591c03d60ec97`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisOneTxRun.lean:39` abbrev `input` | `(P : Prover) (H : Bytes → State)` | R |
| `AspisOneTxRun.lean:40` abbrev `reached40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)` | R |
| `AspisOneTxRun.lean:43` abbrev `terminal40` | `(P : Prover) (H : Bytes → State)` | R |
| `AspisOneTxRun.lean:44` abbrev `run40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)` | R |
| `AspisOneTxRun.lean:50` theorem `reached_take33` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) : take33 (reached40 D P H) = OraclePortReachedRunC6.reached D P H` | R |
| `AspisOneTxRun.lean:60` theorem `accepted40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (ha : (run40 D P H).2.2 = true) : (eval H (dV_aspis (input P H).stored (reached40 D P H) (terminal40 P H))).2 = true` | R |
| `AspisOneTxRun.lean:70` theorem `decision_read40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (a : Bytes) (read : Read (eval H (dV_aspis (input P H).stored (reached40 D P H) (terminal40 P H))).1 a) : Read (run40 D P H).1 a` | R |
| `AspisOneTxRun.lean:82` theorem `slots_read40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (ha : (run40 D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144) (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p) (query : qu…` | R |
| `AspisOneTxRun.lean:97` theorem `consistent40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) : ∀ a ∈ (run40 D P H).1, a.2 = H a.1` | R |
| `AspisOneTxRun.lean:101` theorem `distinct_bound40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : firstReads emptyTable (run40 D P H).1 ≤ Q+1111` | R |
| `AspisOneTxRun.lean:119` theorem `chain_reads40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (j : Nat) (hj : j < 40) (a : Bytes) (ha : a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H (input P H).statement (input P H).proof j).toProgram).1.m…` | R |
| `AspisOneTxRun.lean:138` theorem `transcript_eq_of_chains` | `(D : LiteralByteProtocol.Decoder) (H H' : Bytes → State) (x : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) : ∀ n, (∀ j, j < n → ∀ a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf j).toProgram).1.m…` | R |
| `AspisOneTxRun.lean:162` theorem `view_run40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) : view (run40 D P H) = ((run40 D P H).1, (((input P H).statement,(input P H).proof),(run40 D P H).2.2))` | R |
| `AspisOneTxRun.lean:168` theorem `frame_eq40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (n : Nat) (hn : n ≤ 40) : RawCutWordsFromView.frameFromView D (view (run40 D P H)) n = RawCutWordsFromView.frame D H (input P H).statement (input P H).pr…` | R |
| `AspisOneTxRun.lean:178` theorem `firstCell_mem40` | `(H : Bytes → State) (s : Sampler Bytes State LiteralTranscript.Challenge) (a : Bytes) (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst` | R |
| `AspisOneTxRun.lean:194` theorem `frame_read40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (row : Nat) (bound : row < 40) : Read (run40 D P H).1 (RawCutWordsFromView.frameFromView D (view (run40 D P H)) row)` | R |
| `AspisOneTxRun.lean:224` abbrev `frames40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (k : Fin 3) : Bytes` | R |
| `AspisOneTxRun.lean:227` theorem `targets40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (ha : (run40 D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144) (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p) (query : qu…` | R |
| `AspisOneTxRun.lean:308` theorem `maps_eq_builder40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (p : Parsed) (targets : ∀ k : Fin 3, BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k) (frames40 D P H k) = some (committedRoot p k.…` | R |
| `AspisOneTxRun.lean:332` theorem `accepted_checks40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (accepted : (run40 D P H).2.2 = true) (clean : ¬ hitsBad (AllAddressCollision.bad SelectedT…` | R |

### AspisRec40CleanStatement

FinalDecodes and checked/clean propositions refer to old fixed-message execution; use effective chains.

Local imports: AspisCharge40, AspisOneTxDecision, AspisRec40HitMass. Source SHA-256: `3c3fcfb22648354dded9919bcae06a532297a256a9972f122adb8eb6153dd837`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40CleanStatement.lean:33` abbrev `compiledRows40` | `(D : LiteralByteProtocol.Decoder) (dO : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) (H : Bytes → State)` | C |
| `AspisRec40CleanStatement.lean:40` def `CheckedAcceptance40` | `(D : LiteralByteProtocol.Decoder) (dO : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) (Q : Nat) : Prop` | C |
| `AspisRec40CleanStatement.lean:49` def `CleanAcceptedModel40` | `(D : LiteralByteProtocol.Decoder) (exp : RawRecordedOracleExtractionMassBin.Experiment) (hit : RawCutProverCompiler.RunView → Prop) : Prop` | C |
| `AspisRec40CleanStatement.lean:65` def `bad40` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (Q : Nat) (run : RawCutProverCompiler.RunView) : Prop` | C |
| `AspisRec40CleanStatement.lean:72` def `FinalDecodes` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : RawCutProverCompiler.RunView) : Prop` | C |

### AspisOneTxCheckedAcceptance

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisOneTxRun, AspisRec40CleanStatement. Source SHA-256: `cf5d5b2c22d7f49ba6ee02e6a802effffcf54e74ea6929f3fa7f4a220297383b`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisOneTxCheckedAcceptance.lean:40` abbrev `output40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State)` | R |
| `AspisOneTxCheckedAcceptance.lean:42` abbrev `rows40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State)` | R |
| `AspisOneTxCheckedAcceptance.lean:48` theorem `verifier_enrich40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (w : Words) (i : Input) : AspisRec40.HitMass.verifier D d (enrich w i) = AspisRec40.HitMass.verifier D d i` | R |
| `AspisOneTxCheckedAcceptance.lean:52` theorem `recorded_eval40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (build : RawCutProverCompiler.RunView → Words) (P : Prover) (H : Bytes → State) : eval H (AspisRec40.HitMass.recorded D d build P) = let v` | R |
| `AspisOneTxCheckedAcceptance.lean:66` theorem `original_view40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : view (eval H (AspisRec40.HitMass.original D d P)) = eval H (AspisRec40.Decision.original D (d (eval H P).2.stored) (OraclePortStoredProj…` | R |
| `AspisOneTxCheckedAcceptance.lean:74` theorem `recorded_view40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (build : RawCutProverCompiler.RunView → Words) (P : Prover) (H : Bytes → State) : view (eval H (AspisRec40.HitMass.recorded D d build P)) = eval H (AspisRec40.Decision.ann…` | R |
| `AspisOneTxCheckedAcceptance.lean:90` theorem `original_fixed40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (s : Bytes) (P : Prover) (H : Bytes → State) : view (eval H (AspisRec40.HitMass.original D d (canon (OraclePortStoredReductionC7.fixStored s P)))) = eval H (AspisRec40.Dec…` | R |
| `AspisOneTxCheckedAcceptance.lean:97` theorem `annotated_fixed40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (s : Bytes) (P : Prover) (H : Bytes → State) : view (eval H (AspisRec40.HitMass.annotated D d (canon (OraclePortStoredReductionC7.fixStored s P)))) = eval H (AspisRec40.De…` | R |
| `AspisOneTxCheckedAcceptance.lean:106` theorem `message_idem` | `(i : Nat) (m : LiteralTranscript.Message) : R16CanonReduction.message i (R16CanonReduction.message i m) = R16CanonReduction.message i m` | R |
| `AspisOneTxCheckedAcceptance.lean:111` theorem `canonical_valid40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (accepted : (run40 D (canon P) H).2.2 = true) : ∀ row, row < 33 → LiteralTranscript.valid row ((Run.input (canon P) H).proof row)` | R |
| `AspisOneTxCheckedAcceptance.lean:127` theorem `restore_canon_late` | `(w : Words) (n : Nat) (h2 : n ≠ 2) (h30 : n ≠ 30) (m : LiteralTranscript.Message) : restore w n (LiteralTranscript.erase (R16CanonReduction.message n m)) = enrichMessage w (R16CanonReduction.message n m)` | R |
| `AspisOneTxCheckedAcceptance.lean:136` theorem `rows_gen` | `(p : Parsed) (q : Fin 22 → Fin 262144) (w : Words) (P : LiteralTranscript.Prefix) (ok : ∀ n (bound : n < P.rounds.length), restore w n (LiteralTranscript.erase (P.rounds[n]'bound).1) = enrichMessage w (P.rounds[n]'bound)…` | R |
| `AspisOneTxCheckedAcceptance.lean:152` theorem `ok_gen` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (w : Words) (valid : ∀ row, row < 33 → LiteralTranscript.valid row (pf row)) (late : ∀ n, 33 ≤ n → ∃ m, …` | R |
| `AspisOneTxCheckedAcceptance.lean:174` theorem `rows_eq40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (accepted : (run40 D (canon P) H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144) : reword (BinCompiledRunWordStability.wordsFromRun D (view (run40 D …` | R |
| `AspisOneTxCheckedAcceptance.lean:204` theorem `output_statement40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) : (output40 D dV_aspis (canon P) H).statement = (reached40 D (canon P) H).statement` | R |
| `AspisOneTxCheckedAcceptance.lean:216` theorem `accepted_checks_canon40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (accepted : (run40 D (canon P) H).2.2 = true) (clean : ¬ hitsBad (AllAddressCollision.bad S…` | R |
| `AspisOneTxCheckedAcceptance.lean:234` def `CheckedAcceptanceC4_40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (Q : Nat) : Prop` | R |
| `AspisOneTxCheckedAcceptance.lean:240` theorem `original_clean40` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) (Q : Nat) (clean : ¬ RecordedBinaryExperimentBin.binaryCollision Q (view (eval H (AspisRec40.HitMass.annotated D d P)))) : ¬ hitsBad (AllA…` | R |
| `AspisOneTxCheckedAcceptance.lean:253` theorem `checked_acceptance40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : CheckedAcceptanceC4_40 D dV_aspis (canon P) (Q+1111)` | R |
| `AspisOneTxCheckedAcceptance.lean:262` theorem `fibre_checks40` | `(D : LiteralByteProtocol.Decoder) (s : Bytes) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : AspisRec40.CleanStatement.CheckedAcceptance40 D (dV_aspis s) (OraclePortStoredReductionC7.pairPro…` | R |

### AspisRec40Frames

Computes frames from fixed prover messages; effective message at 33 replaces pf 33.

Local imports: AspisRec40HitMass. Source SHA-256: `9da2706650d0817553b1e4d195c3677fbb0788f0036e2d2638e123430960a778`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40Frames.lean:31` abbrev `pr` | `(D : LiteralByteProtocol.Decoder)` | C |
| `AspisRec40Frames.lean:32` abbrev `V` | `(D : LiteralByteProtocol.Decoder) (d : Decision)` | C |
| `AspisRec40Frames.lean:35` theorem `lift_from` | `(D : LiteralByteProtocol.Decoder) (d : ErasedPrefix → ErasedMessage → Bool) (pf : Proof) (n : Nat) (p : LiteralTranscript.Prefix) : AspisRec40.Decision.verifierFrom D (lift d) pf n p = FS2.verifierFrom (pr D) (decisionOn…` | C |
| `AspisRec40Frames.lean:48` theorem `lift_verifier` | `(D : LiteralByteProtocol.Decoder) (d : ErasedPrefix → ErasedMessage → Bool) (pub : Public) (pf : Proof) : V D (lift d) pub pf = AspisRows40.Starts.verifier D d pub pf` | C |
| `AspisRec40Frames.lean:53` theorem `lift_verifier_fun` | `(D : LiteralByteProtocol.Decoder) (d : ErasedPrefix → ErasedMessage → Bool) : V D (lift d) = AspisRows40.Starts.verifier D d` | C |
| `AspisRec40Frames.lean:60` theorem `sampler_reads` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) (pub : Public) (pf : Proof) (i : Nat) (hi : i < 40) (a : Bytes) (ha : a ∈ (eval H ((pr D).chain H pub pf i).toProgram).1.map Prod.fst) : a ∈ (eval H (V…` | C |
| `AspisRec40Frames.lean:72` theorem `transcript_eq_of_agrees` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (H H' : Bytes → State) (pub : Public) (pf : Proof) (h : ∀ a ∈ (eval H (V D d pub pf)).1.map Prod.fst, H' a = H a) (n : Nat) (hn : n ≤ 40) : (pr D).transcript H' pub pf n =…` | C |
| `AspisRec40Frames.lean:93` theorem `verifier_reads_in_experiment` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) (a : Bytes) (ha : a ∈ (eval H (V D d (eval H (experiment P (V D d))).2.1.1 (eval H (experiment P (V D d))).2.1.2)).1.map Prod.fst) : a ∈ (…` | C |
| `AspisRec40Frames.lean:103` theorem `recorded_transcript_eq` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) (i : Nat) (hi : i ≤ 40) : let v` | C |
| `AspisRec40Frames.lean:116` theorem `frame_eq` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : Public) (pf : Proof) (i : Nat) : frame D H pub pf i = (firstCell ((pr D).chain H pub pf i)).getD []` | C |
| `AspisRec40Frames.lean:123` theorem `frameFromView_eq` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) (i : Nat) (hi : i ≤ 40) : let v` | C |
| `AspisRec40Frames.lean:133` theorem `firstCell_mem` | `(H : Bytes → State) (s : Sampler Bytes State LiteralTranscript.Challenge) (a : Bytes) (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst` | C |
| `AspisRec40Frames.lean:148` theorem `chain_firstCell` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : Public) (pf : Proof) (i : Nat) : firstCell ((pr D).chain H pub pf i) ≠ none` | C |
| `AspisRec40Frames.lean:161` theorem `frame_firstCell` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : Public) (pf : Proof) (i : Nat) : firstCell ((pr D).chain H pub pf i) = some (frame D H pub pf i)` | C |
| `AspisRec40Frames.lean:170` theorem `frame_read` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) (i : Nat) (hi : i < 40) : let v` | C |
| `AspisRec40Frames.lean:180` theorem `commitment_cut_eq` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (buildWords : RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover) (H : Bytes → State) (f : Bytes) (hf : Read (eval H (experiment P (V D d))).1 f) : BinRawByteCutR…` | C |
| `AspisRec40Frames.lean:191` theorem `wordsFromRun_compiled_eq_original` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : BinCompiledRunWordStability.wordsFromRun D (eval H (experiment (AspisRec40.Decision.compiled D d (BinCompiledRunWordStability.wordsFromR…` | C |
| `AspisRec40Frames.lean:235` theorem `output_pair` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : (eval H (AspisRec40.Decision.original D d P)).2.1 = (AspisRec40.Decision.base D P H).2.1` | C |
| `AspisRec40Frames.lean:243` theorem `base_lift` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) : AspisRec40.Decision.base D P H = eval H (experiment P (V D (lift (fun _ _ => true))))` | C |
| `AspisRec40Frames.lean:249` theorem `words_prefix` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : BinCompiledRunWordStability.wordsFromRun D (eval H (AspisRec40.Decision.original D d P)) = BinCompiledRunWordStability.wordsFromRun D (A…` | C |

### AspisRec40CleanA

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisRec40CallBudget, AspisRec40Frames, AspisRows40Literal. Source SHA-256: `148bf2dea5843a7d94a4d883f602c60f1f0a8b28f2421e5aada5c30c9063f499`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40CleanA.lean:18` abbrev `pr` | `(D : LiteralByteProtocol.Decoder)` | R |
| `AspisRec40CleanA.lean:22` theorem `projected_eq_recorded` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : eval H (AspisRec40.HitMass.projected D d P) = eval H (AspisRec40.Decision.recorded D (d (eval H P).2.stored) (AspisRec40.ChargePrefix.pr…` | R |
| `AspisRec40CleanA.lean:36` theorem `recorded_accepts` | `(D : LiteralByteProtocol.Decoder) (dO : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) (H : Bytes → State) : (eval H (AspisRec40.Decision.recorded D dO P)).2.2 = (eval H (AspisRec40.Decision.or…` | R |
| `AspisRec40CleanA.lean:45` theorem `same_transcript` | `(D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) : (eval H (AspisRec40.HitMass.projected D d P)).2.1 = (eval H (AspisRec40.ChargePrefix.charged D P)).2.1` | R |
| `AspisRec40CleanA.lean:68` theorem `original_accepts` | `(D : LiteralByteProtocol.Decoder) (dO : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) (H : Bytes → State) : (eval H (AspisRec40.Decision.original D dO P)).2.2 = (eval H (OracleDecisionFeasibil…` | R |

### AspisRec40CleanB

Accepted proof schedule/format must no longer constrain dead pf 33; first-33 format remains R1.

Local imports: AspisRec40CleanStatement, AspisRows40Literal. Source SHA-256: `e9a1fa0f7a0d026e5bb5f666cb3033496faec6bcd175a9fa3b598e7212c481dc`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40CleanB.lean:21` abbrev `pr` | `(D : LiteralByteProtocol.Decoder)` | C |
| `AspisRec40CleanB.lean:25` theorem `rowEntry_of_valid_getElem` | `(rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge)) (i : Nat) (hi : i < rs.length) (hv : LiteralTranscript.valid i (rs[i]'hi).1) : ∃ m c, rs[i]? = some (m, c) ∧ LiteralTranscript.valid i m` | C |
| `AspisRec40CleanB.lean:32` theorem `valid_of_readAt` | `(rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge)) (i : Nat) (hi : i < rs.length) {A : Type} (decode : AspisV8R19.DuplexFrames.Bytes → Option A) (value : A) (h : LiteralOpeningStages.readAt rs i decode…` | C |
| `AspisRec40CleanB.lean:42` theorem `schedule_of_matching` | `(rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge)) (data : MatchingSupport.Data AspisAcceptance.EW) (matchingRead : LiteralMatchingData.read rs = some data) (hlen : 32 ≤ rs.length) : ∀ i, i ≤ 30 → ∃ m …` | C |
| `AspisRec40CleanB.lean:102` theorem `take33_eq` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) : ((pr D).transcript H pub pf 40).rounds.take 33 = ((LiteralByteProtocol.protocol D).transcript H pub pf…` | C |
| `AspisRec40CleanB.lean:109` theorem `valid_of_checks` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (c : AspisAcceptance.AspisChecks AspisOneTx.decodePairS pub ((pr D).transcript H pub pf 40).rounds) : ∀ …` | C |
| `AspisRec40CleanB.lean:147` theorem `format_of_checks` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (c : AspisAcceptance.AspisChecks AspisOneTx.decodePairS pub ((pr D).transcript H pub pf 40).rounds) : RW…` | C |

### AspisRec40CleanRun

All-row chains_eq/chal_eq become false; restrict R1 comparison to rows below 33 and adapt clean split/follow.

Local imports: AspisRec40CleanStatement, AspisRec40Frames. Source SHA-256: `2f43921b16c52acd995ce8cca130334a2846f14ef2446755f7bee7f2b71dcb2a`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40CleanRun.lean:31` abbrev `pr` | `(D : LiteralByteProtocol.Decoder)` | C |
| `AspisRec40CleanRun.lean:32` abbrev `r1base` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State)` | C |
| `AspisRec40CleanRun.lean:34` abbrev `base` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State)` | C |
| `AspisRec40CleanRun.lean:37` theorem `chains_eq` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) : (fun j => (eval H ((pr D).chain H pub pf j).toProgram).1) = (fun j => (eval H ((LiteralByteProtoc…` | C |
| `AspisRec40CleanRun.lean:45` theorem `base_split` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) : (∃ tail, (base D P H).1 = (r1base D P H).1 ++ tail) ∧ (base D P H).2.1 = (r1base D P H).2.1` | C |
| `AspisRec40CleanRun.lean:57` theorem `frame_read_r1` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) (n : Nat) (hn : n < 33) : Read (r1base D P H).1 (frame D H (r1base D P H).2.1.1 (r1base D P H).2.1.2 n)` | C |
| `AspisRec40CleanRun.lean:62` theorem `words_base_eq` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) : BinCompiledRunWordStability.wordsFromRun D (base D P H) = BinCompiledRunWordStability.wordsFromRun D (r1base D P H)` | C |
| `AspisRec40CleanRun.lean:93` theorem `charged_split` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) : (∃ tail, (eval H (AspisRec40.ChargePrefix.charged D P)).1 = (eval H (Frozen2StartChargePrefix.charged D P)).1 ++ tail) ∧ (…` | C |
| `AspisRec40CleanRun.lean:108` theorem `chal_eq` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (n : Nat) : (pr D).chal H pub pf n = (LiteralByteProtocol.protocol D).chal H pub pf n` | C |
| `AspisRec40CleanRun.lean:116` theorem `decodes_r1rows` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) (Q : Nat) (hQ : firstReads emptyTable (base D P H).1 ≤ Q) (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParam…` | C |
| `AspisRec40CleanRun.lean:191` def `Decodes40` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : RawCutProverCompiler.RunView) : Prop` | C |
| `AspisRec40CleanRun.lean:200` theorem `decodes40` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) (Q : Nat) (hQ : firstReads emptyTable (base D P H).1 ≤ Q) (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParam…` | C |
| `AspisRec40CleanRun.lean:215` theorem `chains_read` | `(D : LiteralByteProtocol.Decoder) : ChainsRead (pr D)` | C |
| `AspisRec40CleanRun.lean:230` theorem `charged_reads` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) (n : Nat) (a : Bytes) (hn : n < 40) (hf : firstCell ((pr D).chain H (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.1 (ev…` | C |
| `AspisRec40CleanRun.lean:247` theorem `classifier40_eq` | `: AspisCharge40.classifier40 AspisOneTx.decodePairS = fun p m (_t : Table Bytes State) c => AspisAcceptance.bad AspisOneTx.decodePairS p m c` | C |
| `AspisRec40CleanRun.lean:257` theorem `hit_in_prefix` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) (hdec : Decodes40 D H (eval H (AspisRec40.ChargePrefix.charged D P))) (hhit : GenericNoHit.hitFrom (AspisAcceptance.bad Aspi…` | C |

### AspisRec40CleanTag

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisOneTxChecks, AspisRec40CleanA. Source SHA-256: `4b0fe565a0902c53746877a07ac32fc732c2ed94452fa2bf94277d8eabf43997`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40CleanTag.lean:23` abbrev `pr` | `(D : LiteralByteProtocol.Decoder)` | R |
| `AspisRec40CleanTag.lean:31` theorem `guard_tag` | `(X : RawCutTranscriptRun.ErasedPrefix) (h : OraclePortAdmission.Guard (AspisOneTx.take33 X)) : X.statement.tag = 2` | R |
| `AspisRec40CleanTag.lean:37` theorem `tag_of_admitS` | `(D : LiteralByteProtocol.Decoder) (core : OraclePortExperiment.Decision) (P : RawCutProverCompiler.Prover) (H : Bytes → State) (ha : (eval H (AspisRec40.Decision.original D (AspisOneTx.admitS core) P)).2.2 = true) : (eva…` | R |
| `AspisRec40CleanTag.lean:47` theorem `accepted_tag` | `(D : LiteralByteProtocol.Decoder) (s : Bytes) (P : RawCutProverCompiler.Prover) (H : Bytes → State) (ha : (eval H (AspisRec40.Decision.original D (AspisOneTx.dV_aspis s) P)).2.2 = true) : (eval H P).2.1.tag = 2` | R |

### AspisRec40CleanWords

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisRec40CleanB, AspisRec40Frames. Source SHA-256: `f7c35226e108b268a3e0415cd44635d45011f6ac502a1baa75a98ec0d401d2eb`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40CleanWords.lean:20` abbrev `pr` | `(D : LiteralByteProtocol.Decoder)` | R |
| `AspisRec40CleanWords.lean:24` theorem `proof_idempotent` | `(w : Words) (pf : LiteralProtocol.Proof) : RawCutTranscriptRun.proof w (RawCutTranscriptRun.proof w pf) = RawCutTranscriptRun.proof w pf` | R |
| `AspisRec40CleanWords.lean:31` theorem `extractor_word_alignment` | `(D : LiteralByteProtocol.Decoder) (d : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) (H : Bytes → State) (checks : let run` | R |

### AspisRec40FinalShape

entry_message says m=pf i even at 33; exclude 33; submitted LatePayload starts at 34.

Local imports: AspisRec40CleanStatement. Source SHA-256: `461354d6becedef1b8c329e2803e345cce6e5dc81bad1d9a86777b343fa6a609`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalShape.lean:30` abbrev `pr` | `(D : LiteralByteProtocol.Decoder)` | C |
| `AspisRec40FinalShape.lean:33` def `LatePayload` | `(pf : LiteralProtocol.Proof) : Prop` | C |
| `AspisRec40FinalShape.lean:36` theorem `payload_of_decode` | `(m : LiteralTranscript.Message) (x : AspisAcceptance.EW × AspisAcceptance.EW) (h : AspisOneTx.decodePairS m = some x) : ∃ b, LiteralTranscript.erase m = .payload b` | U |
| `AspisRec40FinalShape.lean:43` theorem `latePayload_enrich` | `(w : CanonicalCutEnrichedTranscript.Words) (pf : LiteralProtocol.Proof) : LatePayload (RawCutTranscriptRun.proof w pf) ↔ LatePayload pf` | C |
| `AspisRec40FinalShape.lean:49` theorem `entry_message` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (i : Nat) (hi : i < 40) (m : LiteralTranscript.Message) (ch : LiteralTranscript.Challenge) (h : ((pr D).…` | C |
| `AspisRec40FinalShape.lean:59` theorem `latePayload_of_checks` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (c : AspisAcceptance.AspisChecks AspisOneTx.decodePairS pub ((pr D).transcript H pub pf 40).rounds) : La…` | C |
| `AspisRec40FinalShape.lean:77` theorem `latePayload_of_payloads` | `(pf : LiteralProtocol.Proof) (h : ∀ i, 33 ≤ i → i < 40 → ∃ b, pf i = .payload b) : LatePayload pf` | C |
| `AspisRec40FinalShape.lean:86` theorem `finalDecodes_fails_initial` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : RawCutProverCompiler.RunView) (r : State) (w : LiteralTranscript.C1Word) (h35 : v.2.1.2 35 = .initial r w) : ¬ AspisRec40.CleanStatement.FinalDecodes D H v` | C |

### AspisRec40Clean

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisRec40CallBudgetAspis, AspisRec40CleanA, AspisRec40CleanB, AspisRec40CleanRun, AspisRec40CleanTag, AspisRec40CleanWords, AspisRec40FinalShape. Source SHA-256: `638ab4794bdef025e4e2b87c9dd132b959c4a8fddd71dda9d6fe3c3d035f765e`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40Clean.lean:34` abbrev `pr` | `(D : LiteralByteProtocol.Decoder)` | R |
| `AspisRec40Clean.lean:42` theorem `accepted_facts` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hchecks : ∀ s, AspisRec40.CleanStatement.CheckedAcceptance40 D (AspisOneTx.dV_aspis s) (AspisRec40.ChargePrefix.prover P) (Q+1111)) (H : Bytes → State) (hc : ¬ Re…` | R |
| `AspisRec40Clean.lean:78` theorem `clean40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (hchecks : ∀ s, AspisRec40.CleanStatement.CheckedAcceptance40 D (AspisOneTx.dV_aspis s) (AspisRec40.ChargePrefi…` | R |
| `AspisRec40Clean.lean:150` theorem `hit_in_prefix_of` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (hchecks : ∀ s, AspisRec40.CleanStatement.CheckedAcceptance40 D (AspisOneTx.dV_aspis s) (AspisRec40.ChargePrefi…` | R |

### AspisRec40CleanJoin

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisFailureBound, AspisOneTxCheckedAcceptance, AspisRec40Clean. Source SHA-256: `ee8551f5e46bcde1146a0e9510ca4dfbeed3e0434853a7e3762e2a9182f0f899`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40CleanJoin.lean:32` theorem `checks_of_fibre` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (s : Bytes) : AspisRec40.CleanStatement.CheckedAcceptance40 D (AspisOneTx.dV_aspis s) (AspisRec40.ChargePrefix.…` | R |
| `AspisRec40CleanJoin.lean:40` theorem `accepted_checks40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : AspisFailureBound.AcceptedChecks40 D P Q` | R |
| `AspisRec40CleanJoin.lean:47` theorem `word_alignment40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : AspisFailureBound.WordAlignment40 D P Q` | R |
| `AspisRec40CleanJoin.lean:54` theorem `hit_in_prefix40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (hfinal : ∀ H : Bytes → State, firstReads emptyTable (eval H (AspisRec40.ChargePrefix.base D P)).1 ≤ Q+1111 → ¬…` | R |

### AspisFailureBoundJoined

FinalDecoding40 joins accepted/clean/follow on NEW experiment; no new top premise permitted.

Local imports: AspisRec40CleanJoin. Source SHA-256: `f8ee9045b9c4006f6259ee9bfb9194385903e097cda495fac09679d16f600bd0`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisFailureBoundJoined.lean:46` def `FinalDecoding40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) : Prop` | R |
| `AspisFailureBoundJoined.lean:58` theorem `failure_bound40P_of_final` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (hfinal : FinalDecoding40 D P Q) : lazyMean (AspisFailureBound.exp D P) emptyTable failureMass + QueryScanModel…` | R |

### AspisNumeric

Exact numeric constants unchanged.

Local imports: AspisRowStarts40. Source SHA-256: `dc2f0d20aaf8d6780a9ec49c9a83cbaafeec1e289648c92a8c72b429dc6318b5`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisNumeric.lean:25` abbrev `rhs` | `(Q : Nat) : ℚ` | U |
| `AspisNumeric.lean:31` theorem `atom_eq` | `: SemanticBudget.atom = 1 / (2147483647 : ℚ)^4 + 1 / (2:ℚ)^256` | U |
| `AspisNumeric.lean:36` theorem `queryCap_eq` | `: UnifiedQueryDensity.queryCap = (3204816658150512709790016143025871214703406297554365823658832464480 : ℚ) / 143459390671643080338858006328548634467103740668941284234642666778199466504034122047364474303283200` | U |
| `AspisNumeric.lean:43` theorem `openingCap_nonneg` | `: 0 ≤ OpeningSamplerBound.openingCap` | U |
| `AspisNumeric.lean:47` theorem `budget0_eq` | `: LiteralClassifier.budget 0 = 217600 * SemanticBudget.atom` | U |
| `AspisNumeric.lean:52` theorem `budget1_eq` | `: LiteralClassifier.budget 1 = 54400 * SemanticBudget.atom` | U |
| `AspisNumeric.lean:57` theorem `budget26_eq` | `: LiteralClassifier.budget 26 = SemanticBudget.atom` | U |
| `AspisNumeric.lean:61` theorem `budget31_eq` | `: LiteralClassifier.budget 31 = UnifiedQueryDensity.queryCap` | U |
| `AspisNumeric.lean:65` theorem `budget32_eq` | `: LiteralClassifier.budget 32 = 21 * 5444517880876220229045745149051146347265 / (2^256 : ℚ)` | U |
| `AspisNumeric.lean:74` theorem `capMax_eq` | `: capMax = UnifiedQueryDensity.queryCap` | U |
| `AspisNumeric.lean:92` theorem `capMax_le_tight` | `: capMax ≤ 9063 / (10000 * 2^105)` | U |
| `AspisNumeric.lean:95` theorem `capMax_ge` | `: (9061 : ℚ) / (10000 * 2^105) ≤ capMax` | U |
| `AspisNumeric.lean:98` theorem `capMax_le` | `: capMax ≤ 1 / 2^105` | U |
| `AspisNumeric.lean:103` theorem `cc_sem` | `(k : Nat) (h0 : 0 < k) (h : k < 26) : classCap k = LiteralClassifier.budget 1` | U |
| `AspisNumeric.lean:107` theorem `cc_open` | `(k : Nat) (hlo : 27 ≤ k) (hhi : k < 31) : classCap k = OpeningSamplerBound.openingCap` | U |
| `AspisNumeric.lean:112` theorem `cc_one` | `(k : Nat) (hc : cls k = k) (h1 : k ≠ 1) (h27 : k ≠ 27) (h33 : k ≠ 33) : classCap k = LiteralClassifier.budget k` | U |
| `AspisNumeric.lean:118` theorem `sum_range33` | `(f : Nat → ℚ) : ((List.range 33).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f …` | U |
| `AspisNumeric.lean:126` theorem `classCaps_sum` | `: ((List.range 33).map classCap).sum = LiteralClassifier.budget 0 + 25 * LiteralClassifier.budget 1 + LiteralClassifier.budget 26 + 4 * OpeningSamplerBound.openingCap + LiteralClassifier.budget 31 + LiteralClassifier.bud…` | U |
| `AspisNumeric.lean:144` theorem `verifierCharge40_closed` | `: verifierCharge40 = 1577601 * SemanticBudget.atom + 4 * OpeningSamplerBound.openingCap + 2 * UnifiedQueryDensity.queryCap + 34 * (5444517880876220229045745149051146347265 / (2^256 : ℚ))` | U |
| `AspisNumeric.lean:153` theorem `verifierCharge40_le_tight` | `: verifierCharge40 ≤ 15068 / (100000 * 2^100)` | U |
| `AspisNumeric.lean:159` theorem `verifierCharge40_le` | `: verifierCharge40 ≤ 151 / (1000 * 2^100)` | U |
| `AspisNumeric.lean:162` theorem `verifierCharge40_ge` | `: 150 / (1000 * 2^100) ≤ verifierCharge40` | U |
| `AspisNumeric.lean:172` theorem `scan_le` | `: 1 / (2:ℚ)^454 ≤ 1 / (2:ℚ)^126` | U |
| `AspisNumeric.lean:175` theorem `rhs_zero_lt` | `: rhs 0 < 151 / (1000 * 2^100)` | U |
| `AspisNumeric.lean:189` theorem `per_query_core` | `(x c v : ℚ) (hx0 : 0 ≤ x) (hx : x ≤ 2^150) (hc : c ≤ 1 / 2^105) (hv : v ≤ 151 / (1000 * 2^100)) : 6 * (x + 1111)^2 / (256^32 : ℚ) + (x * c + v) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454 ≤ (x + 1) / 2^100` | U |
| `AspisNumeric.lean:207` theorem `rhs_per_query` | `(Q : Nat) (hQ : Q ≤ 2^150) : rhs Q ≤ ((Q : ℚ) + 1) / 2^100` | U |

### AspisNumericBound

Numerical final inequality instantiated on NEW failure experiment; no constant change.

Local imports: AspisFailureBoundJoined, AspisNumeric. Source SHA-256: `f977d68d7d32c6c51531900104ccbd002c0996e4d813cddcdf6f48af67b37ebe`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisNumericBound.lean:5` theorem `by` | `Lean. Kind of result: a CONDITIONAL MODEL THEOREM. It composes \`AspisFailureBound.Joined.failure_bound40P_of_final\` with the arithmetic of \`AspisNumeric.rhs_per_query\`. It is conditional on \`FinalDecoding40\`, which is op…` | R |
| `AspisNumericBound.lean:24` theorem `failure_le_per_query` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hQ : Q ≤ 2^150) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (hfinal : AspisFailureBound.Joined.FinalDecoding40 D P Q) : lazyMean (AspisFailureBound.exp D …` | R |

### AspisRec40FinalRun

Generic arbitrary-payload address run; retain all old lemmas and add NEW concrete effective-proof evaluation counterparts.

Local imports: (none). Source SHA-256: `12a729f23a1ad9a0580b5db4cac105ad3d96ffd11bd3baf729eb10176a9c8335`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalRun.lean:28` def `protocol` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) : FS2.Protocol (UnifiedSampler.Public L) (Message M) (Challenge Cv) W (UnifiedProtocol.Proof M) (Addr L) State` | U |
| `AspisRec40FinalRun.lean:38` theorem `protocol_r1_fields` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) : (protocol p hD extract).samp = (UnifiedProtocol.protocol p hD extract).samp ∧ (protocol p hD extract).msg = (Unif…` | U |
| `AspisRec40FinalRun.lean:44` theorem `transcript_eq` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (H : Addr L → State) (pub : UnifiedSampler.Public L) (π : UnifiedProtocol.Proof M) : ∀ n, (protocol p hD extract).t…` | U |
| `AspisRec40FinalRun.lean:67` theorem `chain_eq` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (H : Addr L → State) (pub : UnifiedSampler.Public L) (π : UnifiedProtocol.Proof M) (i : Nat) : (protocol p hD extra…` | U |
| `AspisRec40FinalRun.lean:80` def `verifier` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (pub : UnifiedSample…` | U |
| `AspisRec40FinalRun.lean:88` theorem `reads` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:101` theorem `verifier_split` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:124` def `trace` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:132` theorem `trace_r1_prefix` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:144` theorem `mem_trace` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:155` theorem `trace_consistent` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:170` theorem `ordinary_reads` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:189` theorem `initial_read` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:199` theorem `reseed_read` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:209` theorem `query_reads` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:230` theorem `final_reads` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalRun.lean:247` theorem `final_state_step` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State) (pub : UnifiedSampler.Public L) (c1 : State) (payload : Nat → M) (hl : p.lbl 0 = 160) (he : p.enc (payload 0) = PublicInitFrame.emptyRecord) (i : Nat) (hlo : 32 ≤ i…` | U |
| `AspisRec40FinalRun.lean:257` theorem `final_address` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State) (pub : UnifiedSampler.Public L) (c1 : State) (payload : Nat → M) (i : Nat) (hi : i ≠ 0) : UnifiedSampler.absorb p i (UnifiedRun.transcript p hD H pub c1 payload i) …` | U |

### AspisRec40FinalBefore

Generic table-before/read/collision facts; retain assumptions and apply to effective trace.

Local imports: AspisRec40FinalRun. Source SHA-256: `60c8544c9bde7eea682f829538cda07bdb7587197138426a54a395ab6e9cbb57`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalBefore.lean:29` theorem `step_before` | `(p : Params M Cv L) (H : Addr L → State) (tr : List (Addr L × State)) (Qtot : Nat) (hcons : ∀ q ∈ tr, q.2 = H q.1) (hQ : firstReads emptyTable tr ≤ Qtot) (hcoll : ¬ hitsBad (badColl p Qtot) emptyTable tr) (a b : Addr L) …` | U |
| `AspisRec40FinalBefore.lean:43` theorem `chain_before` | `(p : Params M Cv L) (H : Addr L → State) (tr : List (Addr L × State)) (Qtot : Nat) (hcons : ∀ q ∈ tr, q.2 = H q.1) (hQ : firstReads emptyTable tr ≤ Qtot) (hcoll : ¬ hitsBad (badColl p Qtot) emptyTable tr) (f : Nat → Addr…` | U |
| `AspisRec40FinalBefore.lean:78` theorem `run_cells` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |

### AspisRec40FollowStatement

Generic FollowClaim for arbitrary address-level payload; specialize pointwise to effective proof without constructing an oracle-querying prover.

Local imports: AspisRec40FinalRun, AspisRows40Final. Source SHA-256: `63e7b9599c8ad43ab40b411dda79e304f569f95a539822c0aa4601ef8ace65f8`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FollowStatement.lean:36` def `jointCtx` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State) (pub : UnifiedSampler.Public L) (c1 : State) (payload : Nat → M) : JointContext.Context M L` | U |
| `AspisRec40FollowStatement.lean:44` def `actualCtx` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State) (pub : UnifiedSampler.Public L) (c1 : State) (payload : Nat → M) (n : Nat) : AspisRows40.Context.Context M L` | U |
| `AspisRec40FollowStatement.lean:53` def `FollowClaim` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) : Prop` | U |

### AspisRec40FinalContext

Generic actual-context/backward-parser result; specialize on effective sequence.

Local imports: AspisRec40FinalBefore, AspisRec40FollowStatement, AspisRows40Context. Source SHA-256: `325cc460571811932e2e926eec1cddadecbda7e1eb1d6056b61fc009ad66765d`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalContext.lean:44` theorem `table_mono` | `(H : Addr L → State) (tr : List (Addr L × State)) (hcons : ∀ q ∈ tr, q.2 = H q.1) (c d : Addr L) (hcd : Before tr c d) (b : Addr L) (v : State) (hb : tableBefore emptyTable tr c b = some v) : tableBefore emptyTable tr d …` | U |
| `AspisRec40FinalContext.lean:53` theorem `parse_address` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State) (pub : UnifiedSampler.Public L) (c1 : State) (payload : Nat → M) (i : Nat) : parseAbsorb (UnifiedSteps.address p hD H pub c1 payload i) = some (UnifiedRecords.previ…` | U |
| `AspisRec40FinalContext.lean:62` theorem `joint_at` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalContext.lean:210` theorem `seek_row` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalContext.lean:255` theorem `back_run` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |
| `AspisRec40FinalContext.lean:296` theorem `readTail_run` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State) (pub : UnifiedSampler.Public L) (c1 : State) (payload : Nat → M) : ∀ m j, AspisRows40.Context.readTail p j ((List.range m).map fun i => UnifiedSteps.address p hD H …` | U |
| `AspisRec40FinalContext.lean:324` theorem `context_at` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State)…` | U |

### AspisRec40FinalSelect

Generic public selection on address trace; specialize on effective sequence.

Local imports: AspisRec40FinalContext, AspisRows40FinalByte. Source SHA-256: `b155ebabc45d99e8ff96c57d5615ac1a3045d760a247ece48e5bc41ffef3f8f5`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalSelect.lean:33` abbrev `M` | `` | U |
| `AspisRec40FinalSelect.lean:34` abbrev `Cv` | `` | U |
| `AspisRec40FinalSelect.lean:35` abbrev `L` | `` | U |
| `AspisRec40FinalSelect.lean:36` abbrev `p` | `` | U |
| `AspisRec40FinalSelect.lean:38` theorem `triple_fst_eq` | `{A B C : Type} {a₁ a₂ : A} {b₁ b₂ : B} {c₁ c₂ : C} (h : (a₁, b₁, c₁) = (a₂, b₂, c₂)) : a₁ = a₂` | U |
| `AspisRec40FinalSelect.lean:46` theorem `select_at` | `{W : Type} (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State) (pub : U…` | U |

### AspisRec40FollowLists

Generic list reconstruction of arbitrary supplied payload sequence; instantiate on effective sequence.

Local imports: AspisRec40FollowStatement. Source SHA-256: `aad99e8bc3029196306b9ce26d62fb45b9e135aa553a38fd671b9f2556984db6`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FollowLists.lean:18` theorem `zip_map_same` | `{α β γ : Type} (l : List α) (f : α → β) (g : α → γ) : (l.map f).zip (l.map g) = l.map (fun x => (f x, g x))` | U |
| `AspisRec40FollowLists.lean:24` theorem `range_succ_shift` | `{α : Type} (f : Nat → α) (m : Nat) : f 0 :: (List.range m).map (fun j => f (j + 1)) = (List.range (m + 1)).map f` | U |
| `AspisRec40FollowLists.lean:29` theorem `range_succ_last` | `{α : Type} (f : Nat → α) (m : Nat) : (List.range m).map f ++ [f m] = (List.range (m + 1)).map f` | U |
| `AspisRec40FollowLists.lean:34` theorem `laterRows_range` | `(σ : Nat → State → Cv) (ans : Addr L → State) (g : Nat → M × Addr L × State) : ∀ (m s : Nat), AspisRows40.Final.laterRows σ ans s ((List.range m).map (fun j => g (s + j))) = (List.range m).map (fun j => ((g (s + j)).1, (…` | U |
| `AspisRec40FollowLists.lean:59` theorem `challenge_plain` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State) (pub : UnifiedSampler.Public L) (c1 : State) (payload : Nat → M) (i : Nat) (hi : 32 ≤ i) : UnifiedRun.challenge p hD H pub c1 payload i = liftChallenge (p.σ i (H (s…` | U |
| `AspisRec40FollowLists.lean:72` theorem `message_payload` | `(c1 : State) (payload : Nat → M) (i : Nat) (hi : 1 ≤ i) : UnifiedRun.message c1 payload i = .payload (payload i)` | U |
| `AspisRec40FollowLists.lean:81` theorem `frames_eq` | `(n : Nat) (hlo : 33 ≤ n) : AspisRows40.Final.frames (AspisRec40.FollowStatement.actualCtx p hD H pub c1 payload n) = (List.range (n - 32)).map (fun j => UnifiedSteps.address p hD H pub c1 payload (32 + j))` | U |
| `AspisRec40FollowLists.lean:96` theorem `messages_eq` | `(n : Nat) (hlo : 33 ≤ n) : AspisRows40.Final.messages (AspisRec40.FollowStatement.actualCtx p hD H pub c1 payload n) = (List.range (n - 32)).map (fun j => payload (32 + j))` | U |
| `AspisRec40FollowLists.lean:112` theorem `frameState_address` | `(i : Nat) : AspisRows40.Final.frameState (UnifiedSteps.address p hD H pub c1 payload i) = UnifiedRecords.previous p hD H pub c1 payload i` | U |
| `AspisRec40FollowLists.lean:119` theorem `nexts_eq` | `(n : Nat) (hlo : 33 ≤ n) : AspisRows40.Final.nexts (AspisRec40.FollowStatement.actualCtx p hD H pub c1 payload n) = (List.range (n - 32)).map (fun j => UnifiedRecords.previous p hD H pub c1 payload (32 + j + 1))` | U |

### AspisRec40FollowPrefix

Generic completed-prefix identity with cached/pending getters; instantiate on effective payload sequence.

Local imports: AspisRec40FollowLists. Source SHA-256: `96cb77d2894d337b1c9f8f64bc4b75e5ce4e7831d5218e449ebaf0cedcf739fb`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FollowPrefix.lean:23` theorem `squeeze_mem_missing` | `(p : Params M Cv L) (T : Table (Addr L) State) (ctx : AspisRows40.Context.Context M L) (b : Addr L) (hb : b ∈ squeezes p T ctx) (hnone : T b = none) : b ∈ missing p T ctx` | U |
| `AspisRec40FollowPrefix.lean:36` theorem `prefix_part` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State) (pub : UnifiedSampler.Public L) (c1 : State) (payload : Nat → M) (hl : p.lbl 0 = 160) (he : p.enc (payload 0) = PublicInitFrame.emptyRecord) (n : Nat) (hlo : 33 ≤ n…` | U |

### AspisRec40FollowProof

Generic follow including arbitrary prior trace/own/pending; reuse pointwise, prove NEW trace correspondence separately.

Local imports: AspisRec40FinalContext, AspisRec40FollowPrefix. Source SHA-256: `c639c53c420bee8ebd089a86611e8c81073cd7e088307dc31dda95f725c740b4`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FollowProof.lean:33` theorem `squeezes_eq` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State) (pub : UnifiedSampler.Public L) (c1 : State) (payload : Nat → M) (n : Nat) (hlo : 33 ≤ n) (T : Table (Addr L) State) (hcells : ∀ j, j < n - 32 → T (UnifiedSteps.add…` | U |
| `AspisRec40FollowProof.lean:53` theorem `squeeze_ne_frame` | `(cn : Addr L) (hparse : (parseAbsorb cn).isSome) (s : State) : squeezeA p s ≠ cn` | U |
| `AspisRec40FollowProof.lean:62` theorem `squeeze_facts` | `(T : Table (Addr L) State) (cn : Addr L) (hparse : (parseAbsorb cn).isSome) (s : State) (hread : Read tr (squeezeA p s)) (hne : s ≠ H cn) (hnone : T (squeezeA p s) = none) : (T (squeezeA p s) = none ∧ Read tr (squeezeA p…` | U |
| `AspisRec40FollowProof.lean:71` theorem `new_facts` | `(T : Table (Addr L) State) (cn : Addr L) (hparse : (parseAbsorb cn).isSome) (ctx : AspisRows40.Context.Context M L) (m : Nat) (f : Nat → State) (hsq : AspisRows40.Final.squeezes p T ctx = (List.range m).map (fun j => squ…` | U |
| `AspisRec40FollowProof.lean:89` theorem `new_disjoint` | `(T : Table (Addr L) State) (ctx : AspisRows40.Context.Context M L) : ∀ b ∈ AspisRows40.Final.jointMissing p T ctx, b ∉ AspisRows40.Final.newMissing p T ctx` | U |
| `AspisRec40FollowProof.lean:100` theorem `joint_facts` | `(T : Table (Addr L) State) (cn : Addr L) (hparse : (parseAbsorb cn).isSome) (rs : List (Rec M)) (e : State) (hpending : ∀ b ∈ PrefixAnswers.missing p T rs, T b = none ∧ Read tr b ∧ b ≠ cn ∧ b ≠ squeezeA p (H cn) ∧ b ≠ ad…` | U |
| `AspisRec40FollowProof.lean:117` theorem `recover_at` | `(T T' : Table (Addr L) State) (hT : ∀ b v, T b = some v → v = H b) (hT' : ∀ b v, T' b = some v → v = H b) (e : State) (a : Addr L) (qs : Nat → State) (K : Nat) (r : AspisV8R19.Q22SamplerProgram.Result) (hseek : DuplexSee…` | U |
| `AspisRec40FollowProof.lean:134` theorem `own_follow` | `(hcons : ∀ q ∈ tr, q.2 = H q.1) (cn : Addr L) (hcnread : Read tr cn) (miss : List (Addr L)) {C : Type} (g : State → List State → C) (hndm : miss.Nodup) (hsep : ∀ b ∈ miss, (tableBefore emptyTable tr cn b = none ∧ Read tr…` | U |
| `AspisRec40FollowProof.lean:179` theorem `follow` | `(p : Params M Cv L) (hD : 5 ≤ p.D) (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) : AspisRec40.FollowS…` | U |

### AspisRec40FinalAddr

Generic address decode/follow; NEW concrete instance needs effective-trace bridge, not a changed generic law.

Local imports: AspisRec40FinalSelect, AspisRec40FollowProof, AspisRows40FinalByte. Source SHA-256: `7154cd171fa621f642c71e2c3d77890e565e9d9bcd265dbd4dae326f637d507b`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalAddr.lean:28` abbrev `M` | `` | U |
| `AspisRec40FinalAddr.lean:29` abbrev `Cv` | `` | U |
| `AspisRec40FinalAddr.lean:30` abbrev `L` | `` | U |
| `AspisRec40FinalAddr.lean:31` abbrev `p` | `` | U |
| `AspisRec40FinalAddr.lean:32` theorem `hD` | `: 5 ≤ p.D` | U |
| `AspisRec40FinalAddr.lean:34` theorem `lbl0` | `: p.lbl 0 = 160` | U |
| `AspisRec40FinalAddr.lean:37` theorem `trace_payload_zero` | `{W : Type} (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State) (pub : UnifiedSampler.P…` | U |
| `AspisRec40FinalAddr.lean:61` theorem `decodes_and_follows_codec` | `{W : Type} (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State) (pub : UnifiedSampler.P…` | U |
| `AspisRec40FinalAddr.lean:100` theorem `decodes_and_follows` | `{W : Type} (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W) (decision : FS.Prefix (UnifiedSampler.Public L) (Message M) (Challenge Cv) → Message M → Bool) (H : Addr L → State) (pub : UnifiedSampler.P…` | U |

### AspisRec40FinalBridgeStatement

W4 uses pf n for followed output and requires pf 33 payload; use effective message and submitted range 34–39.

Local imports: AspisRows40FinalByte, AspisRows40Protocol. Source SHA-256: `2ff0f7c18b7fd3bfe179f1d03006085f94966cc363a2a44dfec8676692c6bed4`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalBridgeStatement.lean:29` def `rawTrace40` | `(decoder : LiteralByteProtocol.Decoder) (draw : LiteralTranscript.Prefix → LiteralTranscript.Message → Bool) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (prior : List (Bytes × State)…` | C |
| `AspisRec40FinalBridgeStatement.lean:36` def `DecodesAndFollows40` | `: Prop` | C |

### AspisRec40FinalLiteral

LateLiteral currently requires payload at pf 33; narrow submitted range to 34–39.

Local imports: AspisRec40ChargePrefix, AspisRec40FinalShape. Source SHA-256: `1b26dc0726091481dc70c06a0681b18f636a9b0bcfc2f159bc873d6029775220`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalLiteral.lean:26` def `LateLiteral` | `(pf : LiteralProtocol.Proof) : Prop` | C |
| `AspisRec40FinalLiteral.lean:31` theorem `canon_message_payload` | `(i : Nat) (h2 : i ≠ 2) (h30 : i ≠ 30) (m : LiteralTranscript.Message) (b : LiteralTranscript.BytesMessage) (h : LiteralTranscript.erase m = .payload b) : R16CanonReduction.message i m = .payload b` | U |
| `AspisRec40FinalLiteral.lean:42` theorem `lateLiteral_of_canon` | `(pf : LiteralProtocol.Proof) (h : FinalShape.LatePayload (R16CanonReduction.proof pf)) : LateLiteral (R16CanonReduction.proof pf)` | C |
| `AspisRec40FinalLiteral.lean:51` theorem `lateLiteral_enrich` | `(w : CanonicalCutEnrichedTranscript.Words) (pf : LiteralProtocol.Proof) (h : LateLiteral pf) : LateLiteral (RawCutTranscriptRun.proof w pf)` | C |
| `AspisRec40FinalLiteral.lean:60` theorem `base_proof` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) : (eval H (ChargePrefix.base D P)).2.1.2 = R16CanonReduction.proof (eval H P).2.proof` | C |
| `AspisRec40FinalLiteral.lean:68` theorem `base_literal` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) (h : FinalShape.LatePayload (eval H (ChargePrefix.base D P)).2.1.2) : LateLiteral (eval H (ChargePrefix.base D P)).2.1.2` | C |
| `AspisRec40FinalLiteral.lean:75` theorem `charged_literal` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) (h : FinalShape.LatePayload (eval H (ChargePrefix.base D P)).2.1.2) : LateLiteral (eval H (ChargePrefix.charged D P)).2.1.2` | C |

### AspisRec40FinalLegacy

Restoration/run equality identifies effective message with pf i; specialize via effective proof, not a replaying prover.

Local imports: AspisRec40FinalLiteral, AspisRec40FinalRun, AspisRows40Protocol. Source SHA-256: `a4420aac78c88f60db74391856c42dd7e9a516a09bc93d0726cae3223bd291ee`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalLegacy.lean:27` abbrev `p` | `` | C |
| `AspisRec40FinalLegacy.lean:28` theorem `hD` | `: 5 ≤ p.D` | U |
| `AspisRec40FinalLegacy.lean:31` def `Valid40` | `(pf : Proof) : Prop` | C |
| `AspisRec40FinalLegacy.lean:34` theorem `message_eq40` | `(pf : Proof) (hv : Valid40 pf) (i : Nat) (hi : i < 40) : LiteralTranscript.erase (pf i) = legacyProtocol.msg (proof pf) i` | C |
| `AspisRec40FinalLegacy.lean:44` theorem `erased_transcript_eq40` | `(decoder : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) (n : Nat) (hn : n ≤ 40) : LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol decoder).…` | C |
| `AspisRec40FinalLegacy.lean:71` theorem `chain_eval_eq40` | `(decoder : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) (i : Nat) (hi : i < 40) : eval H ((LiteralByteProtocol.protocol decoder).chain H pub pf i).toPro…` | C |
| `AspisRec40FinalLegacy.lean:85` theorem `firstCell_map` | `{I J A C : Type} [DecidableEq I] [Inhabited A] (f : I → J) (s : Sampler I A C) : firstCell (ProgramSamplerMap.map f s) = (firstCell s).map f` | C |
| `AspisRec40FinalLegacy.lean:90` theorem `chain_firstCell_eq40` | `(decoder : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) (n : Nat) (hn : n < 40) : firstCell ((AspisRows40.Protocol.protocol decoder).chain H pub pf n) =…` | C |
| `AspisRec40FinalLegacy.lean:104` theorem `legacy_firstCell` | `(H : Addr SelectedTranscriptParams.L → State) (pub : LiteralTranscript.Public) (π : UnifiedProtocol.Proof LiteralTranscript.BytesMessage) (n : Nat) (h0 : n ≠ 0) (h26 : n ≠ 26) (h31 : n ≠ 31) : firstCell (legacyProtocol.c…` | C |
| `AspisRec40FinalLegacy.lean:118` theorem `restricted_trace_eq40` | `{W : Type} (decoder : LiteralByteProtocol.Decoder) (draw : LiteralTranscript.Prefix → LiteralTranscript.Message → Bool) (extract : UnifiedSampler.Public SelectedTranscriptParams.L → Table (Addr SelectedTranscriptParams.L…` | C |
| `AspisRec40FinalLegacy.lean:171` theorem `message_restore` | `(w : Words) (i : Nat) (m : LiteralTranscript.Message) (h : LiteralTranscript.valid i m ∨ (33 ≤ i ∧ ∃ b, m = .payload b)) : message w i (LiteralTranscript.erase m) = enrichMessage w m` | U |
| `AspisRec40FinalLegacy.lean:182` theorem `actual_prefix40` | `(decoder : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (hv : Valid40 pf) (W : Words) (n : Nat) (hn : n ≤ 40) : restorePrefix W (LiteralTranscript.erasePr…` | C |

### AspisRec40FinalBridge

W4 proof composes fixed-message traces; adapt to NEW effective-message/trace correspondence.

Local imports: AspisRec40FinalAddr, AspisRec40FinalBridgeStatement, AspisRec40FinalLegacy. Source SHA-256: `06329741bafbb1ae1778b9a702b732a9f43d3571967d392c3e8b1b00d0efa4fa`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalBridge.lean:37` abbrev `L` | `` | C |
| `AspisRec40FinalBridge.lean:38` abbrev `p` | `` | C |
| `AspisRec40FinalBridge.lean:40` theorem `firstCell_mem` | `{I A C : Type} [DecidableEq I] [Inhabited A] (H : I → A) (s : Sampler I A C) (a : I) (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst` | C |
| `AspisRec40FinalBridge.lean:54` theorem `decodes_and_follows40` | `: FinalBridgeStatement.DecodesAndFollows40` | C |

### AspisRec40FinalWords

Word-choice/frames under old actual transcript; new effective row, same first-query table requirement.

Local imports: AspisRec40CleanRun, AspisRec40FinalShape, AspisRec40Frames. Source SHA-256: `d41a005efe6bcde012b45f0e48aad31e9e6de98a9199bf71d5515c7d37fd9d4e`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalWords.lean:44` abbrev `params` | `` | C |
| `AspisRec40FinalWords.lean:45` abbrev `Run40` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) : RunView` | C |
| `AspisRec40FinalWords.lean:49` abbrev `Run33` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) : RunView` | C |
| `AspisRec40FinalWords.lean:56` theorem `split` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) : (∃ tail, (Run40 D d P H).1 = (Run33 D d P H).1 ++ tail) ∧ (Run40 D d …` | C |
| `AspisRec40FinalWords.lean:70` theorem `consistent40` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) : ∀ q ∈ (Run40 D d P H).1, q.2 = H q.1` | C |
| `AspisRec40FinalWords.lean:75` theorem `frame_read40` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) (i : Nat) (hi : i < 40) : Read (Run40 D d P H).1 (frame D H (Run40 D d …` | C |
| `AspisRec40FinalWords.lean:84` theorem `verifier_read40` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) (a : Bytes) (ha : a ∈ (eval H (AspisRows40.Starts.verifier D d (Run40 D…` | C |
| `AspisRec40FinalWords.lean:97` theorem `before_append` | `{I A : Type} [DecidableEq I] (H : I → A) (tr tail : List (I × A)) (hcons : ∀ q ∈ tr ++ tail, q.2 = H q.1) (a b : I) (hb : Read tr b) (h : Before tr a b) : Before (tr ++ tail) a b` | C |
| `AspisRec40FinalWords.lean:111` theorem `payload_of_valid` | `{i : Nat} (hi0 : i ≠ 0) (m : LiteralTranscript.Message) (hm : LiteralTranscript.valid i m) : ∃ b, LiteralTranscript.erase m = .payload b` | C |
| `AspisRec40FinalWords.lean:122` theorem `firstCell_map` | `{I J A C : Type} [DecidableEq I] [Inhabited A] (label : I → J) (s : Sampler I A C) : firstCell (ProgramSamplerMap.map label s) = (firstCell s).map label` | C |
| `AspisRec40FinalWords.lean:127` theorem `payload_first_cell` | `(i : Nat) (hi0 : i ≠ 0) (P : LiteralTranscript.Prefix) (payloadBytes : SelectedTranscriptParams.Message) : firstCell (LiteralTranscript.samp i P (.payload payloadBytes)) = some (UnifiedSampler.absorb SelectedTranscriptPa…` | C |
| `AspisRec40FinalWords.lean:150` theorem `frame_eq_absorb` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) {i : Nat} (hi0 : i ≠ 0) (payloadBytes : SelectedTranscriptParams.Message) (hm : LiteralTranscript.erase …` | C |
| `AspisRec40FinalWords.lean:173` theorem `next_prefix` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) {j : Nat} (hj0 : j ≠ 0) (hm : ∃ b, LiteralTranscript.erase (pf j) = .payload b) : (frame D H pub pf j).t…` | C |
| `AspisRec40FinalWords.lean:191` theorem `next_state` | `(D : LiteralByteProtocol.Decoder) (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) {i : Nat} (hi0 : i ≠ 0) (hi26 : i ≠ 26) (hi31 : i ≠ 31) (hm : ∃ b, LiteralTranscript.erase (pf i) = .pay…` | C |
| `AspisRec40FinalWords.lean:224` theorem `advance_read40` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) {i : Nat} (hi : i < 40) (hi0 : i ≠ 0) (hi26 : i ≠ 26) (hi31 : i ≠ 31) (…` | C |
| `AspisRec40FinalWords.lean:287` theorem `adjacent40` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat) (hQ : firstReads emptyTable (Run40 D d P H).1 ≤ …` | C |
| `AspisRec40FinalWords.lean:313` theorem `adjacent_all` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat) (hQ : firstReads emptyTable (Run40 D d P H).1 ≤ …` | C |
| `AspisRec40FinalWords.lean:351` theorem `frames_before` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat) (hQ : firstReads emptyTable (Run40 D d P H).1 ≤ …` | C |
| `AspisRec40FinalWords.lean:375` theorem `words_ext` | `(x y : CanonicalCutEnrichedTranscript.Words) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.final = y.final) : x = y` | C |
| `AspisRec40FinalWords.lean:379` theorem `words_of_recover` | `(Tn T32 : Table Bytes State) (r1 r2 r3 : State) (h1 : ∀ tag width, (fun s => RWireRawByteTableWords.recoverFromTable Tn tag width s r1) = (fun s => RWireRawByteTableWords.recoverFromTable T32 tag width s r1)) (h2 : ∀ tag…` | C |
| `AspisRec40FinalWords.lean:400` theorem `words_run_eq` | `(D : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (P : Prover) (H : Bytes → State) : BinCompiledRunWordStability.wordsFromRun D (Run40 D d P H) = BinCompi…` | C |
| `AspisRec40FinalWords.lean:434` theorem `constructed_components40` | `(decoder : LiteralByteProtocol.Decoder) (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) (prover : Prover) (H : Bytes → State) (run : RunView) (hrun : run = eval H (experiment prover (Asp…` | C |

### AspisRec40FinalDecoding

Final decoding closes old W4 for all rows 33–39; use NEW firstCell and effective payload.

Local imports: AspisRec40CleanStatement, AspisRec40FinalBridge, AspisRec40FinalWords, AspisRows40FinalStarts. Source SHA-256: `dc8b33c9c281c7b6d52e4d1417bb60277df899d2e681e8d29db7514de9eb9837`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40FinalDecoding.lean:31` abbrev `p` | `` | C |
| `AspisRec40FinalDecoding.lean:33` theorem `final_decodes` | `(D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover) (Q : Nat) (H : Bytes → State) (hQ : firstReads emptyTable (eval H (AspisRec40.ChargePrefix.base D P)).1 ≤ Q) (hout : ¬ hitsBad (AllAddressCollis…` | C |

### AspisFailureBoundModel

Both top statements keep quantifiers/RHS and failureMass carrier but refer to NEW experiment; neither old result transfers automatically.

Local imports: AspisFailureBoundJoined, AspisNumericBound, AspisRec40FinalDecoding. Source SHA-256: `450df4419691bb45dd02615deb7cf6b34ffc1d6095ac458cf81e2a12f43eeb2f`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisFailureBoundModel.lean:28` theorem `final_decoding40` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (_hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : AspisFailureBound.Joined.FinalDecoding40 D P Q` | R |
| `AspisFailureBoundModel.lean:34` theorem `failure_bound40P_model` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : lazyMean (AspisFailureBound.exp D P) emptyTable failureMass + QueryScanModelFailure.failureProbability (2^18)…` | R |
| `AspisFailureBoundModel.lean:42` theorem `failure_le_per_query_model` | `(D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hQ : Q ≤ 2^150) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : lazyMean (AspisFailureBound.exp D P) emptyTable failureMass + QueryScanModelFailure.failureP…` | R |
| `AspisFailureBoundModel.lean:54` theorem `hq_of_done` | `(x : Input) (Q : Nat) : ∀ H : Bytes → State, (eval H (Program.done x : Prover)).1.length ≤ Q` | U |

### AspisFailureMeasure

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: (none). Source SHA-256: `304e57d81a9cfa80e57a4857592241ff8a2e24d29d6348b7e4f85b3399cb5e32`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|

### AspisHeadlineMeasure

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisCharge40, AspisChargedHitMass40. Source SHA-256: `b8479affda7421b914b5000ed8a2190f810dd2b321ee2cd0fb441609591dcabd`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|

### AspisJoinedMeasure

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisCharge40, AspisFailureBoundJoined. Source SHA-256: `29e932021ac8d32d0fa24545a1ce5b04fd39c18022c9586862c12e694ba3d49a`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|

### AspisPairResidualMerkle

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: (none). Source SHA-256: `6e751d1c820edec3cb44278f952dc3f5b102d78ddc591610f68b1ffc588528b5`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisPairResidualMerkle.lean:41` theorem `merged_member_recovery` | `(iv : State) (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat) (hcons : ∀ q ∈ tr, q.2 = H q.1) (hQ : firstReads emptyTable tr ≤ Q) (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) …` | U |
| `AspisPairResidualMerkle.lean:78` theorem `merged_query_recovery` | `(iv : State) (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat) (hcons : ∀ q ∈ tr, q.2 = H q.1) (hQ : firstReads emptyTable tr ≤ Q) (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) …` | U |
| `AspisPairResidualMerkle.lean:105` theorem `no_second_opening` | `(iv : State) (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat) (hcons : ∀ q ∈ tr, q.2 = H q.1) (hQ : firstReads emptyTable tr ≤ Q) (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) …` | U |

### AspisPairResidualSupport

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: AspisPairResidualDensity. Source SHA-256: `6c07c0ed1d30291158ce22d88713e7751fad4f4cac00eccb38cd1699c8ed3aa4`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisPairResidualSupport.lean:22` abbrev `E` | `` | U |
| `AspisPairResidualSupport.lean:28` theorem `large_support` | `(P : Prefix) (m31 : Message) (xs : List Nat) (s31 : State) (v : E) (d : MatchingSupport.Data E) (q : Fin 22 → Fin 262144) (hround : P.round = 31) (hv31 : LiteralTranscript.valid 31 m31) (hdata : LiteralMatchingData.atQue…` | U |

### AspisPayoutModel

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: (none). Source SHA-256: `54f0fed9f1faf2a7ea38412842050416c6b7fac15af51d8ee3e84e7eb121180f`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisPayoutModel.lean:41` structure `TokenAccount` | `(K : Type)` | U |
| `AspisPayoutModel.lean:48` abbrev `World` | `(K : Type)` | U |
| `AspisPayoutModel.lean:51` structure `Request` | `(K : Type)` | U |
| `AspisPayoutModel.lean:61` structure `Statement` | `(K : Type)` | U |
| `AspisPayoutModel.lean:69` structure `PoolIds` | `(K : Type)` | U |
| `AspisPayoutModel.lean:77` structure `Keys` | `(K : Type)` | U |
| `AspisPayoutModel.lean:83` structure `Plan` | `(K : Type)` | U |
| `AspisPayoutModel.lean:90` def `plan` | `(ids : PoolIds K) (r : Request K) (keys : Keys K) (w0 : World K) : Option (Plan K)` | U |
| `AspisPayoutModel.lean:104` def `DeltaOk` | `(p : Plan K) (view : World K) : Prop` | U |
| `AspisPayoutModel.lean:113` def `step` | `(ids : PoolIds K) (r : Request K) (keys : Keys K) (w0 : World K) (callee : World K → World K) (read : World K → World K) : Option (World K)` | U |
| `AspisPayoutModel.lean:122` def `RowA` | `(keys : Keys K) (callee : World K → World K) (read : World K → World K) (w0 : World K) : Prop` | U |
| `AspisPayoutModel.lean:130` def `RowB` | `(keys : Keys K) (callee : World K → World K) (w0 : World K) : Prop` | U |
| `AspisPayoutModel.lean:134` structure `Paid` | `(ids : PoolIds K) (r : Request K) (keys : Keys K) (w0 w1 : World K) : Prop` | U |
| `AspisPayoutModel.lean:147` theorem `step_paid` | `(ids : PoolIds K) (r : Request K) (keys : Keys K) (w0 w1 : World K) (callee : World K → World K) (read : World K → World K) (rowA : RowA keys callee read w0) (rowB : RowB keys callee w0) (ok : step ids r keys w0 callee r…` | U |
| `AspisPayoutModel.lean:245` theorem `payout_bound` | `(ids : PoolIds K) (encode : Request K → Option B) (decode : B → Option (Request K)) (stmtOf : Request K → Statement K) (accepted : Statement K → Prop) (r : Request K) (keys : Keys K) (w0 w1 : World K) (callee : World K →…` | U |
| `AspisPayoutModel.lean:278` theorem `wrong_destination_rejected` | `(ids : PoolIds K) (r : Request K) (keys : Keys K) (w0 : World K) (callee : World K → World K) (read : World K → World K) (h : keys.dest ≠ r.destination) : step ids r keys w0 callee read = none` | U |
| `AspisPayoutModel.lean:287` theorem `zero_amount_rejected` | `(ids : PoolIds K) (r : Request K) (keys : Keys K) (w0 : World K) (callee : World K → World K) (read : World K → World K) (h : r.amount = 0) : step ids r keys w0 callee read = none` | U |
| `AspisPayoutModel.lean:295` theorem `same_account_rejected` | `(ids : PoolIds K) (r : Request K) (keys : Keys K) (w0 w1 : World K) (callee : World K → World K) (read : World K → World K) (rowA : RowA keys callee read w0) (rowB : RowB keys callee w0) (h : keys.vault = keys.dest) : st…` | U |
| `AspisPayoutModel.lean:303` theorem `authority_change_rejected` | `(ids : PoolIds K) (r : Request K) (keys : Keys K) (w0 w1 : World K) (callee : World K → World K) (read : World K → World K) (rowA : RowA keys callee read w0) (v1 : TokenAccount K) (hv1 : callee w0 keys.vault = some v1) (…` | U |
| `AspisPayoutModel.lean:342` theorem `to` | `it. It is a satisfiability check of the hypotheses, not evidence about the deployed programs. -/ namespace Witness def ids : PoolIds Nat` | U |
| `AspisPayoutModel.lean:346` def `ids` | `: PoolIds Nat` | U |
| `AspisPayoutModel.lean:347` def `r` | `: Request Nat` | U |
| `AspisPayoutModel.lean:348` def `keys` | `: Keys Nat` | U |
| `AspisPayoutModel.lean:349` def `w0` | `: World Nat` | U |
| `AspisPayoutModel.lean:352` def `callee` | `(w : World Nat) : World Nat` | U |
| `AspisPayoutModel.lean:354` def `stmtOf` | `(q : Request Nat) : Statement Nat` | U |
| `AspisPayoutModel.lean:356` def `accepted` | `(s : Statement Nat) : Prop` | U |
| `AspisPayoutModel.lean:358` theorem `rowA` | `: RowA keys callee id w0` | U |
| `AspisPayoutModel.lean:360` theorem `rowB` | `: RowB keys callee w0` | U |
| `AspisPayoutModel.lean:366` theorem `p1` | `: ∀ (q b : Request Nat), (some q : Option (Request Nat)) = some b → some b = some q` | U |
| `AspisPayoutModel.lean:369` theorem `e1` | `: ∀ q : Request Nat, (stmtOf q).pool = q.pool ∧ (stmtOf q).deployment = q.deployment ∧ (stmtOf q).destination = (if q.withdrawal then some q.destination else none) ∧ (stmtOf q).amount = q.amount` | U |
| `AspisPayoutModel.lean:373` theorem `e1d` | `: ∀ s : Statement Nat, accepted s → s.deployment = ids.deploymentOf s.pool` | U |
| `AspisPayoutModel.lean:376` theorem `p3` | `: ∃ (b q' : Request Nat), (some r : Option (Request Nat)) = some b ∧ (some b : Option (Request Nat)) = some q' ∧ accepted (stmtOf q')` | U |
| `AspisPayoutModel.lean:380` theorem `p2` | `: step ids r keys w0 callee id = some (callee w0)` | U |
| `AspisPayoutModel.lean:384` theorem `instance_paid` | `: ∃ s : Statement Nat, accepted s ∧ s.destination = some keys.dest ∧ keys.vault = ids.vaultOf s.pool ∧ s.deployment = ids.deploymentOf s.pool ∧ Paid ids r keys w0 (callee w0) ∧ s.amount = r.amount` | U |
| `AspisPayoutModel.lean:394` theorem `first_e1_form_unsatisfiable` | `: ¬ ∀ q : Request Nat, q.deployment = ids.deploymentOf q.pool` | U |

### AspisRec40FinalMeasure

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisFailureBoundModel. Source SHA-256: `2ad77f9de296768ec7d8733b1f397bff63b8e39b7d7ccabb7f88337dc4438ee7`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|

### AspisRec40Measure

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: (none). Source SHA-256: `8bead73c7c8e93a55450f454a2a8b5c9a3a0846d08eeb62bfe06acb201a6ad42`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `AspisRec40Measure.lean:10` def `rootGroups` | `: List (String × List Name)` | U |

### AspisRec40Measure2

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisRec40HitMass. Source SHA-256: `8db994db8a12f282fb8bc4cdd383724c69a91f80b98bd7108d761d4931328dc2`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|

### AspisRec40Measure3

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisRec40CallBudget. Source SHA-256: `aeb94a432ff6d0fcb4a830c73667cc8e5d67ce24d98dbf3366b9bf9a8ea1f981`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|

### AspisRec40Measure4

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: (none). Source SHA-256: `e96b463369592e7d8414da6e47f26d7f9f4482b3c5c28964d1ae7c75c6b208cb`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|

### AspisRec40Measure5

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: (none). Source SHA-256: `862f3cea9546156e52d1e324b7f62e312ad70c03c528d89c38e2434535bc8721`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|

### AspisRec40Measure6

Transitive consumer of row33 execution/checks; retain written contract under NEW definitions and reprove affected joins; no independent numeric change.

Local imports: AspisRec40CleanJoin. Source SHA-256: `8738c9f8211477e9d00d1a7176c2a5678888ff68be58c8c0cd2301440d281fc7`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|

### TwoFamilyResidualBatch

No local import path from changed model execution/checks; no row33 ownership change to this statement.

Local imports: (none). Source SHA-256: `921e7ed00ad1f2a4993c63a4d15256220c6ae63275980e20e0a68d7db37643aa`.

| File:line / declaration | Current statement excerpt (row-33 meaning inherits module role) | Disposition |
|---|---|---|
| `TwoFamilyResidualBatch.lean:40` theorem `subfield_roots_card_le_natDegree` | `(iota : K →+* E) (p : E[X]) (hp : p ≠ 0) : (Finset.univ.filter (fun t : K => p.eval (iota t) = 0)).card ≤ p.natDegree` | U |
| `TwoFamilyResidualBatch.lean:60` def `residualPolynomial` | `(r : Fin 22 → E) : E[X]` | U |
| `TwoFamilyResidualBatch.lean:63` theorem `residualPolynomial_coeff` | `(r : Fin 22 → E) (i : Fin 22) : (residualPolynomial r).coeff i.val = r i` | U |
| `TwoFamilyResidualBatch.lean:81` theorem `residualPolynomial_eq_zero_iff` | `(r : Fin 22 → E) : residualPolynomial r = 0 ↔ ∀ i, r i = 0` | U |
| `TwoFamilyResidualBatch.lean:91` theorem `residualPolynomial_natDegree_le` | `(r : Fin 22 → E) : (residualPolynomial r).natDegree ≤ 21` | U |
| `TwoFamilyResidualBatch.lean:107` theorem `eval_residualPolynomial` | `(iota : K →+* E) (rho : K) (r : Fin 22 → E) : (residualPolynomial r).eval (iota rho) = ∑ i : Fin 22, (iota rho) ^ i.val * r i` | U |
| `TwoFamilyResidualBatch.lean:116` def `rootsIn` | `(iota : K →+* E) (r : Fin 22 → E) : Finset K` | U |
| `TwoFamilyResidualBatch.lean:122` def `bad2` | `(iota : K →+* E) (r0 r1 : Fin 22 → E) : Finset K` | U |
| `TwoFamilyResidualBatch.lean:129` theorem `bad2_card_le_21` | `(iota : K →+* E) (r0 r1 : Fin 22 → E) : (bad2 iota r0 r1).card ≤ 21` | U |
| `TwoFamilyResidualBatch.lean:149` theorem `all_zero_of_both_evals_zero_outside_bad2` | `(iota : K →+* E) (rho : K) (r0 r1 : Fin 22 → E) (hrho : rho ∉ bad2 iota r0 r1) (h0 : ∑ i : Fin 22, (iota rho) ^ i.val * r0 i = 0) (h1 : ∑ i : Fin 22, (iota rho) ^ i.val * r1 i = 0) : (∀ i, r0 i = 0) ∧ (∀ i, r1 i = 0)` | U |

## Appendix B. Complete before contracts and after interpretation

Status: target not yet established.

The following source theorem headers preserve complete binders, premises and conclusions. For **each** header, BEFORE is the text in OLD. AFTER is exactly the same header in NEW under section 4’s simultaneous semantic substitution, except for the explicitly indexed exceptions in section 4 (index restrictions, effective messages and submitted late ranges). A header flagged U is literally unchanged and reused. Other headers are different expanded execution/checks theorems even when the printed text is identical. This convention is part of the before/after specification; it is not a claim that changing a namespace proves a theorem. Generic mathematical headers in changed modules are included to expose retained hypotheses. Newly proposed execution counterparts of generic FinalRun/Follow/Context statements use their complete old hypotheses and effective-proof specialization as specified in section 4.

### AspisAcceptanceLink theorem contracts

`AspisAcceptanceLink.lean:167`, `hit_exists_index` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem hit_exists_index {X M C : Type} (bd : FS.Prefix X M C → M → C → Prop) (x : X) :
    ∀ (rs prev : List (M × C)), GenericNoHit.hitFrom bd x prev rs →
      ∃ i, ∃ hi : i < rs.length, bd ⟨x, prev ++ rs.take i⟩ (rs[i]'hi).1 (rs[i]'hi).2
  | [], _, h => absurd h (by simp [GenericNoHit.hitFrom])
  | (m, c) :: rest, prev, h => by
    simp only [GenericNoHit.hitFrom] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    · obtain ⟨i, hi, hb⟩
```

`AspisAcceptanceLink.lean:179`, `getElem?_take_lt` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem getElem?_take_lt (rs : Rounds) (n i : ℕ) (h : i < n) :
    (rs.take n)[i]? = rs[i]?
```

`AspisAcceptanceLink.lean:183`, `getElem_of_getElem?` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem getElem_of_getElem? (rs : Rounds) (i : ℕ) (hi : i < rs.length) {x}
    (h : rs[i]? = some x) : rs[i]'hi = x
```

`AspisAcceptanceLink.lean:187`, `round_take` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem round_take (pub : LiteralTranscript.Public) (rs : Rounds) (n : ℕ) (h : n ≤ rs.length) :
    (⟨pub, rs.take n⟩ : LiteralTranscript.Prefix).round = n
```

`AspisAcceptanceLink.lean:196`, `matching32` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem matching32 (c : AspisChecks decodePair pub rs) :
    LiteralMatchingData.read (rs.take 32) = some c.data
```

`AspisAcceptanceLink.lean:209`, `queries32` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem queries32 (c : AspisChecks decodePair pub rs) :
    LiteralQueryRead.queriesAt (rs.take 32) 31 = some c.queries
```

`AspisAcceptanceLink.lean:218`, `read32` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem read32 (c : AspisChecks decodePair pub rs) :
    LiteralRhoDensity.read ⟨pub, rs.take 32⟩ = some (c.data, c.queries)
```

`AspisAcceptanceLink.lean:242`, `rs32` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem rs32 (c : AspisChecks decodePair pub rs) :
    rs[32]? = some (c.m32, (TranscriptView.Value.ordinary c.rho, c.state32))
```

`AspisAcceptanceLink.lean:247`, `valueAt32` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem valueAt32 (c : AspisChecks decodePair pub rs) (n : ℕ) (hn : 32 < n) :
    valueAt (rs.take n) 32 = some c.rho
```

`AspisAcceptanceLink.lean:251`, `valueAt33` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem valueAt33 (c : AspisChecks decodePair pub rs) (n : ℕ) (hn : 33 < n) :
    valueAt (rs.take n) 33 = some c.lamV
```

`AspisAcceptanceLink.lean:255`, `pair33` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem pair33 (c : AspisChecks decodePair pub rs) (n : ℕ) (hn : 33 < n) :
    ((rs.take n)[33]?).bind (fun mc => decodePair mc.1) = some (c.claimS, c.rhs2)
```

`AspisAcceptanceLink.lean:259`, `roundsAt_take` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem roundsAt_take (c : AspisChecks decodePair pub rs) :
    ∀ b, b ≤ 6 → ∀ n, 34 + b ≤ n →
      roundsAt decodePair (rs.take n) b = some (c.rounds.take b)
  | 0, _, _, _ => by simp [roundsAt]
  | b + 1, hb, n, hn => by
    obtain ⟨mb, vb, sb, hentry, hdec, hfst⟩
```

`AspisAcceptanceLink.lean:285`, `bad_lt32` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem bad_lt32 (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (ch : LiteralTranscript.Challenge) (h : P.round < 32) :
    bad decodePair P m ch ↔ LiteralClassifier.bad P m ch
```

`AspisAcceptanceLink.lean:291`, `bad_eq32` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem bad_eq32 (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (ch : LiteralTranscript.Challenge) (h : P.round = 32) :
    bad decodePair P m ch ↔ LiteralOrdinaryDensity.event P m (AspisPairResidual.Row32.bad P) ch
```

`AspisAcceptanceLink.lean:297`, `bad_ge33` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem bad_ge33 (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (ch : LiteralTranscript.Challenge) (h : 33 ≤ P.round) :
    bad decodePair P m ch ↔ finalBad decodePair P m ch
```

`AspisAcceptanceLink.lean:304`, `not_pair32` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem not_pair32 (c : AspisChecks decodePair pub rs)
    (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) :
    SelectedChallengeMap.rhoOf c.rho ∉
      AspisPairResidual.pairBad LiteralOpeningView.eK c.data c.queries
```

`AspisAcceptanceLink.lean:324`, `not_lam33` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem not_lam33 (c : AspisChecks decodePair pub rs)
    (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) :
    SelectedChallengeMap.rhoOf c.lamV ∉ lamBadSet LiteralOpeningView.eK c.data c.queries
      (SelectedChallengeMap.rhoOf c.rho) c.claimS c.rhs2
```

`AspisAcceptanceLink.lean:358`, `not_rounds` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem not_rounds (c : AspisChecks decodePair pub rs)
    (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) :
    ∀ b (hb : b < c.rounds.length),
      (c.rounds[b]'hb).1 ∉ roundBadSet LiteralOpeningView.eK c.data c.queries
        (SelectedChallengeMap.rhoOf c.rho) (SelectedChallengeMap.rhoOf c.lamV) c.claimS c.rhs2 b
        (c.rounds.take b) (c.rounds[b]'hb).2.1 (c.rounds[b]'hb).2.2
```

`AspisAcceptanceLink.lean:405`, `r1_noHit33` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem r1_noHit33 (c : AspisChecks decodePair pub rs)
    (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs)
    (hres : ∀ i, QueryResidualBridge.residuals c.data c.queries i = 0) :
    ¬ GenericNoHit.hitFrom LiteralClassifier.bad pub [] (rs.take 33)
```

`AspisAcceptanceLink.lean:434`, `accepted_of` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted_of (c : AspisChecks decodePair pub rs)
    (hdot : AspisR1.RoundPairing.dot c.data.f (relW c.data) = c.claimS) :
    MatchingSupport.AcceptedPairing c.data
```

`AspisAcceptanceLink.lean:440`, `pairing_of` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem pairing_of (c : AspisChecks decodePair pub rs)
    (hdot : AspisR1.RoundPairing.dot c.data.f (relW c.data) = c.claimS) :
    LiteralPairingChecks.checks (rs.take 33)
```

`AspisAcceptanceLink.lean:446`, `batch_of` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem batch_of (c : AspisChecks decodePair pub rs)
    (hres : ∀ i, QueryResidualBridge.residuals c.data c.queries i = 0) :
    ∑ j : Fin 22,
      (LiteralOpeningView.eK (SelectedChallengeMap.rhoOf c.rho)) ^ j.val *
        QueryResidualBridge.residuals c.data c.queries j = 0
```

`AspisAcceptanceLink.lean:457`, `checks_of` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem checks_of (c : AspisChecks decodePair pub rs)
    (hdot : AspisR1.RoundPairing.dot c.data.f (relW c.data) = c.claimS)
    (hmatch : ∀ i, MatchingSupport.match0 c.data (c.queries i))
    (hres : ∀ i, QueryResidualBridge.residuals c.data c.queries i = 0) :
    Nonempty (LiteralAcceptanceTerminal.Checks pub (rs.take 33))
```

`AspisAcceptanceLink.lean:475`, `aspis_checks_noHit_r1_checks` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem aspis_checks_noHit_r1_checks (decodePair : Codec) (pub : LiteralTranscript.Public)
    (rs : Rounds) (c : AspisChecks decodePair pub rs)
    (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) :
    Nonempty (LiteralAcceptanceTerminal.Checks pub (rs.take 33)) ∧
      ¬ GenericNoHit.hitFrom LiteralClassifier.bad pub [] (rs.take 33)
```

`AspisAcceptanceLink.lean:493`, `aspis_relation_of_checks` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem aspis_relation_of_checks (decodePair : Codec) (decoder : LiteralByteProtocol.Decoder)
    (H : LiteralByteProtocol.Address → LiteralByteProtocol.State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (rs : Rounds)
    (hprefix : rs.take 33 =
      ((LiteralByteProtocol.protocol decoder).transcript H pub pf 33).rounds)
    (c : AspisChecks decodePair pub rs)
    (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub [] rs) :
    ∃ w, LiteralProtocol.relation pub w
```

### AspisRows40Protocol theorem contracts

`AspisRows40Protocol.lean:37`, `hD` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem hD : 5 ≤ p.D
```

`AspisRows40Protocol.lean:52`, `samp_r1` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem samp_r1 (i : Nat) (_hi : i < 33) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) : samp i P m = LiteralTranscript.samp i P m
```

`AspisRows40Protocol.lean:55`, `byteSamp_r1` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem byteSamp_r1 (i : Nat) (_hi : i < 33) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) : byteSamp i P m = LiteralByteSampler.samp i P m
```

`AspisRows40Protocol.lean:60`, `row_final` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem row_final (i : Nat) (hlo : 33 ≤ i) (hhi : i < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L)
    (m : SelectedTranscriptParams.Message) :
    UnifiedSampler.samp p hD i P (.payload m) =
      DuplexSamplers.plain p (UnifiedSampler.absorb p i P m) i TranscriptView.liftChallenge
```

`AspisRows40Protocol.lean:69`, `final_eval` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem final_eval (i : Nat) (hlo : 33 ≤ i) (hhi : i < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L)
    (m : SelectedTranscriptParams.Message) (H : Addr L → State) :
    let a := UnifiedSampler.absorb p i P m
    eval H (UnifiedSampler.samp p hD i P (.payload m)).toProgram =
      ([(a, H a), (squeezeA p (H a), H (squeezeA p (H a))),
        (advanceA p (H a), H (advanceA p (H a)))],
        (TranscriptView.Value.ordinary (R0P.SemSource.semChal (H (squeezeA p (H a)))),
          H (advanceA p (H a))))
```

`AspisRows40Protocol.lean:89`, `absorb_bytes` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem absorb_bytes (i : Nat) (hi : i < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L)
    (m : SelectedTranscriptParams.Message) :
    (UnifiedSampler.absorb p i P m).toBytes =
      bytes (UnifiedSampler.stateOf p P) ++ [0, ⟨160 + i, by omega⟩] ++ m.val
```

`AspisRows40Protocol.lean:99`, `squeeze_bytes` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem squeeze_bytes (s : State) : (squeezeA p s).toBytes = bytes s ++ [1]
```

`AspisRows40Protocol.lean:102`, `advance_bytes` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem advance_bytes (s : State) : (advanceA p s).toBytes = bytes s ++ [2]
```

`AspisRows40Protocol.lean:110`, `u32le_length` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem u32le_length (x : Nat) : (u32le x).length = 4
```

`AspisRows40Protocol.lean:116`, `wideBytes_length` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem wideBytes_length (limbs : List Nat) : (wideBytes limbs).length = 4 * limbs.length
```

`AspisRows40Protocol.lean:136`, `pair_length` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem pair_length (x y : List Nat) (hx : x.length = 8) (hy : y.length = 8) :
    (wideBytes x ++ wideBytes y).length = 64
```

`AspisRows40Protocol.lean:146`, `length64` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem length64 : PublicInitFrame.lengthBytes 64 = [64, 0, 0, 0]
```

`AspisRows40Protocol.lean:150`, `final_absorb_bytes` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem final_absorb_bytes (i : Nat) (hi : i < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L)
    (payload : Bytes) (h : payload.length = 64) :
    (UnifiedSampler.absorb p i P (finalMessage payload h)).toBytes =
      bytes (UnifiedSampler.stateOf p P) ++ [0, ⟨160 + i, by omega⟩] ++
        [64, 0, 0, 0] ++ payload
```

`AspisRows40Protocol.lean:175`, `protocol_r` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem protocol_r (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) :
    (protocol D E).r = 40
```

`AspisRows40Protocol.lean:178`, `protocol_samp` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem protocol_samp (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) :
    (protocol D E).samp = (LiteralByteProtocol.protocol D E).samp
```

`AspisRows40Protocol.lean:181`, `protocol_msg` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem protocol_msg (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) :
    (protocol D E).msg = (LiteralByteProtocol.protocol D E).msg
```

`AspisRows40Protocol.lean:184`, `protocol_decode` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem protocol_decode (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) :
    (protocol D E).decode = (LiteralByteProtocol.protocol D E).decode
```

`AspisRows40Protocol.lean:187`, `protocol_extract` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem protocol_extract (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) :
    (protocol D E).extract = (LiteralByteProtocol.protocol D E).extract
```

`AspisRows40Protocol.lean:191`, `transcript_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transcript_eq (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n : Nat) :
    (protocol D E).transcript H pub pf n = (LiteralByteProtocol.protocol D E).transcript H pub pf n
```

`AspisRows40Protocol.lean:207`, `chain_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem chain_eq (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (i : Nat) :
    (protocol D E).chain H pub pf i = (LiteralByteProtocol.protocol D E).chain H pub pf i
```

`AspisRows40Protocol.lean:239`, `final_ne31` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem final_ne31 (i : Nat) (hlo : 33 ≤ i) : i ≠ 31
```

`AspisRows40Protocol.lean:241`, `final_messageValid` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem final_messageValid (i : Nat) (hlo : 33 ≤ i) (m : SelectedTranscriptParams.Message) :
    UnifiedSampler.messageValid i (.payload m)
```

`AspisRows40Protocol.lean:246`, `final_sigma_rho` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem final_sigma_rho (i : Nat) (hlo : 32 ≤ i) (s : State) :
    SelectedChallengeMap.rhoOf (p.σ i s) = R0P.SemSource.qm31Sample s
```

`AspisRows40Protocol.lean:259`, `payloadOf_final` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem payloadOf_final (payload : Bytes) (h : payload.length = 64) :
    payloadOf (.payload (finalMessage payload h)) = some payload
```

### AspisRows40Literal theorem contracts

`AspisRows40Literal.lean:31`, `valid40_r1` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem valid40_r1 (n : Nat) (hn : n < 33) (m : LiteralTranscript.Message) :
    valid40 n m ↔ LiteralTranscript.valid n m
```

`AspisRows40Literal.lean:35`, `valid40_final` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem valid40_final (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) (payload : Bytes)
    (h : payload.length = 64) :
    valid40 n (.payload (Protocol.finalMessage payload h))
```

`AspisRows40Literal.lean:44`, `valid40_final_payload` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem valid40_final_payload (n : Nat) (hlo : 33 ≤ n) (m : LiteralTranscript.Message)
    (h : valid40 n m) : ∃ b pl, m = .payload b ∧ Protocol.payloadOf (.payload b) = some pl
```

`AspisRows40Literal.lean:52`, `enrich_final` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem enrich_final (w : CanonicalCutEnrichedTranscript.Words) (n : Nat) (hlo : 33 ≤ n)
    (b : LiteralTranscript.BytesMessage) :
    LiteralDecoderEnrichment.message w n (.payload b) = .payload b
```

`AspisRows40Literal.lean:58`, `erase_payload` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem erase_payload (b : LiteralTranscript.BytesMessage) :
    LiteralTranscript.erase (.payload b) = .payload b
```

`AspisRows40Literal.lean:66`, `transcript_statement` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transcript_statement (pr : FS2.Protocol X M C W Pf I A) (H : I → A) (x : X) (π : Pf)
    (n : Nat) : (pr.transcript H x π n).statement = x
```

`AspisRows40Literal.lean:72`, `transcript_length` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transcript_length (pr : FS2.Protocol X M C W Pf I A) (H : I → A) (x : X) (π : Pf)
    (n : Nat) : (pr.transcript H x π n).rounds.length = n
```

`AspisRows40Literal.lean:81`, `transcript_take` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transcript_take (pr : FS2.Protocol X M C W Pf I A) (H : I → A) (x : X) (π : Pf)
    (k : Nat) : ∀ n, k ≤ n → (pr.transcript H x π n).rounds.take k = (pr.transcript H x π k).rounds
```

`AspisRows40Literal.lean:102`, `transcript_take33` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transcript_take33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n : Nat) (hn : 33 ≤ n) :
    ((Protocol.protocol D E).transcript H pub pf n).statement =
        ((LiteralByteProtocol.protocol D E).transcript H pub pf 33).statement ∧
      ((Protocol.protocol D E).transcript H pub pf n).rounds.take 33 =
        ((LiteralByteProtocol.protocol D E).transcript H pub pf 33).rounds
```

`AspisRows40Literal.lean:115`, `valid40_take33` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem valid40_take33 (pf : LiteralByteProtocol.Proof) (h : ∀ i < 40, valid40 i (pf i)) :
    ∀ i < 33, LiteralTranscript.valid i (pf i)
```

### AspisAcceptanceLinkR40 theorem contracts

`AspisAcceptanceLinkR40.lean:20`, `aspis_relation` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem aspis_relation (decodePair : Codec) (decoder : LiteralByteProtocol.Decoder)
    (H : LiteralByteProtocol.Address → LiteralByteProtocol.State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (c : AspisChecks decodePair pub
      ((AspisRows40.Protocol.protocol decoder).transcript H pub pf 40).rounds)
    (hno : ¬ GenericNoHit.hitFrom (bad decodePair) pub []
      ((AspisRows40.Protocol.protocol decoder).transcript H pub pf 40).rounds) :
    ∃ w, LiteralProtocol.relation pub w
```

### AspisRows40Starts theorem contracts

`AspisRows40Starts.lean:46`, `parseAbsorb_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem parseAbsorb_eq (a : Addr L) : parseAbsorb a = parseBytes a.toBytes
```

`AspisRows40Starts.lean:54`, `finalRow_sound` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem finalRow_sound (a : Bytes) (n : Nat) (h : finalRow a = some n) :
    ∃ s label data, parseBytes a = some (s, label, data) ∧
      UnifiedLabels.row label = n ∧ 33 ≤ n ∧ n < 40
```

`AspisRows40Starts.lean:70`, `finalRow_absorb` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem finalRow_absorb (s : State) (n : Nat) (hn : n < 40) (data : Bytes) (hd : data.length ≤ p.D) :
    finalRow (absorbA p s (p.lbl n) data hd).toBytes =
      if 33 ≤ n then some n else none
```

`AspisRows40Starts.lean:81`, `finalRow_short` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem finalRow_short (a : Bytes) (h : a.length < 34) : finalRow a = none
```

`AspisRows40Starts.lean:87`, `dec_none_of_finalRow` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem dec_none_of_finalRow (a : Bytes) (T : Table Bytes State) (n : Nat)
    (h : finalRow a = some n) : dec a T = none
```

`AspisRows40Starts.lean:119`, `decAspis_of_r1` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decAspis_of_r1 (fin : Nat → BDec) (a : Bytes) (T : Table Bytes State)
    (h : dec a T ≠ none) : decAspis fin a T = dec a T
```

`AspisRows40Starts.lean:126`, `decAspis_final` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decAspis_final (fin : Nat → BDec) (a : Bytes) (T : Table Bytes State) (n : Nat)
    (h : finalRow a = some n) : decAspis fin a T = fin n a T
```

`AspisRows40Starts.lean:132`, `decAspis_none` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decAspis_none (fin : Nat → BDec) (a : Bytes) (T : Table Bytes State)
    (hd : dec a T = none) (hf : finalRow a = none) : decAspis fin a T = none
```

`AspisRows40Starts.lean:138`, `aspis_squeeze` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem aspis_squeeze (fin : Nat → BDec) (s : State) (T : Table Bytes State) :
    decAspis fin (squeezeA p s).toBytes T = none
```

`AspisRows40Starts.lean:143`, `aspis_advance` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem aspis_advance (fin : Nat → BDec) (s : State) (T : Table Bytes State) :
    decAspis fin (advanceA p s).toBytes T = none
```

`AspisRows40Starts.lean:148`, `aspis_row_zero` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem aspis_row_zero (fin : Nat → BDec) (s : State) (T : Table Bytes State) :
    decAspis fin (PublicInitFrame.row0 p (by norm_num [p, SelectedTranscriptParams.params,
      SelectedTranscriptParams.D]) s).toBytes T = none
```

`AspisRows40Starts.lean:160`, `query_tail_zero` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem query_tail_zero {C : Type} (fin : Nat → BDec) (H : Addr L → State)
    (out : List State → List State → C) (n : Nat) (s : State)
    (bs xs : List State) (T : Table Bytes State) :
    decoderFirstReads (decAspis fin) T
      (raw (eval H (QuerySampler.chain p out n s bs xs).toProgram).1) = 0
```

`AspisRows40Starts.lean:174`, `sampler_starts` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem sampler_starts (fin : Nat → BDec) (H : Addr L → State) (n : Nat)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L)
    (m : TranscriptView.Message SelectedTranscriptParams.Message)
    (T : Table Bytes State) :
    decoderFirstReads (decAspis fin) T (raw (eval H (UnifiedSampler.samp p
      (by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]) n P m).toProgram).1)
      ≤ 1 + if n = 26 then 1 else 0
```

`AspisRows40Starts.lean:222`, `final_row_weight` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem final_row_weight (fin : Nat → BDec) (wt : Bytes → Table Bytes State → ℚ)
    (H : Addr L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L)
    (msg : SelectedTranscriptParams.Message) (T : Table Bytes State) :
    let a := (UnifiedSampler.absorb p n P msg).toBytes
    decoderFirstWeight (decAspis fin) wt T (raw (eval H (UnifiedSampler.samp p
      (by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D])
        n P (.payload msg)).toProgram).1) =
      (if T a = none ∧ fin n a T ≠ none then wt a T else 0)
```

`AspisRows40Starts.lean:244`, `final_row_starts` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem final_row_starts (fin : Nat → BDec)
    (H : Addr L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L)
    (msg : SelectedTranscriptParams.Message) (T : Table Bytes State) :
    let a := (UnifiedSampler.absorb p n P msg).toBytes
    decoderFirstReads (decAspis fin) T (raw (eval H (UnifiedSampler.samp p
      (by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D])
        n P (.payload msg)).toProgram).1) =
      (if T a = none ∧ fin n a T ≠ none then 1 else 0)
```

`AspisRows40Starts.lean:272`, `row_starts` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem row_starts (fin : Nat → BDec) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (n : Nat) (T : Table Bytes State) :
    decoderFirstReads (decAspis fin) T
      (eval H ((Protocol.protocol D).chain H pub pf n).toProgram).1 ≤
        1 + if n = 26 then 1 else 0
```

`AspisRows40Starts.lean:283`, `rows_bound` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem rows_bound (fin : Nat → BDec) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (ns : List Nat) (hn : ns.Nodup) (T : Table Bytes State) :
    decoderFirstReads (decAspis fin) T
      (ns.map (fun n => (eval H ((Protocol.protocol D).chain H pub pf n).toProgram).1)).flatten ≤
        ns.length + if 26 ∈ ns then 1 else 0
```

`AspisRows40Starts.lean:308`, `verifier_starts` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_starts (fin : Nat → BDec) (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : RawCutProverCompiler.Proof) (T : Table Bytes State) :
    decoderFirstReads (decAspis fin) T (eval H (verifier D d pub pf)).1 ≤ 41
```

### AspisRows40FinalStarts theorem contracts

`AspisRows40FinalStarts.lean:32`, `verifier_starts` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_starts (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : RawCutProverCompiler.Proof) (T : Table Bytes State) :
    decoderFirstReads decFinal T (eval H (Starts.verifier D d pub pf)).1 ≤ 41
```

`AspisRows40FinalStarts.lean:39`, `final_row_starts` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem final_row_starts (H : Addr BinHonestStartFrames.L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E BinHonestStartFrames.L)
    (msg : SelectedTranscriptParams.Message) (T : Table Bytes State) :
    let a := (UnifiedSampler.absorb BinHonestStartFrames.p n P msg).toBytes
    decoderFirstReads decFinal T (raw (eval H (UnifiedSampler.samp BinHonestStartFrames.p
      (by norm_num [BinHonestStartFrames.p, SelectedTranscriptParams.params, SelectedTranscriptParams.D])
        n P (.payload msg)).toProgram).1) =
      (if T a = none ∧ FinalByte.fin n a T ≠ none then 1 else 0) :=
  Starts.final_row_starts FinalByte.fin H n hlo hhi P msg T

theorem final_row_one (H : Addr BinHonestStartFrames.L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E BinHonestStartFrames.L)
    (msg : SelectedTranscriptParams.Message) (T : Table Bytes State)
    (hfresh : T (UnifiedSampler.absorb BinHonestStartFrames.p n P msg).toBytes = none)
    (hok : FinalByte.fin n (UnifiedSampler.absorb BinHonestStartFrames.p n P msg).toBytes T ≠ none) :
    decoderFirstReads decFinal T (raw (eval H (UnifiedSampler.samp BinHonestStartFrames.p
      (by norm_num [BinHonestStartFrames.p, SelectedTranscriptParams.params, SelectedTranscriptParams.D])
        n P (.payload msg)).toProgram).1) = 1
```

`AspisRows40FinalStarts.lean:49`, `final_row_one` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem final_row_one (H : Addr BinHonestStartFrames.L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E BinHonestStartFrames.L)
    (msg : SelectedTranscriptParams.Message) (T : Table Bytes State)
    (hfresh : T (UnifiedSampler.absorb BinHonestStartFrames.p n P msg).toBytes = none)
    (hok : FinalByte.fin n (UnifiedSampler.absorb BinHonestStartFrames.p n P msg).toBytes T ≠ none) :
    decoderFirstReads decFinal T (raw (eval H (UnifiedSampler.samp BinHonestStartFrames.p
      (by norm_num [BinHonestStartFrames.p, SelectedTranscriptParams.params, SelectedTranscriptParams.D])
        n P (.payload msg)).toProgram).1) = 1
```

`AspisRows40FinalStarts.lean:60`, `final_row_one_of_parse` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem final_row_one_of_parse (H : Addr BinHonestStartFrames.L → State) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E BinHonestStartFrames.L)
    (msg : SelectedTranscriptParams.Message) (T : Table Bytes State)
    (pub : UnifiedSampler.Public BinHonestStartFrames.L)
    (ctx : Context.Context SelectedTranscriptParams.Message BinHonestStartFrames.L)
    (hfresh : T (UnifiedSampler.absorb BinHonestStartFrames.p n P msg).toBytes = none)
    (hs : FinalByte.select n (UnifiedSampler.absorb BinHonestStartFrames.p n P msg)
      (RawBoundedTrace.table BinHonestStartFrames.L T) = some pub)
    (hp : Context.parse BinHonestStartFrames.p pub.pubBytes pub.tag n (UnifiedSampler.absorb BinHonestStartFrames.p n P msg)
      (RawBoundedTrace.table BinHonestStartFrames.L T) = some ctx) :
    decoderFirstReads decFinal T (raw (eval H (UnifiedSampler.samp BinHonestStartFrames.p
      (by norm_num [BinHonestStartFrames.p, SelectedTranscriptParams.params, SelectedTranscriptParams.D])
        n P (.payload msg)).toProgram).1) = 1
```

`AspisRows40FinalStarts.lean:81`, `row33_one` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem row33_one (H : Addr BinHonestStartFrames.L → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E BinHonestStartFrames.L)
    (msg : SelectedTranscriptParams.Message) (T : Table Bytes State)
    (pub : UnifiedSampler.Public BinHonestStartFrames.L) (a32 : Addr BinHonestStartFrames.L) (xs : List State)
    (jc : JointContext.Context SelectedTranscriptParams.Message BinHonestStartFrames.L)
    (hfresh : T (UnifiedSampler.absorb BinHonestStartFrames.p 33 P msg).toBytes = none)
    (hseek : DuplexSeek.seek BinHonestStartFrames.p (RawBoundedTrace.table BinHonestStartFrames.L T) 2
      (UnifiedSampler.stateOf BinHonestStartFrames.p P) = some (a32, xs))
    (hjoint : JointContext.parse BinHonestStartFrames.p pub.pubBytes pub.tag 27 4 a32
      (RawBoundedTrace.table BinHonestStartFrames.L T) = some jc)
    (hlen : jc.records.length = 31)
    (hsel : FullPublicSelection.select BinHonestStartFrames.p a32 (RawBoundedTrace.table BinHonestStartFrames.L T) = some pub) :
    decoderFirstReads decFinal T (raw (eval H (UnifiedSampler.samp BinHonestStartFrames.p
      (by norm_num [BinHonestStartFrames.p, SelectedTranscriptParams.params, SelectedTranscriptParams.D])
        33 P (.payload msg)).toProgram).1) = 1
```

### AspisRec40Compiler theorem contracts

`AspisRec40Compiler.lean:29`, `eval_compiled` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem eval_compiled (decoder : LiteralByteProtocol.Decoder)
    (d : ErasedPrefix → ErasedMessage → Bool)
    (buildWords : RunView → Words) (P : Prover) (H : Bytes → State) :
    eval H (compiled decoder d buildWords P) =
      let v := eval H (experiment P (AspisRows40.Starts.verifier decoder d))
      (v.1, (v.2.1.1, RawCutTranscriptRun.proof (buildWords v) v.2.1.2))
```

### AspisRec40ChargePrefix theorem contracts

`AspisRec40ChargePrefix.lean:53`, `charged_eval` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem charged_eval (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    eval H (charged D P) =
      ((eval H (base D P)).1,
        (((eval H (base D P)).2.1.1, RawCutTranscriptRun.proof
          (BinCompiledRunWordStability.wordsFromRun D (eval H (base D P)))
          (eval H (base D P)).2.1.2),true))
```

`AspisRec40ChargePrefix.lean:62`, `prover_eval` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem prover_eval (P : Prover) (H : Bytes → State) :
    eval H (prover P) = ((eval H P).1,
      ((eval H P).2.statement,R16CanonReduction.proof (eval H P).2.proof))
```

`AspisRec40ChargePrefix.lean:69`, `starts` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem starts (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    DecodedFirstReadUnionBound.decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
      (eval H (charged D P)).1 ≤ Q+41
```

### AspisRowStarts40 theorem contracts

`AspisRowStarts40.lean:35`, `finalCap_le_capMax` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem finalCap_le_capMax (n : Nat) : finalCap n ≤ capMax
```

`AspisRowStarts40.lean:46`, `charge40_le_capMax` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem charge40_le_capMax (a : Bytes) (T : Table Bytes State) : charge40 a T ≤ capMax
```

`AspisRowStarts40.lean:52`, `finalCap_nonneg` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem finalCap_nonneg (n : Nat) : 0 ≤ finalCap n
```

`AspisRowStarts40.lean:60`, `charge40_nonneg` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem charge40_nonneg (a : Bytes) (T : Table Bytes State) : 0 ≤ charge40 a T
```

`AspisRowStarts40.lean:67`, `charge40_absorb` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem charge40_absorb (s : State) (n : Nat) (hn : n < 33) (data : Bytes) (hd : data.length ≤ p.D)
    (T : Table Bytes State) :
    charge40 (absorbA p s (p.lbl n) data hd).toBytes T ≤ classCap n
```

`AspisRowStarts40.lean:77`, `charge40_init` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem charge40_init (pubBytes : Bytes) (hL : 75 + pubBytes.length ≤ L) (c1 : State)
    (T : Table Bytes State) :
    charge40 (PublicInitFrame.addr pubBytes hL c1).toBytes T ≤ classCap 0
```

`AspisRowStarts40.lean:101`, `rowCharge40_26` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem rowCharge40_26 : rowCharge40 26 = classCap 26 + capMax
```

`AspisRowStarts40.lean:105`, `ite_le` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem ite_le {c : Prop} {d : Decidable c} (x y : ℚ) (hx : x ≤ y) (hy : 0 ≤ y) :
    @ite ℚ c d x 0 ≤ y
```

`AspisRowStarts40.lean:111`, `weight_le_zero_of_count` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem weight_le_zero_of_count (T : Table Bytes State) (tr : List (Bytes × State))
    (h : decoderFirstReads AspisRows40.FinalStarts.decFinal T tr = 0) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T tr ≤ 0
```

`AspisRowStarts40.lean:120`, `sampler_weight40` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem sampler_weight40 (H : Addr L → State) (n : Nat) (hn : n < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L)
    (m : TranscriptView.Message SelectedTranscriptParams.Message)
    (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (raw (eval H (UnifiedSampler.samp p
        (by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]) n P m).toProgram).1)
      ≤ rowCharge40 n
```

`AspisRowStarts40.lean:211`, `row_weight40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem row_weight40 (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (n : Nat) (hn : n < 40) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toProgram).1 ≤ rowCharge40 n
```

`AspisRowStarts40.lean:221`, `rows_weight40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem rows_weight40 (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (ns : List Nat) (hns : ∀ n ∈ ns, n < 40) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (ns.map (fun n =>
        (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toProgram).1)).flatten ≤
        (ns.map rowCharge40).sum
```

`AspisRowStarts40.lean:241`, `verifier_weight40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_weight40 (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : RawCutProverCompiler.Proof) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (eval H (AspisRows40.Starts.verifier D d pub pf)).1 ≤ verifierCharge40
```

`AspisRowStarts40.lean:251`, `rowCharge40_33` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem rowCharge40_33 : rowCharge40 33 = capLambda
```

`AspisRowStarts40.lean:255`, `rowCharge40_round` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem rowCharge40_round (n : Nat) (h : 33 < n) : rowCharge40 n = capRound
```

`AspisRowStarts40.lean:260`, `verifierCharge40_eq` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem verifierCharge40_eq :
    verifierCharge40 = verifierCharge + capLambda + 6 * capRound
```

### AspisChargedWeight40 theorem contracts

`AspisChargedWeight40.lean:27`, `charged_weight40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem charged_weight40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
      (eval H (AspisRec40.ChargePrefix.charged D P)).1 ≤
      (Q : ℚ) * capMax + verifierCharge40
```

### AspisRec40Decision theorem contracts

`AspisRec40Decision.lean:46`, `from_eval` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem from_eval (D : LiteralByteProtocol.Decoder) (dO : Decision)
    (H : Bytes → State) (pub : Public) (pf : Proof) :
    ∀ n, n ≤ 40 →
      eval H (verifierFrom D dO pf n ((pr D).transcript H pub pf (40 - n))) =
      let final := eval H (onBytes dO ((pr D).transcript H pub pf 40) (pf 40))
      ((((List.range n).map fun j => (eval H
        ((pr D).chain H pub pf (40 - n + j)).toProgram).1).flatten
        ++ final.1), final.2)
```

`AspisRec40Decision.lean:86`, `verifier_eval` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_eval (D : LiteralByteProtocol.Decoder) (dO : Decision)
    (H : Bytes → State) (pub : Public) (pf : Proof) :
    eval H (verifier D dO pub pf) =
      let final := eval H (onBytes dO ((pr D).transcript H pub pf 40) (pf 40))
      ((((List.range 40).map fun j => (eval H
        ((pr D).chain H pub pf j).toProgram).1).flatten
        ++ final.1), final.2)
```

`AspisRec40Decision.lean:96`, `verifierFrom_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifierFrom_eq (D : LiteralByteProtocol.Decoder)
    (d : Decision) (w : Words)
    (pf : LiteralProtocol.Proof) (n : Nat) (P : LiteralTranscript.Prefix) :
    verifierFrom D d (proof w pf) n (enrichPrefix w P) = verifierFrom D d pf n P
```

`AspisRec40Decision.lean:118`, `verifier_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_eq (D : LiteralByteProtocol.Decoder) (d : Decision) (w : Words)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) :
    verifier D d pub (proof w pf) = verifier D d pub pf
```

`AspisRec40Decision.lean:129`, `eval_compiled` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem eval_compiled (D : LiteralByteProtocol.Decoder) (d : Decision)
    (buildWords : RunView → Words) (P : Prover) (H : Bytes → State) :
    eval H (compiled D d buildWords P) =
      let v := eval H (experiment P (verifier D d))
      (v.1, (v.2.1.1, RawCutTranscriptRun.proof (buildWords v) v.2.1.2))
```

`AspisRec40Decision.lean:138`, `compiled_experiment_eval` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem compiled_experiment_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (buildWords : RunView → Words) (P : Prover) (H : Bytes → State) :
    eval H (experiment (compiled D d buildWords P) (verifier D d)) =
      let v := eval H (experiment P (verifier D d))
      (v.1 ++ (eval H (verifier D d v.2.1.1 v.2.1.2)).1,
        ((v.2.1.1, RawCutTranscriptRun.proof (buildWords v) v.2.1.2), v.2.2))
```

`AspisRec40Decision.lean:179`, `split_trace` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem split_trace (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) :
    (eval H (original D d P)).1 = (base D P H).1 ++ terminal D d P H
```

### AspisRec40HitMass theorem contracts

`AspisRec40HitMass.lean:64`, `original_eval` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem original_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    eval H (original D d P) =
      ((eval H P).1 ++ (eval H (verifier D d (eval H P).2)).1,
        ((eval H P).2,(eval H (verifier D d (eval H P).2)).2))
```

`AspisRec40HitMass.lean:71`, `compiled_eval` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem compiled_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words)
    (P : Prover) (H : Bytes → State) :
    eval H (compiled D d build P) =
      let v := eval H (original D d P)
      (v.1,enrich (build (view v)) v.2.1)
```

`AspisRec40HitMass.lean:80`, `projected_trace` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem projected_trace (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (projected D d P)).1 = (eval H (original D d (canon P))).1 ++ tail
```

`AspisRec40HitMass.lean:89`, `original_canon_trace` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem original_canon_trace (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    (eval H (original D d (canon P))).1 =
      (eval H (AspisRec40.Decision.original D (d (eval H P).2.stored)
        (AspisRec40.ChargePrefix.prover P))).1
```

`AspisRec40HitMass.lean:100`, `chronological_prefix` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem chronological_prefix (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (projected D d P)).1 = (eval H (AspisRec40.ChargePrefix.charged D P)).1 ++ tail
```

`AspisRec40HitMass.lean:115`, `recovered_eval` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem recovered_eval (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) :
    recovered D P (eval H (projected D d P)) = eval H (AspisRec40.ChargePrefix.charged D P)
```

`AspisRec40HitMass.lean:135`, `hit_mass` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem hit_mass (cls : Classifier) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) :
    lazyMean (projected D d P) emptyTable (fun run => indicator (prefixHit cls D P run)) =
      lazyMean (AspisRec40.ChargePrefix.charged D P) emptyTable (fun run => indicator
        (hitsChain3 AspisRows40.FinalStarts.decFinal cls emptyTable run.1))
```

`AspisRec40HitMass.lean:146`, `mass_of_recovered` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem mass_of_recovered (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (f : RawCutProverCompiler.RunView → ℚ) :
    lazyMean (projected D d P) emptyTable (fun run => f (recovered D P run)) =
      lazyMean (AspisRec40.ChargePrefix.charged D P) emptyTable f
```

`AspisRec40HitMass.lean:155`, `decision_type` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decision_type : Decision = (Bytes → OracleDecisionFeasibilityCore.Decision)
```

### AspisChargedHitMass40 theorem contracts

`AspisChargedHitMass40.lean:24`, `restricted_union_bound_weighted40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem restricted_union_bound_weighted40 (decodePair : AspisAcceptance.Codec)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisRec40.HitMass.projected D d P) emptyTable
      (fun run => indicator (AspisRec40.HitMass.prefixHit (classifier40 decodePair) D P run)) ≤
      (Q : ℚ) * capMax + verifierCharge40
```

### AspisOneTxDecision theorem contracts

`AspisOneTxDecision.lean:60`, `decodePairS_enrich` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem decodePairS_enrich (w : CanonicalCutEnrichedTranscript.Words) (m : LiteralTranscript.Message) :
    decodePairS (CanonicalCutEnrichedTranscript.enrichMessage w m) = decodePairS m
```

`AspisOneTxDecision.lean:65`, `decodePairS_canonical` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem decodePairS_canonical (m : LiteralTranscript.Message) (x y : EW)
    (h : decodePairS m = some (x, y)) : ∃ pl xs,
      AspisRows40.Protocol.payloadOf (LiteralTranscript.erase m) = some pl ∧
      SelectedFieldSequenceCodec.decodeWide 2 pl = some xs ∧ xs 0 = x ∧ xs 1 = y ∧
      SelectedFieldSequenceCodec.encodeWide xs = pl
```

`AspisOneTxDecision.lean:124`, `verifyS_accepted` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifyS_accepted (rs : Rounds) (i : SourceInputs) (h : verifyS rs i = true) :
    LiteralMatchingData.read (rs.take 33) = some i.data ∧
    Boundaries i.data ∧
    R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data ∧
    ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
      FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) i.data q ∧
      FinalPart rs i.data q (SelectedChallengeMap.rhoOf i.rho)
```

`AspisOneTxDecision.lean:155`, `parsedS` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem parsedS (stored : Bytes) (tr : ErasedPrefix) (p : Parsed)
    (h : parseReachedS stored tr = some p) :
    parseSummed stored = some p ∧ p.wire = stored ∧ Aligned p (take33 tr) ∧ AlignedCert p tr
```

`AspisOneTxDecision.lean:183`, `accepted_detailsS` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted_detailsS (stored : Bytes) (tr : ErasedPrefix) (m : ErasedMessage)
    (H : Bytes → State) (ha : (eval H (dV_aspis stored tr m)).2 = true) :
    OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 ∧ ∃ p q i,
      parseReachedS stored tr = some p ∧ queries (take33 tr) = some q ∧
      (eval H (verifyMergedAll p q)).2 = true ∧
      input p q (take33 tr) = some i ∧ verifyS (typedRows p q tr) i = true
```

`AspisOneTxDecision.lean:206`, `decision_budgetS` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decision_budgetS (stored : Bytes) (H : Bytes → State) (tr : ErasedPrefix) (m : ErasedMessage) :
    (eval H (dV_aspis stored tr m)).1.length ≤ 975
```

`AspisOneTxDecision.lean:219`, `decision_budget_r1` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decision_budget_r1 : OraclePortStoredExperimentC4.Budget dV_aspis
```

### AspisRec40CallBudget theorem contracts

`AspisRec40CallBudget.lean:33`, `row_length` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem row_length (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (n : Nat) :
    (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toProgram).1.length ≤
      rowBudget n
```

`AspisRec40CallBudget.lean:40`, `rows_length` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem rows_length (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (ns : List Nat) :
    ((ns.map fun n => (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toProgram).1).flatten).length ≤
      (ns.map rowBudget).sum
```

`AspisRec40CallBudget.lean:51`, `budget_sum` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem budget_sum : ((List.range 40).map rowBudget).sum = 136
```

`AspisRec40CallBudget.lean:54`, `budget_split` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem budget_split : ((List.range 40).map rowBudget).sum =
    ((List.range 33).map rowBudget).sum + 7 * 3
```

`AspisRec40CallBudget.lean:59`, `transcript_length` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transcript_length (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) :
    (((List.range 40).map fun n =>
      (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf n).toProgram).1).flatten).length ≤ 136
```

`AspisRec40CallBudget.lean:66`, `sampler_verifier_length` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem sampler_verifier_length (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) :
    (eval H (AspisRows40.Starts.verifier D d pub pf)).1.length ≤ 136
```

`AspisRec40CallBudget.lean:75`, `verifier_length` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_length (D : LiteralByteProtocol.Decoder)
    (dO : OracleDecisionFeasibilityCore.Decision) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (B : Nat)
    (hterminal : (eval H (OracleDecisionFeasibilityCore.onBytes dO
      ((AspisRows40.Protocol.protocol D).transcript H pub pf 40) (pf 40))).1.length ≤ B) :
    (eval H (AspisRec40.Decision.verifier D dO pub pf)).1.length ≤ 136 + B
```

`AspisRec40CallBudget.lean:90`, `verifier_budget` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_budget (D : LiteralByteProtocol.Decoder)
    (dO : OracleDecisionFeasibilityCore.Decision) (B : Nat) (hB : Budget dO B)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) :
    (eval H (AspisRec40.Decision.verifier D dO pub pf)).1.length ≤ 136 + B
```

`AspisRec40CallBudget.lean:97`, `firstReads_le_length` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem firstReads_le_length {I A : Type} [DecidableEq I]
    (t : Table I A) (tr : List (I × A)) : FS.firstReads t tr ≤ tr.length
```

`AspisRec40CallBudget.lean:109`, `firstReads_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem firstReads_eq (D : LiteralByteProtocol.Decoder)
    (d : OracleDecisionFeasibilityCore.Decision)
    (buildWords : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words)
    (P : RawCutProverCompiler.Prover) (H : Bytes → State) :
    firstReads emptyTable
        (eval H (AspisRec40.Decision.annotated D d buildWords P)).1 =
      firstReads emptyTable (eval H (RawCutProverCompiler.experiment P
        (AspisRec40.Decision.verifier D d))).1
```

`AspisRec40CallBudget.lean:122`, `first_reads` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem first_reads (D : LiteralByteProtocol.Decoder)
    (dO : OracleDecisionFeasibilityCore.Decision) (B : Nat) (hB : Budget dO B)
    (P : RawCutProverCompiler.Prover) (Q : Nat)
    (hq : DecoderQueryAccounting.AdversaryQueries P Q) (H : Bytes → State) :
    firstReads emptyTable (eval H (AspisRec40.Decision.recorded D dO P)).1 ≤ Q + (136 + B)
```

`AspisRec40CallBudget.lean:138`, `verifier_enrich` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_enrich (D : LiteralByteProtocol.Decoder) (d : Decision)
    (w : CanonicalCutEnrichedTranscript.Words) (i : Input) :
    AspisRec40.HitMass.verifier D d (enrich w i) = AspisRec40.HitMass.verifier D d i
```

`AspisRec40CallBudget.lean:144`, `projected_trace_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem projected_trace_eq (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    (eval H (AspisRec40.HitMass.projected D d P)).1 =
      ((eval H (canon P)).1 ++
        (eval H (AspisRec40.HitMass.verifier D d (eval H (canon P)).2)).1) ++
        (eval H (AspisRec40.HitMass.verifier D d (eval H (canon P)).2)).1
```

`AspisRec40CallBudget.lean:159`, `projected_first_reads` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem projected_first_reads (D : LiteralByteProtocol.Decoder) (d : Decision) (B : Nat)
    (hB : ∀ s, Budget (d s) B) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    firstReads emptyTable (eval H (AspisRec40.HitMass.projected D d P)).1 ≤ Q + (136 + B)
```

### AspisRec40CallBudgetAspis theorem contracts

`AspisRec40CallBudgetAspis.lean:17`, `dV_aspis_budget` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem dV_aspis_budget (s : Bytes) : CallBudget.Budget (AspisOneTx.dV_aspis s) 975
```

`AspisRec40CallBudgetAspis.lean:20`, `projected_first_reads` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem projected_first_reads (D : LiteralByteProtocol.Decoder)
    (P : OraclePortStoredExperimentC4.Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    firstReads emptyTable (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).1 ≤
      Q + 1111
```

`AspisRec40CallBudgetAspis.lean:27`, `verifier_issued` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_issued (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) :
    (eval H (AspisRec40.Decision.verifier D (AspisOneTx.dV_aspis s) pub pf)).1.length ≤ 1111
```

### AspisFailureBound theorem contracts

`AspisFailureBound.lean:98`, `clean_core` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem clean_core (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof) (hw : pf' = pf)
    (c : AspisAcceptance.AspisChecks AspisOneTx.decodePairS pub
      ((AspisRows40.Protocol.protocol D).transcript H pub pf 40).rounds)
    (hno : ¬ GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) pub []
      ((AspisRows40.Protocol.protocol D).transcript H pub pf 40).rounds) :
    ∃ _checks : LiteralAcceptanceTerminal.Checks pub
        ((LiteralByteProtocol.protocol D).transcript H pub pf' 33).rounds,
      ¬ GenericNoHit.hitFrom LiteralClassifier.bad pub []
        ((LiteralByteProtocol.protocol D).transcript H pub pf' 33).rounds
```

`AspisFailureBound.lean:119`, `clean40_at` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem clean40_at (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (g1 : AcceptedChecks40 D P Q) (g2 : WordAlignment40 D P Q) (g3 : HitInPrefix40 D P Q)
    (H : Bytes → State) :
    (eval H (expE D P)).2.2 = true → ¬ bad40 D P Q (eval H (expE D P)) →
      ∃ _checks : LiteralAcceptanceTerminal.Checks (eval H (expE D P)).2.1.1
          ((LiteralByteProtocol.protocol D).transcript H (eval H (expE D P)).2.1.1
            (RawCutTranscriptRun.proof (RawCutWordsFromRunExecutableBin.wordsFromRun
              (eval H (expE D P))) (eval H (expE D P)).2.1.2) 33).rounds,
        ¬ GenericNoHit.hitFrom LiteralClassifier.bad (eval H (expE D P)).2.1.1 []
          ((LiteralByteProtocol.protocol D).transcript H (eval H (expE D P)).2.1.1
            (RawCutTranscriptRun.proof (RawCutWordsFromRunExecutableBin.wordsFromRun
              (eval H (expE D P))) (eval H (expE D P)).2.1.2) 33).rounds
```

`AspisFailureBound.lean:145`, `clean40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem clean40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (g1 : AcceptedChecks40 D P Q) (g2 : WordAlignment40 D P Q) (g3 : HitInPrefix40 D P Q) :
    CleanAcceptedModel D (expE D P) (bad40 D P Q)
```

`AspisFailureBound.lean:152`, `failure_bound40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem failure_bound40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (g1 : AcceptedChecks40 D P Q) (g2 : WordAlignment40 D P Q) (g3 : HitInPrefix40 D P Q) :
    lazyMean (exp D P) emptyTable failureMass ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126
```

`AspisFailureBound.lean:174`, `failure_bound40P` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem failure_bound40P (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (g1 : AcceptedChecks40 D P Q) (g2 : WordAlignment40 D P Q) (g3 : HitInPrefix40 D P Q) :
    lazyMean (exp D P) emptyTable failureMass + QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454
```

### AspisOneTxChecks theorem contracts

`AspisOneTxChecks.lean:78`, `ofTypedS` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem ofTypedS (pub : LiteralTranscript.Public) (rs : Rounds) (i : SourceInputs)
    (q : Fin 22 → Fin 262144) (hlen : rs.length = 40)
    (publicParsed : SemanticPublicWire.parsePublic pub.pubBytes = some i.decoded)
    (row31 : (rs.take 33)[31]? = some (i.m31,(TranscriptView.Value.queries (.ok i.queryBytes),i.state31)))
    (row32 : (rs.take 33)[32]? = some (i.m32,(TranscriptView.Value.ordinary i.rho,i.state32)))
    (valid31 : LiteralTranscript.valid 31 i.m31) (valid32 : LiteralTranscript.valid 32 i.m32)
    (decoded : LiteralQueryRead.decode i.queryBytes = some q)
    (accepted : verifyS rs i = true) :
    Nonempty (SelChecks pub rs)
```

`AspisOneTxChecks.lean:111`, `f_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem f_ww : (withWords dd W V).f = dd.f
```

`AspisOneTxChecks.lean:112`, `p0_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem p0_ww : (withWords dd W V).p0 = dd.p0
```

`AspisOneTxChecks.lean:113`, `p1_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem p1_ww : (withWords dd W V).p1 = dd.p1
```

`AspisOneTxChecks.lean:114`, `alpha0_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem alpha0_ww : (withWords dd W V).alpha0 = dd.alpha0
```

`AspisOneTxChecks.lean:115`, `alpha1_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem alpha1_ww : (withWords dd W V).alpha1 = dd.alpha1
```

`AspisOneTxChecks.lean:116`, `Y_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem Y_ww : (withWords dd W V).Y = dd.Y
```

`AspisOneTxChecks.lean:117`, `c0_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem c0_ww : (withWords dd W V).c0 = dd.c0
```

`AspisOneTxChecks.lean:118`, `gamma_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem gamma_ww : (withWords dd W V).gamma = dd.gamma
```

`AspisOneTxChecks.lean:119`, `kappa_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem kappa_ww : (withWords dd W V).kappa = dd.kappa
```

`AspisOneTxChecks.lean:120`, `F_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem F_ww : (withWords dd W V).F = dd.F
```

`AspisOneTxChecks.lean:121`, `F0_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem F0_ww : (withWords dd W V).F0 = dd.F0
```

`AspisOneTxChecks.lean:123`, `observe_second` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem observe_second (q : Fin 22 → Fin 262144) :
    (observe dd q).second = QueryResidualBridge.values dd q
```

`AspisOneTxChecks.lean:127`, `bnd_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem bnd_ww : Boundaries (withWords dd W V) = Boundaries dd
```

`AspisOneTxChecks.lean:131`, `fin_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem fin_ww (rounds : List (KQ × EW × EW)) (claimS rhs2 : EW) (lam rho : KQ)
    (q : Fin 22 → Fin 262144) :
    FinalCheck LiteralOpeningView.eK rounds claimS rhs2 lam rho (withWords dd W V) q =
      FinalCheck LiteralOpeningView.eK rounds claimS rhs2 lam rho dd q
```

`AspisOneTxChecks.lean:139`, `values_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem values_ww (dd : MatchingSupport.Data EW)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144)
    (same : observe dd q = observe (withWords dd W V) q) :
    QueryResidualBridge.values dd q = QueryResidualBridge.values (withWords dd W V) q
```

`AspisOneTxChecks.lean:151`, `firstBatch_congr` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem firstBatch_congr (iota : K →+* E) (rho : K) (d d' : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144)
    (h0 : AspisPairResidual.firstResiduals d q = AspisPairResidual.firstResiduals d' q)
    (h : FirstBatch iota rho d q) : FirstBatch iota rho d' q
```

`AspisOneTxChecks.lean:160`, `firstBatch_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem firstBatch_ww (dd : MatchingSupport.Data EW)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144) (rho : KQ)
    (pair1 : AspisPairResidual.firstResiduals dd q = AspisPairResidual.firstResiduals (withWords dd W V) q)
    (h : FirstBatch LiteralOpeningView.eK rho dd q) :
    FirstBatch LiteralOpeningView.eK rho (withWords dd W V) q
```

`AspisOneTxChecks.lean:168`, `finalPart_ww` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem finalPart_ww (rs : Rounds) (w : CanonicalCutEnrichedTranscript.Words)
    (dd : MatchingSupport.Data EW)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144) (rho : KQ)
    (hv : QueryResidualBridge.values dd q = QueryResidualBridge.values (withWords dd W V) q)
    (h : FinalPart rs dd q rho) : FinalPart (reword w rs) (withWords dd W V) q rho
```

`AspisOneTxChecks.lean:188`, `late_rows` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem late_rows (w : CanonicalCutEnrichedTranscript.Words) (rs : Rounds)
    (m31 m32 : LiteralTranscript.Message) (queryBytes : List Nat) (state31 state32 : State) (rho : EW)
    (entry31 : (rs.take 33)[31]? = some (m31,(TranscriptView.Value.queries (.ok queryBytes),state31)))
    (entry32 : (rs.take 33)[32]? = some (m32,(TranscriptView.Value.ordinary rho,state32)))
    (valid31 : LiteralTranscript.valid 31 m31) (valid32 : LiteralTranscript.valid 32 m32) :
    ((reword w rs).take 33)[31]? = some (m31,(TranscriptView.Value.queries (.ok queryBytes),state31)) ∧
    ((reword w rs).take 33)[32]? = some (m32,(TranscriptView.Value.ordinary rho,state32))
```

`AspisOneTxChecks.lean:206`, `transport_core` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transport_core (pub : LiteralTranscript.Public) (rs : Rounds) (c : SelChecks pub rs)
    (w : CanonicalCutEnrichedTranscript.Words)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW)
    (matching : LiteralMatchingData.read ((reword w rs).take 33) = some (withWords c.data W V))
    (v : LiteralOpeningView.View)
    (hopen : LiteralOpeningView.read ((reword w rs).take 33) = some v)
    (semantic : OraclePortSemanticProjectionC6.observe v.semantic =
      OraclePortSemanticProjectionC6.observe c.view.semantic)
    (same : observe c.data c.queries = observe (withWords c.data W V) c.queries)
    (pair1 : AspisPairResidual.firstResiduals c.data c.queries =
      AspisPairResidual.firstResiduals (withWords c.data W V) c.queries) :
    Nonempty (SelChecks pub (reword w rs))
```

`AspisOneTxChecks.lean:238`, `transportS` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transportS (pub : LiteralTranscript.Public) (rs : Rounds) (c : SelChecks pub rs)
    (w : CanonicalCutEnrichedTranscript.Words)
    (initial : ∀ j lane, FirstFold.fibre (c.data.W lane) (c.queries j) =
      FirstFold.fibre ((LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK w.c1 w.c2) lane)
        (c.queries j))
    (opened : ∀ j, c.data.V (c.queries j) = w.final (c.queries j))
    (folded : ∀ j slot, c.data.V (childIndex (n
```

`AspisOneTxChecks.lean:258`, `toAspisChecks` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem toAspisChecks {pub : LiteralTranscript.Public} {rs : Rounds} (c : SelChecks pub rs) :
    Nonempty (AspisChecks decodePairS pub rs)
```

`AspisOneTxChecks.lean:290`, `typedRows_take` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem typedRows_take (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) :
    (typedRows p q tr).take 33 = typedRows p q (take33 tr)
```

`AspisOneTxChecks.lean:301`, `accepted_checks_aspis` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted_checks_aspis (H : Bytes → State) (stored : Bytes)
    (tr : ErasedPrefix) (m : ErasedMessage)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS stored tr = some p)
    (query : queries (take33 tr) = some q)
    (accepted : (eval H (dV_aspis stored tr m)).2 = true)
    (log : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ a ∈ log, a.2 = H a.1)
    (contains : ∀ a, Read (eval H (verifyMergedAll p q)).1 a → Read log a)
    (bound : firstReads emptyTable log ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable log)
    (frames : Fin 3 → Bytes) (selectors : Fin 3 → Fin 5)
    (frameRead : ∀ k, Read log (frames k))
    (rootRead : ∀ k, BinRawByteCollisionTargets.pred (selectors k) (frames k) =
      some (committedRoot p k.val)) :
    Nonempty (AspisChecks decodePairS tr.statement
      (reword (OraclePortFrozenOrderChecks.maps log frames p) (typedRows p q tr)))
```

`AspisOneTxChecks.lean:409`, `admitted_aspis` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem admitted_aspis (stored : Bytes) : admitS (dV_aspis stored) = dV_aspis stored
```

`AspisOneTxChecks.lean:414`, `accepted_guardS` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted_guardS (core : OraclePortExperiment.Decision) (H : Bytes → State)
    (tr : ErasedPrefix) (m : ErasedMessage) (ha : (eval H (admitS core tr m)).2 = true) :
    OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40
```

### AspisOneTxRun theorem contracts

`AspisOneTxRun.lean:50`, `reached_take33` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem reached_take33 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    take33 (reached40 D P H) = OraclePortReachedRunC6.reached D P H
```

`AspisOneTxRun.lean:60`, `accepted40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (run40 D P H).2.2 = true) :
    (eval H (dV_aspis (input P H).stored (reached40 D P H) (terminal40 P H))).2 = true
```

`AspisOneTxRun.lean:70`, `decision_read40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decision_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (a : Bytes) (read : Read (eval H (dV_aspis (input P H).stored
      (reached40 D P H) (terminal40 P H))).1 a) : Read (run40 D P H).1 a
```

`AspisOneTxRun.lean:82`, `slots_read40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem slots_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (run40 D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) :
    ∀ a, Read (eval H (verifyMergedAll p q)).1 a → Read (run40 D P H).1 a
```

`AspisOneTxRun.lean:97`, `consistent40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem consistent40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    ∀ a ∈ (run40 D P H).1, a.2 = H a.1
```

`AspisOneTxRun.lean:101`, `distinct_bound40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem distinct_bound40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    firstReads emptyTable (run40 D P H).1 ≤ Q+1111
```

`AspisOneTxRun.lean:119`, `chain_reads40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem chain_reads40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (j : Nat) (hj : j < 40) (a : Bytes)
    (ha : a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H (input P H).statement
      (input P H).proof j).toProgram).1.map Prod.fst) :
    a ∈ (run40 D P H).1.map Prod.fst
```

`AspisOneTxRun.lean:138`, `transcript_eq_of_chains` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transcript_eq_of_chains (D : LiteralByteProtocol.Decoder) (H H' : Bytes → State)
    (x : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    ∀ n, (∀ j, j < n → ∀ a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf j).toProgram).1.map
      Prod.fst, H' a = H a) →
      (LiteralByteProtocol.protocol D).transcript H' x pf n =
        (LiteralByteProtocol.protocol D).transcript H x pf n
  | 0, _ => rfl
  | n + 1, h => by
      have hp
```

`AspisOneTxRun.lean:162`, `view_run40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem view_run40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    view (run40 D P H) = ((run40 D P H).1,
      (((input P H).statement,(input P H).proof),(run40 D P H).2.2))
```

`AspisOneTxRun.lean:168`, `frame_eq40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frame_eq40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (hn : n ≤ 40) :
    RawCutWordsFromView.frameFromView D (view (run40 D P H)) n =
      RawCutWordsFromView.frame D H (input P H).statement (input P H).proof n
```

`AspisOneTxRun.lean:178`, `firstCell_mem40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem firstCell_mem40 (H : Bytes → State)
    (s : Sampler Bytes State LiteralTranscript.Challenge) (a : Bytes)
    (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst
```

`AspisOneTxRun.lean:194`, `frame_read40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frame_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (row : Nat) (bound : row < 40) :
    Read (run40 D P H).1 (RawCutWordsFromView.frameFromView D (view (run40 D P H)) row)
```

`AspisOneTxRun.lean:227`, `targets40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem targets40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (run40 D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) :
    ∀ k : Fin 3, BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k)
      (frames40 D P H k) = some (committedRoot p k.val)
```

`AspisOneTxRun.lean:308`, `maps_eq_builder40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem maps_eq_builder40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (p : Parsed) (targets : ∀ k : Fin 3, BinRawByteCollisionTargets.pred
      (OraclePortReachedRootsC6.selectors k) (frames40 D P H k) = some (committedRoot p k.val)) :
    OraclePortFrozenOrderChecks.maps (run40 D P H).1 (frames40 D P H) p =
      BinCompiledRunWordStability.wordsFromRun D (view (run40 D P H))
```

`AspisOneTxRun.lean:332`, `accepted_checks40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted_checks40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (accepted : (run40 D P H).2.2 = true)
    (clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (Q+1111)) emptyTable (run40 D P H).1) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      Nonempty (AspisChecks decodePairS (reached40 D P H).statement
        (OraclePortReaderPlumbingC6.reword
          (BinCompiledRunWordStability.wordsFromRun D (view (run40 D P H)))
          (OraclePortStoredDecisionDraftC4.typedRows p q (reached40 D P H))))
```

### AspisOneTxCheckedAcceptance theorem contracts

`AspisOneTxCheckedAcceptance.lean:48`, `verifier_enrich40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_enrich40 (D : LiteralByteProtocol.Decoder) (d : Decision) (w : Words) (i : Input) :
    AspisRec40.HitMass.verifier D d (enrich w i) = AspisRec40.HitMass.verifier D d i
```

`AspisOneTxCheckedAcceptance.lean:52`, `recorded_eval40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem recorded_eval40 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : Prover) (H : Bytes → State) :
    eval H (AspisRec40.HitMass.recorded D d build P) =
      let v := eval H (AspisRec40.HitMass.original D d P)
      (v.1 ++ (eval H (AspisRec40.HitMass.verifier D d v.2.1)).1,
        (enrich (build (view v)) v.2.1,v.2.2))
```

`AspisOneTxCheckedAcceptance.lean:66`, `original_view40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem original_view40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) :
    view (eval H (AspisRec40.HitMass.original D d P)) =
      eval H (AspisRec40.Decision.original D (d (eval H P).2.stored)
        (OraclePortStoredProjectionC4.project P))
```

`AspisOneTxCheckedAcceptance.lean:74`, `recorded_view40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem recorded_view40 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : Prover) (H : Bytes → State) :
    view (eval H (AspisRec40.HitMass.recorded D d build P)) =
      eval H (AspisRec40.Decision.annotated D (d (eval H P).2.stored) build
        (OraclePortStoredProjectionC4.project P))
```

`AspisOneTxCheckedAcceptance.lean:90`, `original_fixed40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem original_fixed40 (D : LiteralByteProtocol.Decoder) (d : Decision) (s : Bytes) (P : Prover)
    (H : Bytes → State) :
    view (eval H (AspisRec40.HitMass.original D d (canon (OraclePortStoredReductionC7.fixStored s P)))) =
      eval H (AspisRec40.Decision.original D (d s) (OraclePortStoredReductionC7.pairProver s P))
```

`AspisOneTxCheckedAcceptance.lean:97`, `annotated_fixed40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem annotated_fixed40 (D : LiteralByteProtocol.Decoder) (d : Decision) (s : Bytes) (P : Prover)
    (H : Bytes → State) :
    view (eval H (AspisRec40.HitMass.annotated D d (canon (OraclePortStoredReductionC7.fixStored s P)))) =
      eval H (AspisRec40.Decision.recorded D (d s) (OraclePortStoredReductionC7.pairProver s P))
```

`AspisOneTxCheckedAcceptance.lean:106`, `message_idem` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem message_idem (i : Nat) (m : LiteralTranscript.Message) :
    R16CanonReduction.message i (R16CanonReduction.message i m) = R16CanonReduction.message i m
```

`AspisOneTxCheckedAcceptance.lean:111`, `canonical_valid40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem canonical_valid40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (run40 D (canon P) H).2.2 = true) :
    ∀ row, row < 33 → LiteralTranscript.valid row ((Run.input (canon P) H).proof row)
```

`AspisOneTxCheckedAcceptance.lean:127`, `restore_canon_late` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem restore_canon_late (w : Words) (n : Nat) (h2 : n ≠ 2) (h30 : n ≠ 30)
    (m : LiteralTranscript.Message) :
    restore w n (LiteralTranscript.erase (R16CanonReduction.message n m)) =
      enrichMessage w (R16CanonReduction.message n m)
```

`AspisOneTxCheckedAcceptance.lean:136`, `rows_gen` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem rows_gen (p : Parsed) (q : Fin 22 → Fin 262144) (w : Words) (P : LiteralTranscript.Prefix)
    (ok : ∀ n (bound : n < P.rounds.length),
      restore w n (LiteralTranscript.erase (P.rounds[n]'bound).1) = enrichMessage w (P.rounds[n]'bound).1) :
    reword w (typedRows p q (LiteralTranscript.erasePrefix P)) = enrichRounds w P.rounds
```

`AspisOneTxCheckedAcceptance.lean:152`, `ok_gen` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem ok_gen (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (w : Words)
    (valid : ∀ row, row < 33 → LiteralTranscript.valid row (pf row))
    (late : ∀ n, 33 ≤ n → ∃ m, pf n = R16CanonReduction.message n m) :
    ∀ n (bound : n < ((LiteralByteProtocol.protocol D).transcript H pub pf 40).rounds.length),
      restore w n (LiteralTranscript.erase
        (((LiteralByteProtocol.protocol D).transcript H pub pf 40).rounds[n]'bound).1) =
      enrichMessage w (((LiteralByteProtocol.protocol D).transcript H pub pf 40).rounds[n]'bound).1
```

`AspisOneTxCheckedAcceptance.lean:174`, `rows_eq40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem rows_eq40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (run40 D (canon P) H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144) :
    reword (BinCompiledRunWordStability.wordsFromRun D (view (run40 D (canon P) H)))
      (typedRows p q (reached40 D (canon P) H)) = rows40 D dV_aspis (canon P) H
```

`AspisOneTxCheckedAcceptance.lean:204`, `output_statement40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem output_statement40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (output40 D dV_aspis (canon P) H).statement = (reached40 D (canon P) H).statement
```

`AspisOneTxCheckedAcceptance.lean:216`, `accepted_checks_canon40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted_checks_canon40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (accepted : (run40 D (canon P) H).2.2 = true)
    (clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (Q+1111)) emptyTable (run40 D (canon P) H).1) :
    Nonempty (AspisChecks decodePairS (output40 D dV_aspis (canon P) H).statement
      (rows40 D dV_aspis (canon P) H))
```

`AspisOneTxCheckedAcceptance.lean:240`, `original_clean40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem original_clean40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) (Q : Nat)
    (clean : ¬ RecordedBinaryExperimentBin.binaryCollision Q
      (view (eval H (AspisRec40.HitMass.annotated D d P)))) :
    ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (eval H (AspisRec40.HitMass.original D d P)).1
```

`AspisOneTxCheckedAcceptance.lean:253`, `checked_acceptance40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem checked_acceptance40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    CheckedAcceptanceC4_40 D dV_aspis (canon P) (Q+1111)
```

`AspisOneTxCheckedAcceptance.lean:262`, `fibre_checks40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem fibre_checks40 (D : LiteralByteProtocol.Decoder) (s : Bytes) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    AspisRec40.CleanStatement.CheckedAcceptance40 D (dV_aspis s)
      (OraclePortStoredReductionC7.pairProver s P) (Q+1111)
```

### AspisRec40Frames theorem contracts

`AspisRec40Frames.lean:35`, `lift_from` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem lift_from (D : LiteralByteProtocol.Decoder)
    (d : ErasedPrefix → ErasedMessage → Bool) (pf : Proof)
    (n : Nat) (p : LiteralTranscript.Prefix) :
    AspisRec40.Decision.verifierFrom D (lift d) pf n p =
      FS2.verifierFrom (pr D) (decisionOnBytes d) pf n p
```

`AspisRec40Frames.lean:48`, `lift_verifier` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem lift_verifier (D : LiteralByteProtocol.Decoder)
    (d : ErasedPrefix → ErasedMessage → Bool) (pub : Public) (pf : Proof) :
    V D (lift d) pub pf = AspisRows40.Starts.verifier D d pub pf
```

`AspisRec40Frames.lean:53`, `lift_verifier_fun` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem lift_verifier_fun (D : LiteralByteProtocol.Decoder)
    (d : ErasedPrefix → ErasedMessage → Bool) :
    V D (lift d) = AspisRows40.Starts.verifier D d
```

`AspisRec40Frames.lean:60`, `sampler_reads` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem sampler_reads (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pub : Public) (pf : Proof) (i : Nat) (hi : i < 40) (a : Bytes)
    (ha : a ∈ (eval H ((pr D).chain H pub pf i).toProgram).1.map Prod.fst) :
    a ∈ (eval H (V D d pub pf)).1.map Prod.fst
```

`AspisRec40Frames.lean:72`, `transcript_eq_of_agrees` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem transcript_eq_of_agrees (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H H' : Bytes → State) (pub : Public) (pf : Proof)
    (h : ∀ a ∈ (eval H (V D d pub pf)).1.map Prod.fst, H' a = H a)
    (n : Nat) (hn : n ≤ 40) : (pr D).transcript H' pub pf n = (pr D).transcript H pub pf n
```

`AspisRec40Frames.lean:93`, `verifier_reads_in_experiment` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_reads_in_experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) (a : Bytes)
    (ha : a ∈ (eval H (V D d
      (eval H (experiment P (V D d))).2.1.1 (eval H (experiment P (V D d))).2.1.2)).1.map Prod.fst) :
    a ∈ (eval H (experiment P (V D d))).1.map Prod.fst
```

`AspisRec40Frames.lean:103`, `recorded_transcript_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem recorded_transcript_eq (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) (i : Nat) (hi : i ≤ 40) :
    let v := eval H (experiment P (V D d))
    (pr D).transcript (OracleProgramReplay.oracleOf v.1) v.2.1.1 v.2.1.2 i =
      (pr D).transcript H v.2.1.1 v.2.1.2 i
```

`AspisRec40Frames.lean:116`, `frame_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frame_eq (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : Public) (pf : Proof) (i : Nat) :
    frame D H pub pf i = (firstCell ((pr D).chain H pub pf i)).getD []
```

`AspisRec40Frames.lean:123`, `frameFromView_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frameFromView_eq (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) (i : Nat) (hi : i ≤ 40) :
    let v := eval H (experiment P (V D d))
    frameFromView D v i = frame D H v.2.1.1 v.2.1.2 i
```

`AspisRec40Frames.lean:133`, `firstCell_mem` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem firstCell_mem (H : Bytes → State)
    (s : Sampler Bytes State LiteralTranscript.Challenge) (a : Bytes)
    (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst
```

`AspisRec40Frames.lean:148`, `chain_firstCell` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem chain_firstCell (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : Public) (pf : Proof) (i : Nat) :
    firstCell ((pr D).chain H pub pf i) ≠ none
```

`AspisRec40Frames.lean:161`, `frame_firstCell` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frame_firstCell (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : Public) (pf : Proof) (i : Nat) :
    firstCell ((pr D).chain H pub pf i) = some (frame D H pub pf i)
```

`AspisRec40Frames.lean:170`, `frame_read` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frame_read (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) (i : Nat) (hi : i < 40) :
    let v := eval H (experiment P (V D d))
    Read v.1 (frame D H v.2.1.1 v.2.1.2 i)
```

`AspisRec40Frames.lean:180`, `commitment_cut_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem commitment_cut_eq (D : LiteralByteProtocol.Decoder) (d : Decision)
    (buildWords : RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover)
    (H : Bytes → State) (f : Bytes)
    (hf : Read (eval H (experiment P (V D d))).1 f) :
    BinRawByteCutRecovery.cut
        (eval H (experiment (AspisRec40.Decision.compiled D d buildWords P) (V D d))).1 f =
      BinRawByteCutRecovery.cut (eval H (experiment P (V D d))).1 f
```

`AspisRec40Frames.lean:191`, `wordsFromRun_compiled_eq_original` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem wordsFromRun_compiled_eq_original (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    BinCompiledRunWordStability.wordsFromRun D (eval H (experiment
      (AspisRec40.Decision.compiled D d (BinCompiledRunWordStability.wordsFromRun D) P) (V D d))) =
    BinCompiledRunWordStability.wordsFromRun D (eval H (experiment P (V D d)))
```

`AspisRec40Frames.lean:235`, `output_pair` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem output_pair (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) :
    (eval H (AspisRec40.Decision.original D d P)).2.1 = (AspisRec40.Decision.base D P H).2.1
```

`AspisRec40Frames.lean:243`, `base_lift` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem base_lift (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    AspisRec40.Decision.base D P H = eval H (experiment P (V D (lift (fun _ _ => true))))
```

`AspisRec40Frames.lean:249`, `words_prefix` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem words_prefix (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) :
    BinCompiledRunWordStability.wordsFromRun D (eval H (AspisRec40.Decision.original D d P)) =
      BinCompiledRunWordStability.wordsFromRun D (AspisRec40.Decision.base D P H)
```

### AspisRec40CleanA theorem contracts

`AspisRec40CleanA.lean:22`, `projected_eq_recorded` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem projected_eq_recorded (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    eval H (AspisRec40.HitMass.projected D d P) =
      eval H (AspisRec40.Decision.recorded D (d (eval H P).2.stored)
        (AspisRec40.ChargePrefix.prover P))
```

`AspisRec40CleanA.lean:36`, `recorded_accepts` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem recorded_accepts (D : LiteralByteProtocol.Decoder) (dO : OracleDecisionFeasibilityCore.Decision)
    (P : RawCutProverCompiler.Prover) (H : Bytes → State) :
    (eval H (AspisRec40.Decision.recorded D dO P)).2.2 =
      (eval H (AspisRec40.Decision.original D dO P)).2.2
```

`AspisRec40CleanA.lean:45`, `same_transcript` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem same_transcript (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) :
    (eval H (AspisRec40.HitMass.projected D d P)).2.1 =
      (eval H (AspisRec40.ChargePrefix.charged D P)).2.1
```

`AspisRec40CleanA.lean:68`, `original_accepts` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem original_accepts (D : LiteralByteProtocol.Decoder)
    (dO : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover)
    (H : Bytes → State) :
    (eval H (AspisRec40.Decision.original D dO P)).2.2 =
      (eval H (OracleDecisionFeasibilityCore.onBytes dO
        ((pr D).transcript H (eval H P).2.1 (eval H P).2.2 40) ((eval H P).2.2 40))).2
```

### AspisRec40CleanB theorem contracts

`AspisRec40CleanB.lean:25`, `rowEntry_of_valid_getElem` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem rowEntry_of_valid_getElem
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (i : Nat) (hi : i < rs.length)
    (hv : LiteralTranscript.valid i (rs[i]'hi).1) :
    ∃ m c, rs[i]? = some (m, c) ∧ LiteralTranscript.valid i m
```

`AspisRec40CleanB.lean:32`, `valid_of_readAt` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem valid_of_readAt
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (i : Nat) (hi : i < rs.length) {A : Type}
    (decode : AspisV8R19.DuplexFrames.Bytes → Option A) (value : A)
    (h : LiteralOpeningStages.readAt rs i decode = some value) :
    LiteralTranscript.valid i (rs[i]'hi).1
```

`AspisRec40CleanB.lean:42`, `schedule_of_matching` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem schedule_of_matching
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (data : MatchingSupport.Data AspisAcceptance.EW)
    (matchingRead : LiteralMatchingData.read rs = some data)
    (hlen : 32 ≤ rs.length) :
    ∀ i, i ≤ 30 → ∃ m c, rs[i]? = some (m, c) ∧ LiteralTranscript.valid i m
```

`AspisRec40CleanB.lean:102`, `take33_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem take33_eq (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) :
    ((pr D).transcript H pub pf 40).rounds.take 33 =
      ((LiteralByteProtocol.protocol D).transcript H pub pf 33).rounds
```

`AspisRec40CleanB.lean:109`, `valid_of_checks` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem valid_of_checks (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (c : AspisAcceptance.AspisChecks AspisOneTx.decodePairS pub
      ((pr D).transcript H pub pf 40).rounds) :
    ∀ i < 33, LiteralTranscript.valid i (pf i)
```

`AspisRec40CleanB.lean:147`, `format_of_checks` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem format_of_checks (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (c : AspisAcceptance.AspisChecks AspisOneTx.decodePairS pub
      ((pr D).transcript H pub pf 40).rounds) : RWireCheckedFormat.Format pf
```

### AspisRec40CleanRun theorem contracts

`AspisRec40CleanRun.lean:37`, `chains_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem chains_eq (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) :
    (fun j => (eval H ((pr D).chain H pub pf j).toProgram).1) =
      (fun j => (eval H ((LiteralByteProtocol.protocol D).chain H pub pf j).toProgram).1)
```

`AspisRec40CleanRun.lean:45`, `base_split` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem base_split (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) :
    (∃ tail, (base D P H).1 = (r1base D P H).1 ++ tail) ∧ (base D P H).2.1 = (r1base D P H).2.1
```

`AspisRec40CleanRun.lean:57`, `frame_read_r1` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frame_read_r1 (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) (n : Nat) (hn : n < 33) :
    Read (r1base D P H).1 (frame D H (r1base D P H).2.1.1 (r1base D P H).2.1.2 n)
```

`AspisRec40CleanRun.lean:62`, `words_base_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem words_base_eq (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) :
    BinCompiledRunWordStability.wordsFromRun D (base D P H) =
      BinCompiledRunWordStability.wordsFromRun D (r1base D P H)
```

`AspisRec40CleanRun.lean:93`, `charged_split` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem charged_split (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) :
    (∃ tail, (eval H (AspisRec40.ChargePrefix.charged D P)).1 =
      (eval H (Frozen2StartChargePrefix.charged D P)).1 ++ tail) ∧
    (eval H (AspisRec40.ChargePrefix.charged D P)).2.1 =
      (eval H (Frozen2StartChargePrefix.charged D P)).2.1
```

`AspisRec40CleanRun.lean:108`, `chal_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem chal_eq (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) (n : Nat) :
    (pr D).chal H pub pf n = (LiteralByteProtocol.protocol D).chal H pub pf n
```

`AspisRec40CleanRun.lean:116`, `decodes_r1rows` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decodes_r1rows (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) (Q : Nat)
    (hQ : firstReads emptyTable (base D P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (base D P H).1)
    (format : RWireCheckedFormat.Format (base D P H).2.1.2)
    (tag : (base D P H).2.1.1.tag = 2)
    (n : Nat) (a : Bytes) (hn : n < 33)
    (hfirst : firstCell ((pr D).chain H (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.1
      (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.2 n) = some a) :
    let v := eval H (AspisRec40.ChargePrefix.charged D P)
    ∃ own pend g, AspisRows40.FinalStarts.decFinal a (tableBefore emptyTable v.1 a) =
        some (own,pend,g) ∧
      bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) =
        some ((pr D).transcript H v.2.1.1 v.2.1.2 n, (pr D).msg v.2.1.2 n,
          (pr D).chal H v.2.1.1 v.2.1.2 n)
```

`AspisRec40CleanRun.lean:200`, `decodes40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decodes40 (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) (Q : Nat)
    (hQ : firstReads emptyTable (base D P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (base D P H).1)
    (format : RWireCheckedFormat.Format (base D P H).2.1.2)
    (tag : (base D P H).2.1.1.tag = 2)
    (hfinal : AspisRec40.CleanStatement.FinalDecodes D H (eval H (AspisRec40.ChargePrefix.charged D P))) :
    Decodes40 D H (eval H (AspisRec40.ChargePrefix.charged D P))
```

`AspisRec40CleanRun.lean:215`, `chains_read` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem chains_read (D : LiteralByteProtocol.Decoder) : ChainsRead (pr D)
```

`AspisRec40CleanRun.lean:230`, `charged_reads` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem charged_reads (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) (n : Nat) (a : Bytes) (hn : n < 40)
    (hf : firstCell ((pr D).chain H (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.1
      (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.2 n) = some a) :
    a ∈ (eval H (AspisRec40.ChargePrefix.charged D P)).1.map Prod.fst
```

`AspisRec40CleanRun.lean:247`, `classifier40_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem classifier40_eq :
    AspisCharge40.classifier40 AspisOneTx.decodePairS =
      fun p m (_t : Table Bytes State) c => AspisAcceptance.bad AspisOneTx.decodePairS p m c
```

`AspisRec40CleanRun.lean:257`, `hit_in_prefix` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem hit_in_prefix (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State)
    (hdec : Decodes40 D H (eval H (AspisRec40.ChargePrefix.charged D P)))
    (hhit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.1 []
      ((pr D).transcript H (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.1
        (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.2 (pr D).r).rounds) :
    hitsChain3 AspisRows40.FinalStarts.decFinal (AspisCharge40.classifier40 AspisOneTx.decodePairS)
      emptyTable (eval H (AspisRec40.ChargePrefix.charged D P)).1
```

### AspisRec40CleanTag theorem contracts

`AspisRec40CleanTag.lean:31`, `guard_tag` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem guard_tag (X : RawCutTranscriptRun.ErasedPrefix)
    (h : OraclePortAdmission.Guard (AspisOneTx.take33 X)) : X.statement.tag = 2
```

`AspisRec40CleanTag.lean:37`, `tag_of_admitS` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem tag_of_admitS (D : LiteralByteProtocol.Decoder) (core : OraclePortExperiment.Decision)
    (P : RawCutProverCompiler.Prover) (H : Bytes → State)
    (ha : (eval H (AspisRec40.Decision.original D (AspisOneTx.admitS core) P)).2.2 = true) :
    (eval H P).2.1.tag = 2
```

`AspisRec40CleanTag.lean:47`, `accepted_tag` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted_tag (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (P : RawCutProverCompiler.Prover) (H : Bytes → State)
    (ha : (eval H (AspisRec40.Decision.original D (AspisOneTx.dV_aspis s) P)).2.2 = true) :
    (eval H P).2.1.tag = 2
```

### AspisRec40CleanWords theorem contracts

`AspisRec40CleanWords.lean:24`, `proof_idempotent` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem proof_idempotent (w : Words) (pf : LiteralProtocol.Proof) :
    RawCutTranscriptRun.proof w (RawCutTranscriptRun.proof w pf) =
      RawCutTranscriptRun.proof w pf
```

`AspisRec40CleanWords.lean:31`, `extractor_word_alignment` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem extractor_word_alignment (D : LiteralByteProtocol.Decoder)
    (d : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover)
    (H : Bytes → State)
    (checks : let run := eval H (AspisRec40.Decision.recorded D d P)
      AspisAcceptance.AspisChecks AspisOneTx.decodePairS run.2.1.1
        ((pr D).transcript H run.2.1.1 run.2.1.2 40).rounds) :
    let orig := eval H (experiment P (AspisRec40.Decision.verifier D d))
    let run := eval H (AspisRec40.Decision.recorded D d P)
    RawCutWordsFromRunExecutableBin.wordsFromRun run =
        BinCompiledRunWordStability.wordsFromRun D orig ∧
      RawCutTranscriptRun.proof (RawCutWordsFromRunExecutableBin.wordsFromRun run) run.2.1.2 =
        run.2.1.2
```

### AspisRec40FinalShape theorem contracts

`AspisRec40FinalShape.lean:36`, `payload_of_decode` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem payload_of_decode (m : LiteralTranscript.Message) (x : AspisAcceptance.EW × AspisAcceptance.EW)
    (h : AspisOneTx.decodePairS m = some x) : ∃ b, LiteralTranscript.erase m = .payload b
```

`AspisRec40FinalShape.lean:43`, `latePayload_enrich` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem latePayload_enrich (w : CanonicalCutEnrichedTranscript.Words) (pf : LiteralProtocol.Proof) :
    LatePayload (RawCutTranscriptRun.proof w pf) ↔ LatePayload pf
```

`AspisRec40FinalShape.lean:49`, `entry_message` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem entry_message (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (i : Nat) (hi : i < 40)
    (m : LiteralTranscript.Message) (ch : LiteralTranscript.Challenge)
    (h : ((pr D).transcript H pub pf 40).rounds[i]? = some (m, ch)) : m = pf i
```

`AspisRec40FinalShape.lean:59`, `latePayload_of_checks` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem latePayload_of_checks (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (c : AspisAcceptance.AspisChecks AspisOneTx.decodePairS pub
      ((pr D).transcript H pub pf 40).rounds) : LatePayload pf
```

`AspisRec40FinalShape.lean:77`, `latePayload_of_payloads` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem latePayload_of_payloads (pf : LiteralProtocol.Proof)
    (h : ∀ i, 33 ≤ i → i < 40 → ∃ b, pf i = .payload b) : LatePayload pf
```

`AspisRec40FinalShape.lean:86`, `finalDecodes_fails_initial` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem finalDecodes_fails_initial (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView) (r : State) (w : LiteralTranscript.C1Word)
    (h35 : v.2.1.2 35 = .initial r w) :
    ¬ AspisRec40.CleanStatement.FinalDecodes D H v
```

### AspisRec40Clean theorem contracts

`AspisRec40Clean.lean:42`, `accepted_facts` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted_facts (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hchecks : ∀ s, AspisRec40.CleanStatement.CheckedAcceptance40 D (AspisOneTx.dV_aspis s)
      (AspisRec40.ChargePrefix.prover P) (Q+1111))
    (H : Bytes → State)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)))
    (ha : (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.2 = true) :
    ∃ checks : AspisAcceptance.AspisChecks AspisOneTx.decodePairS
        (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.1.1
        ((pr D).transcript H (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.1.1
          (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.1.2 40).rounds,
      RawCutTranscriptRun.proof (RawCutWordsFromRunExecutableBin.wordsFromRun
        (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)))
        (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.1.2 =
        (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.1.2 ∧
      (eval H (AspisRec40.ChargePrefix.base D P)).2.1.1.tag = 2
```

`AspisRec40Clean.lean:78`, `clean40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem clean40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hchecks : ∀ s, AspisRec40.CleanStatement.CheckedAcceptance40 D (AspisOneTx.dV_aspis s)
      (AspisRec40.ChargePrefix.prover P) (Q+1111))
    (hfinal : ∀ H : Bytes → State,
      firstReads emptyTable (eval H (AspisRec40.ChargePrefix.base D P)).1 ≤ Q+1111 →
      ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
          BinRawByteCollisionTargets.pred (Q+1111)) emptyTable
          (eval H (AspisRec40.ChargePrefix.base D P)).1 →
      RWireCheckedFormat.Format (eval H (AspisRec40.ChargePrefix.base D P)).2.1.2 →
      (eval H (AspisRec40.ChargePrefix.base D P)).2.1.1.tag = 2 →
      AspisRec40.FinalShape.LatePayload (eval H (AspisRec40.ChargePrefix.base D P)).2.1.2 →
      AspisRec40.CleanStatement.FinalDecodes D H (eval H (AspisRec40.ChargePrefix.charged D P))) :
    AspisRec40.CleanStatement.CleanAcceptedModel40 D
      (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)
      (AspisRec40.CleanStatement.bad40 D P Q)
```

`AspisRec40Clean.lean:150`, `hit_in_prefix_of` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem hit_in_prefix_of (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hchecks : ∀ s, AspisRec40.CleanStatement.CheckedAcceptance40 D (AspisOneTx.dV_aspis s)
      (AspisRec40.ChargePrefix.prover P) (Q+1111))
    (hfinal : ∀ H : Bytes → State,
      firstReads emptyTable (eval H (AspisRec40.ChargePrefix.base D P)).1 ≤ Q+1111 →
      ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
          BinRawByteCollisionTargets.pred (Q+1111)) emptyTable
          (eval H (AspisRec40.ChargePrefix.base D P)).1 →
      RWireCheckedFormat.Format (eval H (AspisRec40.ChargePrefix.base D P)).2.1.2 →
      (eval H (AspisRec40.ChargePrefix.base D P)).2.1.1.tag = 2 →
      AspisRec40.FinalShape.LatePayload (eval H (AspisRec40.ChargePrefix.base D P)).2.1.2 →
      AspisRec40.CleanStatement.FinalDecodes D H (eval H (AspisRec40.ChargePrefix.charged D P)))
    (H : Bytes → State)
    (ha : (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.1.1 []
      ((pr D).transcript H (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.1.1
        (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).2.1.2 40).rounds) :
    AspisRec40.HitMass.prefixHit (AspisCharge40.classifier40 AspisOneTx.decodePairS) D P
      (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P))
```

### AspisRec40CleanJoin theorem contracts

`AspisRec40CleanJoin.lean:32`, `checks_of_fibre` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem checks_of_fibre (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (s : Bytes) :
    AspisRec40.CleanStatement.CheckedAcceptance40 D (AspisOneTx.dV_aspis s)
      (AspisRec40.ChargePrefix.prover P) (Q+1111)
```

`AspisRec40CleanJoin.lean:40`, `accepted_checks40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem accepted_checks40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    AspisFailureBound.AcceptedChecks40 D P Q
```

`AspisRec40CleanJoin.lean:47`, `word_alignment40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem word_alignment40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    AspisFailureBound.WordAlignment40 D P Q
```

`AspisRec40CleanJoin.lean:54`, `hit_in_prefix40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem hit_in_prefix40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hfinal : ∀ H : Bytes → State,
      firstReads emptyTable (eval H (AspisRec40.ChargePrefix.base D P)).1 ≤ Q+1111 →
      ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
          BinRawByteCollisionTargets.pred (Q+1111)) emptyTable
          (eval H (AspisRec40.ChargePrefix.base D P)).1 →
      RWireCheckedFormat.Format (eval H (AspisRec40.ChargePrefix.base D P)).2.1.2 →
      (eval H (AspisRec40.ChargePrefix.base D P)).2.1.1.tag = 2 →
      AspisRec40.FinalShape.LatePayload (eval H (AspisRec40.ChargePrefix.base D P)).2.1.2 →
      AspisRec40.CleanStatement.FinalDecodes D H (eval H (AspisRec40.ChargePrefix.charged D P))) :
    AspisFailureBound.HitInPrefix40 D P Q
```

### AspisFailureBoundJoined theorem contracts

`AspisFailureBoundJoined.lean:58`, `failure_bound40P_of_final` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem failure_bound40P_of_final (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hfinal : FinalDecoding40 D P Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454
```

### AspisNumericBound theorem contracts

`AspisNumericBound.lean:5`, `by` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem by Lean.

Kind of result: a CONDITIONAL MODEL THEOREM. It composes
`AspisFailureBound.Joined.failure_bound40P_of_final` with the arithmetic of
`AspisNumeric.rhs_per_query`. It is conditional on `FinalDecoding40`, which is
open; it has no account term, no payout conjunct and no campaign accounting;
it says nothing about the deployed program. -/
set_option autoImplicit false
noncomputable section
namespace AspisNumeric.Bound
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound AspisV8PairedCommitment
open AspisR1 OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts

/-- Form (P) per query: for `Q ≤ 2^150`, under `FinalDecoding40`, the failure
mass plus the query-scan failure is at most `(Q + 1) / 2^100`. -/
```

`AspisNumericBound.lean:24`, `failure_le_per_query` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem failure_le_per_query (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hfinal : AspisFailureBound.Joined.FinalDecoding40 D P Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      ((Q : ℚ) + 1) / 2^100
```

### AspisRec40FinalLiteral theorem contracts

`AspisRec40FinalLiteral.lean:31`, `canon_message_payload` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem canon_message_payload (i : Nat) (h2 : i ≠ 2) (h30 : i ≠ 30)
    (m : LiteralTranscript.Message) (b : LiteralTranscript.BytesMessage)
    (h : LiteralTranscript.erase m = .payload b) :
    R16CanonReduction.message i m = .payload b
```

`AspisRec40FinalLiteral.lean:42`, `lateLiteral_of_canon` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem lateLiteral_of_canon (pf : LiteralProtocol.Proof)
    (h : FinalShape.LatePayload (R16CanonReduction.proof pf)) :
    LateLiteral (R16CanonReduction.proof pf)
```

`AspisRec40FinalLiteral.lean:51`, `lateLiteral_enrich` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem lateLiteral_enrich (w : CanonicalCutEnrichedTranscript.Words) (pf : LiteralProtocol.Proof)
    (h : LateLiteral pf) : LateLiteral (RawCutTranscriptRun.proof w pf)
```

`AspisRec40FinalLiteral.lean:60`, `base_proof` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem base_proof (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) :
    (eval H (ChargePrefix.base D P)).2.1.2 =
      R16CanonReduction.proof (eval H P).2.proof
```

`AspisRec40FinalLiteral.lean:68`, `base_literal` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem base_literal (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) (h : FinalShape.LatePayload (eval H (ChargePrefix.base D P)).2.1.2) :
    LateLiteral (eval H (ChargePrefix.base D P)).2.1.2
```

`AspisRec40FinalLiteral.lean:75`, `charged_literal` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem charged_literal (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) (h : FinalShape.LatePayload (eval H (ChargePrefix.base D P)).2.1.2) :
    LateLiteral (eval H (ChargePrefix.charged D P)).2.1.2
```

### AspisRec40FinalLegacy theorem contracts

`AspisRec40FinalLegacy.lean:28`, `hD` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem hD : 5 ≤ p.D
```

`AspisRec40FinalLegacy.lean:34`, `message_eq40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem message_eq40 (pf : Proof) (hv : Valid40 pf) (i : Nat) (hi : i < 40) :
    LiteralTranscript.erase (pf i) = legacyProtocol.msg (proof pf) i
```

`AspisRec40FinalLegacy.lean:44`, `erased_transcript_eq40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem erased_transcript_eq40 (decoder : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf)
    (n : Nat) (hn : n ≤ 40) :
    LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol decoder).transcript H pub pf n) =
      legacyProtocol.transcript (fun a => H a.toBytes) pub (proof pf) n
```

`AspisRec40FinalLegacy.lean:71`, `chain_eval_eq40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem chain_eval_eq40 (decoder : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf)
    (i : Nat) (hi : i < 40) :
    eval H ((LiteralByteProtocol.protocol decoder).chain H pub pf i).toProgram =
      mapView Addr.toBytes
        (eval (fun a => H a.toBytes)
          (legacyProtocol.chain (fun a => H a.toBytes) pub (proof pf) i).toProgram)
```

`AspisRec40FinalLegacy.lean:85`, `firstCell_map` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem firstCell_map {I J A C : Type} [DecidableEq I] [Inhabited A]
    (f : I → J) (s : Sampler I A C) :
    firstCell (ProgramSamplerMap.map f s) = (firstCell s).map f
```

`AspisRec40FinalLegacy.lean:90`, `chain_firstCell_eq40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem chain_firstCell_eq40 (decoder : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf)
    (n : Nat) (hn : n < 40) :
    firstCell ((AspisRows40.Protocol.protocol decoder).chain H pub pf n) =
      (firstCell (legacyProtocol.chain (fun b => H b.toBytes) pub (proof pf) n)).map Addr.toBytes
```

`AspisRec40FinalLegacy.lean:104`, `legacy_firstCell` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem legacy_firstCell (H : Addr SelectedTranscriptParams.L → State)
    (pub : LiteralTranscript.Public) (π : UnifiedProtocol.Proof LiteralTranscript.BytesMessage)
    (n : Nat) (h0 : n ≠ 0) (h26 : n ≠ 26) (h31 : n ≠ 31) :
    firstCell (legacyProtocol.chain H pub π n) =
      some (UnifiedSteps.address p hD H pub π.1 π.2 n)
```

`AspisRec40FinalLegacy.lean:118`, `restricted_trace_eq40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem restricted_trace_eq40 {W : Type} (decoder : LiteralByteProtocol.Decoder)
    (draw : LiteralTranscript.Prefix → LiteralTranscript.Message → Bool)
    (extract : UnifiedSampler.Public SelectedTranscriptParams.L →
      Table (Addr SelectedTranscriptParams.L) State → Option W)
    (dold : UnifiedSampler.Prefix LiteralTranscript.BytesMessage AspisWideTower.WideExact
      SelectedTranscriptParams.L → TranscriptView.Message LiteralTranscript.BytesMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) :
    RawBoundedTrace.trace SelectedTranscriptParams.L
      (eval H (FS2.verifier (AspisRows40.Protocol.protocol decoder) draw pub pf)).1 =
      (eval (fun a => H a.toBytes)
        (AspisRec40.FinalRun.verifier p hD extract dold pub (proof pf))).1
```

`AspisRec40FinalLegacy.lean:171`, `message_restore` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem message_restore (w : Words) (i : Nat) (m : LiteralTranscript.Message)
    (h : LiteralTranscript.valid i m ∨ (33 ≤ i ∧ ∃ b, m = .payload b)) :
    message w i (LiteralTranscript.erase m) = enrichMessage w m
```

`AspisRec40FinalLegacy.lean:182`, `actual_prefix40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem actual_prefix40 (decoder : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (hv : Valid40 pf) (W : Words) (n : Nat) (hn : n ≤ 40) :
    restorePrefix W (LiteralTranscript.erasePrefix
      ((LiteralByteProtocol.protocol decoder).transcript H pub pf n)) =
      enrichPrefix W ((LiteralByteProtocol.protocol decoder).transcript H pub pf n)
```

### AspisRec40FinalBridge theorem contracts

`AspisRec40FinalBridge.lean:40`, `firstCell_mem` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem firstCell_mem {I A C : Type} [DecidableEq I] [Inhabited A]
    (H : I → A) (s : Sampler I A C) (a : I) (ha : firstCell s = some a) :
    a ∈ (eval H s.toProgram).1.map Prod.fst
```

`AspisRec40FinalBridge.lean:54`, `decodes_and_follows40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem decodes_and_follows40 : FinalBridgeStatement.DecodesAndFollows40
```

### AspisRec40FinalWords theorem contracts

`AspisRec40FinalWords.lean:56`, `split` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem split (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (P : Prover) (H : Bytes → State) :
    (∃ tail, (Run40 D d P H).1 = (Run33 D d P H).1 ++ tail) ∧
      (Run40 D d P H).2.1 = (Run33 D d P H).2.1
```

`AspisRec40FinalWords.lean:70`, `consistent40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem consistent40 (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (P : Prover) (H : Bytes → State) : ∀ q ∈ (Run40 D d P H).1, q.2 = H q.1
```

`AspisRec40FinalWords.lean:75`, `frame_read40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frame_read40 (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (P : Prover) (H : Bytes → State) (i : Nat) (hi : i < 40) :
    Read (Run40 D d P H).1 (frame D H (Run40 D d P H).2.1.1 (Run40 D d P H).2.1.2 i)
```

`AspisRec40FinalWords.lean:84`, `verifier_read40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem verifier_read40 (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (P : Prover) (H : Bytes → State) (a : Bytes)
    (ha : a ∈ (eval H (AspisRows40.Starts.verifier D d (Run40 D d P H).2.1.1
      (Run40 D d P H).2.1.2)).1.map Prod.fst) :
    Read (Run40 D d P H).1 a
```

`AspisRec40FinalWords.lean:97`, `before_append` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem before_append {I A : Type} [DecidableEq I] (H : I → A) (tr tail : List (I × A))
    (hcons : ∀ q ∈ tr ++ tail, q.2 = H q.1) (a b : I) (hb : Read tr b)
    (h : Before tr a b) : Before (tr ++ tail) a b
```

`AspisRec40FinalWords.lean:111`, `payload_of_valid` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem payload_of_valid {i : Nat} (hi0 : i ≠ 0) (m : LiteralTranscript.Message)
    (hm : LiteralTranscript.valid i m) : ∃ b, LiteralTranscript.erase m = .payload b
```

`AspisRec40FinalWords.lean:122`, `firstCell_map` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem firstCell_map {I J A C : Type} [DecidableEq I] [Inhabited A]
    (label : I → J) (s : Sampler I A C) :
    firstCell (ProgramSamplerMap.map label s) = (firstCell s).map label
```

`AspisRec40FinalWords.lean:127`, `payload_first_cell` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
private theorem payload_first_cell (i : Nat) (hi0 : i ≠ 0)
    (P : LiteralTranscript.Prefix) (payloadBytes : SelectedTranscriptParams.Message) :
    firstCell (LiteralTranscript.samp i P (.payload payloadBytes)) =
      some (UnifiedSampler.absorb SelectedTranscriptParams.params i
        (LiteralTranscript.erasePrefix P) payloadBytes)
```

`AspisRec40FinalWords.lean:150`, `frame_eq_absorb` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frame_eq_absorb (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    {i : Nat} (hi0 : i ≠ 0) (payloadBytes : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase (pf i) = .payload payloadBytes) :
    frame D H pub pf i =
      (UnifiedSampler.absorb SelectedTranscriptParams.params i
        (LiteralTranscript.erasePrefix
          ((LiteralByteProtocol.protocol D).transcript H pub pf i)) payloadBytes).toBytes
```

`AspisRec40FinalWords.lean:173`, `next_prefix` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem next_prefix (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    {j : Nat} (hj0 : j ≠ 0) (hm : ∃ b, LiteralTranscript.erase (pf j) = .payload b) :
    (frame D H pub pf j).take 32 =
      bytes (UnifiedSampler.stateOf params
        (LiteralTranscript.erasePrefix
          ((LiteralByteProtocol.protocol D).transcript H pub pf j)))
```

`AspisRec40FinalWords.lean:191`, `next_state` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem next_state (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    {i : Nat} (hi0 : i ≠ 0) (hi26 : i ≠ 26) (hi31 : i ≠ 31)
    (hm : ∃ b, LiteralTranscript.erase (pf i) = .payload b) :
    UnifiedSampler.stateOf params
      (LiteralTranscript.erasePrefix
        ((LiteralByteProtocol.protocol D).transcript H pub pf (i + 1))) =
      H ((advanceA params (H (frame D H pub pf i))).toBytes)
```

`AspisRec40FinalWords.lean:224`, `advance_read40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem advance_read40 (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (P : Prover) (H : Bytes → State)
    {i : Nat} (hi : i < 40) (hi0 : i ≠ 0) (hi26 : i ≠ 26) (hi31 : i ≠ 31)
    (hm : ∃ b, LiteralTranscript.erase ((Run40 D d P H).2.1.2 i) = .payload b) :
    Read (Run40 D d P H).1 ((advanceA params
      (H (frame D H (Run40 D d P H).2.1.1 (Run40 D d P H).2.1.2 i))).toBytes)
```

`AspisRec40FinalWords.lean:287`, `adjacent40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem adjacent40 (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (hQ : firstReads emptyTable (Run40 D d P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable
      (Run40 D d P H).1)
    (i : Nat) (hlo : 32 ≤ i) (hi : i + 1 < 40)
    (hpi : ∃ b, LiteralTranscript.erase ((Run40 D d P H).2.1.2 i) = .payload b)
    (hpj : ∃ b, LiteralTranscript.erase ((Run40 D d P H).2.1.2 (i + 1)) = .payload b) :
    Before (Run40 D d P H).1
      (frame D H (Run40 D d P H).2.1.1 (Run40 D d P H).2.1.2 i)
      (frame D H (Run40 D d P H).2.1.1 (Run40 D d P H).2.1.2 (i + 1))
```

`AspisRec40FinalWords.lean:313`, `adjacent_all` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem adjacent_all (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (hQ : firstReads emptyTable (Run40 D d P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable
      (Run40 D d P H).1)
    (hvalid : ∀ i < 33, LiteralTranscript.valid i ((Run40 D d P H).2.1.2 i))
    (hshape : AspisRec40.FinalShape.LatePayload (Run40 D d P H).2.1.2)
    (i : Nat) (hi : i + 1 < 40) :
    Before (Run40 D d P H).1
      (frame D H (Run40 D d P H).2.1.1 (Run40 D d P H).2.1.2 i)
      (frame D H (Run40 D d P H).2.1.1 (Run40 D d P H).2.1.2 (i + 1))
```

`AspisRec40FinalWords.lean:351`, `frames_before` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem frames_before (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (hQ : firstReads emptyTable (Run40 D d P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable
      (Run40 D d P H).1)
    (hvalid : ∀ i < 33, LiteralTranscript.valid i ((Run40 D d P H).2.1.2 i))
    (hshape : AspisRec40.FinalShape.LatePayload (Run40 D d P H).2.1.2)
    (c : Nat) : ∀ m, c < m → m < 40 →
      Before (Run40 D d P H).1
        (frame D H (Run40 D d P H).2.1.1 (Run40 D d P H).2.1.2 c)
        (frame D H (Run40 D d P H).2.1.1 (Run40 D d P H).2.1.2 m)
```

`AspisRec40FinalWords.lean:375`, `words_ext` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem words_ext (x y : CanonicalCutEnrichedTranscript.Words)
    (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.final = y.final) : x = y
```

`AspisRec40FinalWords.lean:379`, `words_of_recover` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem words_of_recover (Tn T32 : Table Bytes State) (r1 r2 r3 : State)
    (h1 : ∀ tag width, (fun s => RWireRawByteTableWords.recoverFromTable Tn tag width s r1) =
      (fun s => RWireRawByteTableWords.recoverFromTable T32 tag width s r1))
    (h2 : ∀ tag width, (fun s => RWireRawByteTableWords.recoverFromTable Tn tag width s r2) =
      (fun s => RWireRawByteTableWords.recoverFromTable T32 tag width s r2))
    (h3 : ∀ tag width, (fun s => RWireRawByteTableWords.recoverFromTable Tn tag width s r3) =
      (fun s => RWireRawByteTableWords.recoverFromTable T32 tag width s r3)) :
    RawByteTableWordsBin.words Tn Tn Tn r1 r2 r3 = RawByteTableWordsBin.words T32 T32 T32 r1 r2 r3
```

`AspisRec40FinalWords.lean:400`, `words_run_eq` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem words_run_eq (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (P : Prover) (H : Bytes → State) :
    BinCompiledRunWordStability.wordsFromRun D (Run40 D d P H) =
      BinCompiledRunWordStability.wordsFromRun D (Run33 D d P H)
```

`AspisRec40FinalWords.lean:434`, `constructed_components40` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem constructed_components40 (decoder : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (prover : Prover) (H : Bytes → State) (run : RunView)
    (hrun : run = eval H (experiment prover (AspisRows40.Starts.verifier decoder d)))
    (iv : State) (Q : Nat) (hQ : firstReads emptyTable run.1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable run.1)
    (hvalid : ∀ i < 33, LiteralTranscript.valid i (run.2.1.2 i))
    (hshape : AspisRec40.FinalShape.LatePayload run.2.1.2)
    (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40)
    (r1 : State) (w1 : LiteralTranscript.C1Word)
    (b2 : LiteralTranscript.BytesMessage) (w2 : LiteralTranscript.C2Word) (r2 : State)
    (b30 : LiteralTranscript.BytesMessage) (w30 : LiteralTranscript.VWord)
    (v30 : OpeningRecordCodec.Payload .second)
    (h0 : run.2.1.2 0 = .initial r1 w1)
    (h2 : run.2.1.2 2 = .c2 b2 w2)
    (h30 : run.2.1.2 30 = .second b30 w30)
    (hp2 : SemanticRecordCodec.decode ⟨2,by decide⟩ b2.val = some ⟨.c2Root r2,by rfl⟩)
    (hp30 : OpeningRecordCodec.decode .second b30.val = some v30) :
    let frame := RawCutWordsFromView.frame decoder H run.2.1.1 run.2.1.2 n
    let w := LiteralTableWordChoiceBin.choose frame (tableBefore emptyTable run.1 frame)
      (LiteralTranscript.erasePrefix ((AspisRows40.Protocol.protocol decoder).transcript H
        run.2.1.1 run.2.1.2 n))
      (LiteralTranscript.erase (run.2.1.2 n))
    w = BinCompiledRunWordStability.wordsFromRun decoder run
```

### AspisRec40FinalDecoding theorem contracts

`AspisRec40FinalDecoding.lean:33`, `final_decodes` — C. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem final_decodes (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (Q : Nat) (H : Bytes → State)
    (hQ : firstReads emptyTable (eval H (AspisRec40.ChargePrefix.base D P)).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
        BinRawByteCollisionTargets.pred Q) emptyTable
        (eval H (AspisRec40.ChargePrefix.base D P)).1)
    (format : RWireCheckedFormat.Format (eval H (AspisRec40.ChargePrefix.base D P)).2.1.2)
    (tag : (eval H (AspisRec40.ChargePrefix.base D P)).2.1.1.tag = 2)
    (hlate : AspisRec40.FinalShape.LatePayload (eval H (AspisRec40.ChargePrefix.base D P)).2.1.2) :
    AspisRec40.CleanStatement.FinalDecodes D H (eval H (AspisRec40.ChargePrefix.charged D P))
```

### AspisFailureBoundModel theorem contracts

`AspisFailureBoundModel.lean:28`, `final_decoding40` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem final_decoding40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (_hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    AspisFailureBound.Joined.FinalDecoding40 D P Q
```

`AspisFailureBoundModel.lean:34`, `failure_bound40P_model` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem failure_bound40P_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454
```

`AspisFailureBoundModel.lean:42`, `failure_le_per_query_model` — R. Before: OLD; after: NEW interpretation, subject to the explicit section-4 exception for this name where listed.

```lean
theorem failure_le_per_query_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      ((Q : ℚ) + 1) / 2^100
```

`AspisFailureBoundModel.lean:54`, `hq_of_done` — U. Before: OLD; after: identical retained generic contract.

```lean
theorem hq_of_done (x : Input) (Q : Nat) :
    ∀ H : Bytes → State, (eval H (Program.done x : Prover)).1.length ≤ Q
```

End of declaration/statement inventory. Status: target not yet established.

## Pointwise reuse boundary and explicit effective-proof contract

Status: target not yet established.

To make the generic address-run reuse precise, define a **mathematical** function
of H, never an executable prover transformation:

```lean
def effectiveProof (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    LiteralByteProtocol.Proof := fun i =>
  if i = 33 then
    derived33 ((LiteralByteProtocol.protocol D).transcript H pub pf 33)
  else pf i

-- NEW theorem to prove, with no freshness or acceptance hypotheses:
-- ∀ D E H pub pf n,
--   transcriptR33 (protocolR33 D E) H pub pf n =
--     (OLD.protocol D E).transcript H pub (effectiveProof D H pub pf) n
-- and equality of per-row eval traces/results and complete verifier traces.
```

The first-33 equality makes the derived entry agree on both sides, so induction
can establish this pointwise identity. Apply OLD generic FinalRun/FinalLegacy/
Follow lemmas at this effective proof, preserving their old full hypotheses.
Submitted validity at 34–39 plus unconditional effective payload validity at 33
supplies their old late-row premise. Derive words/replay equality from erasure
invariance separately. The same H-dependent function may **not** be substituted
for P in an old probability theorem or counted as a zero-query proof-producing
program. New causal accounting is needed to go from pointwise laws to NEW exp.
This boundary is why the generic U declarations in Appendix A remain unchanged
while their concrete execution counterparts are new obligations.

For the exact after-statement audit, the substitutions in section 4 include
`pf i ↦ effectiveMessage H pub pf i` only at the sites explicitly listed there
(FinalLegacy and the W4 followed-message/word-choice sites). Elsewhere the proof
carrier and hypotheses still quantify over the original submitted pf. In
particular `LatePayload pf` means the new submitted 34–39 predicate, not
`LatePayload (effectiveProof ...)`, and no hypothesis constrains submitted pf 33.
The generic OLD theorems keep their original ranges and types; new effective-run
counterparts, rather than falsified OLD equalities, are proposed. The terms
“weakening” and “strengthening” in section 4 describe the listed index/predicate
changes; whenever the execution changes, the full expanded statement is also a
different theorem, not a logical corollary of the OLD security theorem.

## Interface audit addendum

Status: target not yet established.

The causal runner cannot be passed directly to imported functions whose parameter
is FS2.Protocol. Phase 2 must supply local counterparts of the exact consumed
interfaces: transcript length/round/take and verifier_eval/verifier_reads;
RawCutTranscriptRun erasure/enrichment chain and transcript transport;
RawCutProverCompiler verifier evaluation (its generic Program experiment can stay);
StartChargeHit.ChainsRead and hit_implies_chain; the compiler's word-stability and
repeat-suffix first-read law; and any pointwise-density-to-causal-first-hit adapter
that currently projects `.msg pf i` rather than the sequentially chosen message.
All need the local effective-message law. No coercion into the old protocol,
H-dependent prover adapter, or new typeclass premise is being asserted. Existing
AllAddress/CausalFirstHit union bounds may be applied only after this adapter is
proved. A compiled acceptance bridge alone would leave this interface open.

The raw reader specification above must also show that all values actually
needed from the submitted proof are present in its first 33 effective messages.
Source inspection supports that intended correspondence; the exact new byte-reader
body is deliberately left for reviewed phase-2 implementation, rather than
postulated as an opaque function with correctness as an assumption. This is the
first concrete implementation risk to resolve before downstream re-proof.

## Appendix C. Exact Rust source quote, one_tx.rs:600–660

Status: target not yet established.

At aspis-next `677d4b17d78c19f2841d8f564bea8f485e5591d4`:

```text
600:     mark(obs, Phase::Prepare);
601:     let folded_root: [u8; 32] = proof[compact::OFF_FOLDED_ROOT..compact::OFF_ROUND1].try_into().unwrap();
602:     batch_merkle(proof, &p, &folded_root, 0, hash)?;
603:     mark(obs, Phase::Merkle(0));
604:     batch_merkle(proof, &p, &folded_root, 1, hash)?;
605:     mark(obs, Phase::Merkle(SPLIT));
606:     let geometry = QueryGeometry::for_range(&p.queries, 0, QUERIES)?;
607:     let openings = &proof[compact::OFF_OPENINGS..compact::OFF_NODES];
608:     let sums = fold_sums(openings, &p.queries, p.rho, &p.alpha, &g, &geometry, Hook::of(obs))?;
609:     if sums.lhs1 != sums.rhs1 {
610:         return Err(Error::Query);
611:     }
612:     let v = relation_view(proof)?;
613:     let mut claim = finish_relation_round(v.round0, p.alpha[0], p.claim, 0)?;
614:     claim = finish_relation_round(v.round1, p.alpha[1], claim, 1)?;
615:     mark(obs, Phase::QueryPart(5, 0));
616:     final_sumcheck_checks(&p, v.final_message, claim, sums.rhs2, &geometry, certificate, hash, Hook::of(obs))?;
617:     mark(obs, Phase::Final);
618:     Ok(())
619: }
620:
621: /// The two claims `sum_j f_j W_j = claim` and `sum_j f_j w_j = rhs2`, checked
622: /// through the certificate.
623: #[inline(never)]
624: fn final_sumcheck_checks<H: Digest32>(p: &Prepared, final_message: &[u8], claim: E, rhs2: E, geometry: &QueryGeometry, certificate: &[u8], hash: H, hook: Hook) -> Result<(), Error> {
625:     // The final sumcheck continues the opening transcript after rho; it does not start a new one.
626:     let mut t = Transcript::resume(hash, p.state);
627:     let lambda = t.scalar_k(ROW_CLAIMS, &claims_bytes(claim, rhs2));
628:     let (current, r) = final_rounds(&mut t, certificate, claim.add(rhs2.mul_qm31(lambda)))?;
629:     hook.note(Phase::QueryPart(5, 1));
630:     let (eq, digits) = equality_tables(&r);
631:     hook.note(Phase::QueryPart(5, 2));
632:     let f_at = final_message_at(final_message, &eq)?;
633:     hook.note(Phase::QueryPart(5, 3));
634:     let weights = Weights::new(p.variant, &p.semantic_alpha, &p.z)?;
635:     let w_at = weights.mle_at(&p.alpha[..2], p.kappa, &eq, &digits)?;
636:     hook.note(Phase::QueryPart(5, 4));
637:     #[cfg(feature = "final-pair-expansion")]
638:     let q_at = query_weight_mle_pairs(p, geometry, &r)?;
639:     #[cfg(not(feature = "final-pair-expansion"))]
640:     let q_at = query_weight_mle(p, geometry, &r)?;
641:     hook.note(Phase::QueryPart(5, 5));
642:     let combined = w_at.add(E::from_qm31(q_at.mul(lambda)));
643:     if f_at.mul(combined) != current {
644:         return Err(Error::Relation);
645:     }
646:     Ok(())
647: }
648:
649: /// The six rounds of the final sumcheck: the running claim and the six challenges.
650: #[inline(always)]
651: fn final_rounds<H: Digest32>(t: &mut Transcript<H>, certificate: &[u8], start: E) -> Result<(E, [K; 6]), Error> {
652:     let mut current = start;
653:     let mut r = [K::ZERO; 6];
654:     for b in 0..6 {
655:         let bytes = &certificate[64 * b..64 * b + 64]; let c0 = match
656:                  E::from_le_bytes(&bytes[..32]) { Some(v) => v, None => return Err(Error::Parse) }; let c2 = match
657:                  E::from_le_bytes(&bytes[32..]) { Some(v) => v, None => return Err(Error::Parse) };
658:         r[b] = t.scalar_k(ROW_ROUND + b as u8, bytes);
659:         // s(0) + s(1) = 2 c0 + c1 + c2 is the running claim.
660:         let c1 = current.sub(c0).sub(c0).sub(c2);
```

Status: target not yet established.

## Final phase-1 handoff

Status: target not yet established.

Source facts established: computed row-33 pair and oracle order at Rust
`one_tx.rs:627,674–679` and `transcript.rs:19–39`; current submitted-message
read at `AspisOneTxDecision.lean:95–101`; fixed-message protocol obstruction at
`AspisRows40Protocol.lean:169,191–210`. The inventory gives every local declaration,
source hash and reverse-import counts. The proposed causal runner ignores pf 33
and retains one internal transcript row 33, the same carriers and both top RHSs.

Nothing was proved or compiled. In particular c=0, first-prequery follow,
no-third-route, rejected-suffix transport, source refinement and the target
remain open. Phase 2 after lead review: implement the pure erased-byte reader;
prove causal execution, ignored-slot and budgets; adapt checks and effective-run
bridges; prove prior-query/cached-answer charge transport; rebuild joins and both
top model theorems; one axioms audit and one coherent final replay. No Rust change
is proposed and no contradiction of the lead's decided fix was found.

Status: target not yet established.

## Lead review (zk-11, 15 November 2026)

Accepted as the phase-2 design: submitted slot 33 is dead input; the verifier's sampler derives the row-33 message from the erased prefix (`read33Bytes`, `derived33`) inside a local causal runner (`ProtocolR33`, `rowsR33`); the decision makes no second lambda read; budgets 136 and 975 and the right-hand sides of both top theorems unchanged; old identities kept under OLD names. The per-decoded-row charging alternative stays rejected.

Rulings:
1. Risk 3 (rejected-suffix transport) is not introduced by R33. The OLD model already runs all 40 rows on inputs the Rust abandons earlier (for example the boundary checks before row 33), and failureMass counts only accepted runs, so an over-executed rejected suffix enters the model theorem only through the call budgets, which are proved separately. R33 must not make this worse: the fallback `claimsMessage 0 0` must make no extra prover call, must stay inside 136, and must force rejection. The transport of rejected executions to the Rust stays on the refinement plan (ASPIS-REFINEMENT-PLAN-20261114.md), not in this lane.
2. The model describes the deployed packed path (`verify_hooked`, Merkle last) and the two-fold schedule only. `verify_with_certificate` and the one-fold variant are out of scope; say so in each changed module header.
3. No hypothesis about the prover's row-33 queries may appear in any changed statement. The case "P queries the row-33 absorb address (or the squeeze/advance) before the verifier" is proved, not assumed; if it cannot be, stop and report.
4. Phase 2 runs in stages with a lead review after each: 2a = jobs 1 and 2 (reader with erasure invariance and typed agreement; causal runner, first-33 agreement, ignored-slot theorem, 136/975 budgets). 2b onward only after the 2a review.

Status: target not yet established.
