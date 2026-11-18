# Round 120 — obligation 10 alias-mass design (18 November 2026)

DESIGN deliverable. Obligation 10 remains OPEN. Status: target not yet established.
Merged origin/future-version FIRST: fetch exit0, fast-forward a33023c3ae7 to
9a165e82f54, merge exit0. Read /Users/dominic/ZK/AGENTS.md completely, worktree
rules, Round55's thirteen obligations and Round119's lead review in
RR-LEAN-ROUND21.md. Client pin: aee17fea8c4c1a015fe04de70cef1a283be2519e.
Only new Lean/record files and the expressly authorized master-record append.
No client, emission, imported model, or previous proof is changed.

## Exact event and mass target

Keep Round56.ReuseAt and Round56.Reuse unchanged. ReuseAt z id a means an
actual honest LEAF commit at address a, instance different from id, at its
absolute first read in z.1. That first definer can subsequently be consumed
from cache. Same-instance repeated occurrences, ordinary/node definers and
SHA output collisions are not alias events by this definition.

Reuse D z existentially binds the actual parsed proof, decoded q, historical
candidate kind/call, completed instance id and tree; one of its 22 parsed leaf
addresses satisfies ReuseAt. Reuse alone has NO acceptance conjunct and NO
assertion that that particular parsed address is a leaf of that particular
completed build. Do not silently replace this event by a generic provenance
Reuse, by DuplicateHonestLeaf, or by a well-authenticated variant.

For the SAME T = VisitTrace.experiment used by Round119, let z be its
materialized observation; let A(z) be RootSplit.ReusedAccept on its projection
and the fixed coins, and C(z) be Round56.Collision iv Q z. All probabilities
below must integrate BOTH the honest prover coins and the shared lazy oracle,
with the same sampler/code/provider law; fixing the salt coins and averaging
only SHA answers is insufficient. The unchanged desired charged-event target
is Pr[Reuse D z] <= epsilonAlias. A sufficient target for the accepted
inclusion, if the lead chooses to use it, is the explicitly different
Pr[A(z) AND Reuse D z AND NOT C(z)] <= epsilonAlias; C is charged separately.
Neither target is proved here. A bound for the accepted version alone must
not be reported as a bound for unqualified Reuse.

Define the salt entropy parameter by a CONDITIONAL point-mass cap
rho_addr = 2^(-h_addr), not by the 32-byte encoding length. For an ideal finite
salt carrier S, rho_addr = 1/|S| if fixed-width address equality implies salt
equality and every eligible new coordinate has the uniform conditional law.
More generally use the actual maximal address fiber probability rho_addr;
noninjective encodings require their fiber loss. Full tag and fixed payload
width must be retained. No independence of payload and salt is needed for the
implication equal address => equal salt at equal source widths.

Enumerate fresh prover salt-derivation coordinates chronologically BEFORE
selecting the accepted candidate. Let B be a deterministic upper bound on
the number of eligible distinct coordinates in the WHOLE budgeted experiment,
including hidden builds, aborted retries and other instances. Let M be a
proved bound on eligible cross-instance unordered pairs; always
M <= choose(B,2) once that finite enumeration is proved. Pairs can be excluded
by distinct source tags/widths. One pair is charged at its later fresh draw;
previous salts may already be public. Saves/re-reads of one draw do not create
new coordinates. A repeated source coordinate mapped to two instance ids
needs an instance/coordinate transport or a separately charged failure.

The precise proposed campaign envelope is

    epsilonAlias(Q_H,Q_S,K; M,h_addr,delta_derivation)
      = delta_derivation + M(Q_H,Q_S,K) * 2^(-h_addr)
      <= delta_derivation + choose(B(Q_H,Q_S,K),2) * 2^(-h_addr).

The Lean def epsilonAlias B rho delta records the latter UNCLIPPED envelope;
a probability may additionally be clipped at 1. delta_derivation bounds failure
of a coupling to the fresh-coordinate law (including repeated/prequeried
salt-derivation inputs if not ruled out). It is zero only after a proof rules
out those failures. No numeric delta or rho is installed.

This notation exposes a missing count, rather than asserting that the
existing budgets determine B. Q_H bounds adversarial hashCalls; Q_S counts
sampler reads. They enter any derivation-input prediction term and the domain
of the count policy. Neither counts all honest private leaf draws. k is
Round71.k: saving-call occurrences for ONE selected id at its cut. k <= K
bounds the coverage inventory by 264*K, not the total private leaf population
and not its cross-instance pairs. In particular B=264*K, M=22*K,
M=(Q_H+Q_S+1111)*K, k=1, and a Q_S=0 simplification are NOT established.
With current interfaces the only general numerical envelope claimed is 1;
no nontrivial expression solely in Q_H,Q_S,K is justified. A campaign
salt-coordinate/attempt budget (e.g. from Q_P, entered retries and source tree
sizes) or a new proved selection/count argument must supply B or M. Repeated
roots/instances remain in that enumeration. No post-selection 22-pair union
bound is substituted for the chronological pre-selection population.

## Which randomness, and why K2/E1'' do not close it

Reuse matches unhashed LEAF addresses [0x10, tree tag] ++ payload ++ salt32.
It charges the honest prover's private leaf salts, ultimately its OS-provided
leaf_salt_seed and the actual domain-separated derivation with attempt binding,
nonce, tree tag and index. It does not charge the later leaf hash answer.
Read-only source checks at aee17fea8c4:
state_only_entropy.rs:343-369 samples three blocks and rejects zero blocks;
:383-407 samples the private entropy and leaf-salt seed for a preselected
public nonce and rejects zero blocks;
:683-729 shows domain/tag/index/seed salt derivation;
:791-808 shows the Pool-v1 digest-based derivation. Paths are under
crates/aspis-prover/src/. These are inspected source facts, not refinements
or proofs of the production conditional probability law.

HW-SPEC K2 (:12-15) specifies independent uniform canonical eight-M31-limb
FIELDS from rejection sampling: for that law |S|=(2^31-1)^8 and
rho=1/(2^31-1)^8, h=8*log2(2^31-1). This is a symbolic candidate, NOT a proof
that derived prover leaf salts have that law. E1'' (:163-185) specifies a fresh
base and eight independent 192-bit URL-safe seeds for create_with_seed nonce
accounts, independent of prover private entropy. It does not turn a nonce
address into an independent leaf salt. Its approximately (8*Q_P)^2/2^193
campaign key-collision term plus address-hash term is not rho_addr.
R1/P1/O2/O5 require new attempt reservations and randomness, without proving
the induced leaf-salt distribution. Deterministic expansion from one seed is
not independent OS sampling per leaf. Even a unique input needs a proof that
it is unqueried, or a charged prediction case, before a random-oracle output
law applies. Existing Round67's named pending
HW_SPEC_K2_E1pp_AdaptiveSaltMinEntropy is retained, not discharged or assumed.
Never assume 2^-256; neither a 32-byte salt, an OS seed nor SHA naming proves it.

## Directly proved in AspisRR120AliasDesign.lean

All results are mathematical/authored-model results, NOT source refinements,
sampler conformance, alias mass, or an endpoint. Full statements are reproduced
below with the source. In particular no theorem assumes SaltFreshness or
AdaptiveSaltMinEntropy.

- saltFreshness_satisfier: the abstract finite uniform kernel satisfies the
  explicitly defined conditional uniform-law Prop, for any context type.
- saltFreshness_violator: the Fin 2 point-mass kernel violates that Prop.
- minEntropy_satisfier: the uniform kernel satisfies the weaker named
  conditional point-mass Prop at rho=1/card(A).
- minEntropy_violator: constant Fin 2 salts violate it at rho=1/2.
- ideal_pair_mass: two independent uniform finite salts agree with mass
  1/card(A), via Round101.independent_mass; no numeral enumeration.
- leafRead_save: an actual Round56.LeafRead at a listed call implies the
  unchanged Round67.HonestSave. Premises are precisely the call-list lookup
  and LeafRead receipt, not a sampler or conclusion-bearing field.
- reuseAt_owner_duplicate: ReuseAt z id address plus a listed actual owning
  LeafRead with that id/address implies DuplicateHonestLeaf z. Every premise
  is receipt data or the named event; there is no independence, freshness,
  coverage, uniqueness or source assumption. This is a deterministic local
  consequence, not the missing universal accepted-event attachment.

The witnesses make the missing sampler fact falsifiable and satisfiable.
The abstract context for its production instance must contain the COMPLETE
pre-draw information, including earlier salts, attempts, aborts and the
scheduler, with positive-mass conditioning. An unused abstract context type
is not evidence that a real prefix has this law. Uniform marginals alone
allow identical repeated salts and therefore do not suffice. Normalization
and nonnegative weights must come from the actual probability semantics;
the Prop does not manufacture a probability law for arbitrary callbacks.

## Transfer of rounds 100-119 and STOP list

1. Round102.presample_cell/presample_distinct and prefill_law provide GENERIC
   lazy-oracle averaging and background integration. Round101's repeated
   coordinate diagnostic is directly relevant. Transfer them to the actual
   salt source only after identifying its fresh coordinates and proving the
   coin/kernel transport. Round102's Q22 scanner theorem itself concerns
   challenge outputs, not prover salts; its 22-subset kernel cannot be reused.
2. Round105-110 prefix selectors show how to select before a fresh answer.
   Orient alias comparisons at the later salt draw and fix the earlier
   cross-instance address inventory at that cut. A terminal accepted witness
   cannot be treated as an independent fixed target. The SHA-read prefix must
   be extended/transported to coin-draw cuts; this is currently missing.
3. Round104's chronological disintegration is the template for positive-mass
   prefix averaging. Its current cuts are oracle reads; OS coin draws and
   salt derivation calls need their own indexed law/transport, not relabeling.
4. Round116 per-index reasoning transfers as a method: conditional mass at
   the next fresh salt <= earlier eligible targets * rho_addr. Prove the
   salt/address fiber cap and the finite prefix inventory first. The existing
   EarliestEligible gate, Q22 all-eight freshness and coverage kernel do not
   imply this alias bound.
5. Round117/119 sums show how to integrate a prefix-local bound and a
   pointwise count. For aliases the count is eligible SALT PAIRS, not
   gateCount, and 1111 verifier reads do not bound private prover draws.

STOP at the following precise missing items; none is an assumed premise of
new Lean results:

- Instantiate AdaptiveSaltMinEntropy (the weak Prop in the source below) for
  actual positive-mass pre-draw histories, or establish a coupling with an
  explicitly bounded delta_derivation. SaltFreshness is a stronger sufficient
  idealization, also stated as a Prop with a satisfier and violator. Include
  zero rejection, exhaustion, seed reuse, prior derivation queries, retries,
  source entropy and public nonce/key dependencies. K2/E1'' alone do not do it.
- Attach every honest owning save to its fresh salt coordinate and actual
  source width; equal full leaf addresses must imply equal represented salts.
  Different instance ids must give distinct coordinates, or charge the exact
  coordinate-reuse event. Repeated same-instance saves must not be resampled.
- Prove the SAME Reuse witness has an actual owner read when it is used by
  the accepted proof, or an explicit collision/other charged alternative.
  Round90 accepted_witness_composition authenticates a selected build; using
  its existence for arbitrary existential id/tree witnesses is not automatic.
  To bound raw Reuse instead, prove a raw-event attachment; no acceptance
  restriction may be silently added to the target.
- Supply the finite campaign B or cross-instance pair count M from actual
  budgets. Q_H,Q_S,k/K alone currently supply no such theorem. If a tighter
  selected-target argument avoids B, prove its prefix selection and counts.
- Prove salt-draw chronological disintegration, per-index fiber bound and sum
  on the SAME joint coin/oracle experiment, including aborted and cached paths.

No false-obligation STOP is claimed. This is the authorized design STOP, with
missing target facts exposed. Obligations 11-13, joins (2)/(3), the endpoint
and Rust conformance are OUT OF SCOPE. The duplicate implication does not
close obligation12's mass. Obligation4 remains DONE at Round90's accepted
conditional authored operational-model scope.

## Validation and receipts

RR-LEAN-ROUND120-RECEIPTS.json retains exact commands, source hashes/revisions,
LEAN_PATH, logs, limits, admission and resources for every attempt. HOLD was
checked immediately before every launch and by rr50-compile.sh. One capped
scope at a time: MemoryHigh=6GiB, MemoryMax=8GiB, MemorySwapMax=0; lean -j1
-M7000 -DElab.async=false. Focused module only; imports reused by reference
from the X20 path, no copied object tree, no package/manifest/Rust replay.
Attempt1 failed on reserved binder syntax and is retained. Attempt2 passed;
the added weaker min-entropy Prop and witnesses required attempt3 on the final
source. This is a source-change rerun, not an unchanged regression. No emitted
source/object was used directly; emission hash validation was not needed.
Final attempt rr-r120-design-3: exit0, wall3.13s, peak RSS4440700KiB, swaps0,
source revision b057bde42ba70e6cab1db72631bf8cf64bb7b8c4, source SHA256
3470a507b893f0e90835827ab1c8a0526d7108ed875efba0bd031853ecca8371.
Final axioms for EVERY new theorem are exactly
[propext, Classical.choice, Quot.sound]; no external contract hypotheses.
Landing review is recorded separately in RR-LEAN-ROUND120-LANDING.json.

## Full final source (line references correspond to this file)

```lean
  1: import AspisRR67DuplicateHonestLeaf
  2: import AspisRR101RepeatedCoordinates
  3: 
  4: /-! Obligation 10 design only. No salt law or source attachment is assumed. -/
  5: set_option autoImplicit false
  6: noncomputable section
  7: namespace AspisRR.Round120
  8: open FS FS2 AspisV8PairedCommitment
  9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
 11: open AspisRR.Repaired AspisRR.VisitTrace
 12: open PVSim.Round23 PVSim.Round23.Provenance
 13: attribute [local instance] Classical.propDecidable
 14: 
 15: /-- Unclipped campaign envelope. B counts fresh salt coordinates, NOT openings
 16: or repeated saves. delta charges failure of the fresh-derivation coupling. -/
 17: def epsilonAlias (B : Nat) (rho delta : ℚ) : ℚ :=
 18:   delta + (Nat.choose B 2 : ℚ) * rho
 19: 
 20: /-- Missing target fact: the next *new* prover salt coordinate, conditioned on
 21: its entire pre-draw context, has the uniform law. Prefix must include past
 22: salts, oracle history, retry decisions and the adaptive scheduler. Cached
 23: re-reads are not new coordinates. This is a Prop, not an installed premise. -/
 24: def SaltFreshness {P A : Type} [Fintype A] [Nonempty A]
 25:     (law : P → (A → ℚ) → ℚ) : Prop :=
 26:   ∀ context score, law context score = mean score
 27: 
 28: theorem saltFreshness_satisfier {P A : Type} [Fintype A] [Nonempty A] :
 29:     SaltFreshness (fun (_ : P) (score : A → ℚ) => mean score) := by
 30:   intro _ _; rfl
 31: 
 32: /-- Even a uniform marginal cannot justify a cached/repeated coordinate:
 33: its conditional law can be point mass. Concrete point-mass violator. -/
 34: theorem saltFreshness_violator :
 35:     ¬ SaltFreshness (fun (_ : Unit) (score : Fin 2 → ℚ) => score 0) := by
 36:   intro h
 37:   have bad := h () (fun a => if a = 0 then (1 : ℚ) else 0)
 38:   norm_num [mean, Fin.sum_univ_two] at bad
 39: 
 40: /-- The weaker pending K2/E1pp target: conditional point-mass bound.
 41: No law satisfying it is assumed by any theorem in this file. -/
 42: def AdaptiveSaltMinEntropy {P A : Type} [DecidableEq A]
 43:     (law : P → (A → ℚ) → ℚ) (rho : ℚ) : Prop :=
 44:   ∀ context a, law context (fun b => if a = b then 1 else 0) ≤ rho
 45: 
 46: theorem minEntropy_satisfier {P A : Type} [DecidableEq A]
 47:     [Fintype A] [Nonempty A] :
 48:     AdaptiveSaltMinEntropy (fun (_ : P) (score : A → ℚ) => mean score)
 49:       (1 / (Fintype.card A : ℚ)) := by
 50:   intro context a
 51:   simp [mean]
 52: 
 53: theorem minEntropy_violator :
 54:     ¬ AdaptiveSaltMinEntropy (fun (_ : Unit) (score : Fin 2 → ℚ) => score 0)
 55:       (1 / 2) := by
 56:   intro h
 57:   have bad := h () 0
 58:   norm_num at bad
 59: 
 60: /-- Symbolic ideal two-draw kernel; no assertion that real prover salts are
 61: such draws, nor that the SHA output has 256 uniform bits. -/
 62: theorem ideal_pair_mass {A : Type} [Fintype A] [Nonempty A] :
 63:     mean (fun x : A => mean (fun y : A =>
 64:       if x = y then (1 : ℚ) else 0)) = 1 / (Fintype.card A : ℚ) :=
 65:   Round101.independent_mass
 66: 
 67: /-- A real owning read is a structured honest save in its completed call. -/
 68: theorem leafRead_save (z : Round56.Observation) (k : Nat)
 69:     (v : Invocation SRun) (event : Nat) (t : Tree) (l : Leaf)
 70:     (atCall : z.2.2.2[k]? = some v) (read : Round56.LeafRead z v event t l) :
 71:     Round67.HonestSave z.2.2.2 t l := by
 72:   obtain ⟨fallback,pole,commit,origin,atEvent,_,_⟩ := read
 73:   refine ⟨v,List.mem_of_getElem? atCall,fallback,pole,commit,origin,?_⟩
 74:   exact List.mem_of_getElem? atEvent
 75: 
 76: /-- Direct deterministic consequence: once the selected address has an
 77: actual same-instance owning read, ReuseAt supplies a second honest save at
 78: a different instance. No probabilistic or sampler hypothesis. -/
 79: theorem reuseAt_owner_duplicate (z : Round56.Observation) (id : CommitmentId)
 80:     (address : Bytes) (k : Nat) (v : Invocation SRun) (event : Nat)
 81:     (t : Tree) (l : Leaf) (atCall : z.2.2.2[k]? = some v)
 82:     (read : Round56.LeafRead z v event t l)
 83:     (owner : l.instanceId = id) (addr : l.address = address)
 84:     (reuse : Round56.ReuseAt z id address) : Round67.DuplicateHonestLeaf z := by
 85:   obtain ⟨j,w,e,u,m,atW,readW,different,same,_⟩ := reuse
 86:   refine ⟨t,u,l,m,leafRead_save z k v event t l atCall read,
 87:     leafRead_save z j w e u m atW readW,?_,addr.trans same.symm⟩
 88:   intro eq
 89:   have ids := congrArg (fun c : CommitmentId × Tree × Nat => c.1) eq
 90:   exact different (ids.symm.trans owner)
 91: 
 92: #print axioms saltFreshness_satisfier
 93: #print axioms saltFreshness_violator
 94: #print axioms minEntropy_satisfier
 95: #print axioms minEntropy_violator
 96: #print axioms ideal_pair_mass
 97: #print axioms leafRead_save
 98: #print axioms reuseAt_owner_duplicate
 99: end AspisRR.Round120
100: end
```
