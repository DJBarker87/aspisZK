# Round 76 — producing-prefix source-fact STOP

The producing-prefix attachment and queried-or-Collision are NOT established.
This is the requested STOP at an exact missing necessary source fact, before
introducing any new premise. Obligation 8 remains OPEN; obligation 4 remains
DONE (Round64, lead accepted). Client pin aee17fea8c4c1a015fe04de70cef1a283be2519e.
Initial fetch/merge fast-forwarded 27fc68f0b9d to origin cdfa07481ce. Read the
complete /Users/dominic/ZK/AGENTS.md, Round55's thirteen obligations and the
round-75 lead review in RR-LEAN-ROUND21.md. New files only, except the requested
Round76 append to RR-LEAN-20261116.md.

## Exact first missing source fact

`AspisRR.Round76.CodeRow0BeforeChallenge code` (new Lean file:22) states:
for every seed, statement x, starting history h and completed oracle H, every
actual read `(challengeInput s,v)` at local index i has a strictly earlier
actual read of `semanticStartAddress x c1` for some c1. The latter is exactly
`RawTranscriptFrameBytes.publicInit x.pubBytes c1`. Both reads belong to the
SAME call's evaluated Program, including cache hits and rejected calls.
The quantifiers and complete definitions are reproduced below.

This is only the FIRST necessary row-zero receipt of the requested attachment.
It is deliberately weaker than the whole attachment, and is not offered as
its replacement: the existential c1 still needs identification with the actual
C1, and merely having an initialization read does not derive s from its answer.
The connected row0/26/31 progression, all eight Q22 squeeze states and their
producing reads are still needed. STOP occurs already at this earlier receipt;
no theorem assumes this Prop or adds it to HonestCodeWellFormed3.

Guards, all without Prop hypotheses:
- row0_violator (:28): the nonempty singleton challenge log violates the fact.
- row0_satisfier (:47): initialization followed by a challenge satisfies it,
  for arbitrary states. This is intentionally NOT a chained-state satisfier.
- start_ne_challenge (:34): initialization and challenge addresses differ by
  length (initialization >=75 bytes; challenge 33), so the satisfier has no
  hidden address-separation premise.
- code_violator (:68): unprefixedCode is a genuine Program.ask at challengeInput
  with no prior reads, hence violates CodeRow0BeforeChallenge.
- old_honest_allows (:77): this code satisfies HonestCodeWellFormed3 at ALL
  histories, seeds and completed oracles because its returned private run is
  empty. Thus that predicate ALONE does not imply the source fact.
- code_satisfier (:87): Round49.emptyCode satisfies the quantified code Prop;
  Round68.honest_satisfier independently establishes its old honest predicate.
  The nonempty log satisfier guards against relying only on empty examples.

All parameters are DATA. No source, contract, event, probability or trust
hypothesis was added. These six theorems are local MODEL diagnostics, not
source refinements, accepted-context counterexamples or security conclusions.
In particular unprefixedCode has not been shown to satisfy the chronological
provider/log or conditional joint law. We do NOT claim non-implication from
all retained accepted premises together. Its returned replay log is empty,
whereas its actual Program has one read; that is an explicit limit of this
witness. No actual pinned client counterexample is alleged.

## Statement audit and source attachment still owed

HonestCodeWellFormed3 = (Round50.HonestCodeWellFormed AND RootsBuilt) AND
SavesStructured. Those bodies quantify over the returned private run, saves,
completed trees and received roots. None supplies ordinary transcript-state
progression. Provider/log conformance and joint law concern the same replay,
log and distribution; neither states the row0/26/31 recurrence. The separate
SourcePathsFixed is not one of the permitted retained premises, and its old
consumer requires two common-shape recorded paths; it is not silently added.
Round73's actual verifier row31 read is retained; it says nothing about the
other call's producing transcript. No existing theorem deriving the missing
receipt for the code parameter was identified. This is a proof/source-interface
STOP, not a proof that the full accepted obligation is false.

Read-only source check at the CLIENT pin:
- crates/aspis-r1-cost-probe/src/r1_wire.rs:311-337: SemanticTranscript::new
  hashes DOMAIN, zero, LE32 public-byte length, public bytes and C1; the ordinary
  step absorbs the previous state, then squeezes/advances the absorbed state.
- crates/aspis-r1-cost-probe/src/transcript.rs:7-12: Transcript::new retains the
  semantic state together with the variant tag in its reseed input; :19-24
  retains the absorb/squeeze/advance chain; :38 onwards implements eight pairs.
- crates/aspis-r1-cost-probe/src/prover.rs:445-465: initializes that opening
  transcript from sem.transcript.state(), continues rows27-30, calls queries31.
These observations motivate the missing source attachment but do not discharge
it for arbitrary model code, retries, or the simulated program.

The X20 source audit agrees: UnifiedSampler.samp row0 calls PublicInitFrame;
row26 uses DuplexSamplers.reseeded with the advance state in its tag reseed;
row31 uses QuerySamplerBridge.sampler after absorb. All are model definitions,
not producing-prefix conformance of our code parameter. Exact inspected host
paths and SHA256s are in RR-LEAN-ROUND76-INPUTS.json. No emitted Lean was used
or modified, so no emitted-code hash/refinement credit is claimed.

## Validation

Smallest changed module only: AspisRR76PrefixSourceStop. Both attempts passed;
the second source removed the satisfier's unnecessary separation restriction
by proving frame-length separation. No unchanged replay ran.

| attempt in W/receipts | source revision | exit | wall s | peak RSS KiB | swap |
|---|---|---:|---:|---:|---:|
| rr-r76-prefix-1 | 55178757224 | 0 | 1.67 | 4430260 | 0 |
| rr-r76-prefix-2 | 92d690c2260 | 0 | 1.68 | 4433104 | 0 |

Complete raw receipts: RR-LEAN-ROUND76-COMPILES.json. Final source SHA256
**a1cc525b421b8c61b0a7ba5d6ea719fcceb9a520d0023838cf76814031cf1443**.
The second wrapper printed source_revision=local-source because the remote
lane is not a git checkout. The exact uploaded source hash matches committed
92d690c22601885879b54c717adf32a41e04418d; the collector records that mapping
explicitly rather than rewriting the raw receipt or rerunning unchanged code.

Each compile: checked W/p0/HOLD (absent) immediately before launch, wrapper
checked again; FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash
W/p0/rr/rr50-compile.sh AspisRR76PrefixSourceStop REV. Per-module command:
lean -j1 -M7000 -DElab.async=false -o objs-x20/MODULE.olean.new src/MODULE.lean;
then rename. One capped scope at a time, MemoryHigh=6GiB, MemoryMax=8GiB,
MemorySwapMax=0. Raw admission, limits, peak, memory events, time, status,
command and full LEAN_PATH are retained. No memory pressure. X20 rr/objs-x20
first, then the recorded rebuild roots, x20/joint/out and x20/aeneas-objs;
no retired overlays, copied object tree or unbound R-BIND imports. Existing
objects reused by reference; lane footprint 54MiB, under 3GB. New-file rename
for host replacements; no deletion. All final axioms are subsets of
[propext, Classical.choice, Quot.sound], with exact output in the receipts.
No external axiom, new axiom, prohibited reduction primitive or extra limit.
No package-wide replay, Aeneas, SBF, Rust, runtime, arithmetic gate or wallet
operation. Landing tool hygiene receipt: RR-LEAN-ROUND76-LANDING.json.

Out of scope: obligations 9–13; joins (2) and (3); the endpoint. No count or
metric change: Round75's count retains +Q_S, honest sampler work. Next action
requires the lead's promised decision on source transcript progression in the
honest-code interface; even approving row0 receipt alone will not finish the
full attachment. No assumption has been strengthened in this round.
Status: target not yet established.

## Complete compiled statements, definitions and proofs

The following exact source reproduces all six complete statements, including
namespace opens and data binders (file:line references above).

```lean
import AspisRR68SavesStructured

/-! First missing source fact for the producing-prefix attachment. This is
NOT added to HonestCodeWellFormed3 or assumed by a transport theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round76
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance

/-- Necessary row-zero receipt, deliberately weaker than the full chained
state attachment. The log is THIS call's actual Program reads, not history,
annotations, or a freely supplied path. Includes cached and rejected reads. -/
def Row0BeforeChallenge (x : Public) (log : List (Bytes × State)) : Prop :=
  ∀ (i : Nat) (s v : State), log[i]? = some (Fixed.challengeInput s,v) →
    ∃ (j : Nat) (c1 w : State), j < i ∧
      log[j]? = some (Fixed.semanticStartAddress x c1,w)

/-- Exact source attachment still owed by the code parameter. No conclusion
about Collision, queried, acceptance, or a probability law is assumed. -/
def CodeRow0BeforeChallenge {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H,
    Row0BeforeChallenge x (eval (complete h.table H) (code seed x h)).1

/-- Nonempty local violator: a real challenge read with no producing prefix. -/
theorem row0_violator (x : Public) (s v : State) :
    ¬ Row0BeforeChallenge x [(Fixed.challengeInput s,v)] := by
  intro good
  obtain ⟨j,c1,w,lt,_⟩ := good 0 s v rfl
  omega

theorem start_ne_challenge (x : Public) (c1 t : State) :
    Fixed.semanticStartAddress x c1 ≠ Fixed.challengeInput t := by
  intro eq
  have len := congrArg List.length eq
  simp only [Fixed.semanticStartAddress,Fixed.challengeInput,
    AspisR1.RawTranscriptFrameBytes.publicInit,List.length_append,
    List.length_singleton,bytes_length] at len
  have domain : AspisR1.RawTranscriptFrameBytes.semanticDomain.length = 38 := rfl
  rw [domain] at len
  omega

/-- Nonempty local satisfier. This guards ONLY the missing row-zero receipt;
it deliberately makes no assertion that s is derived from that receipt. -/
theorem row0_satisfier (x : Public) (c1 w s v : State)
    :
    Row0BeforeChallenge x
      [(Fixed.semanticStartAddress x c1,w),(Fixed.challengeInput s,v)] := by
  intro i t a hit
  cases i with
  | zero =>
    have eq := congrArg Prod.fst (Option.some.inj hit)
    exact False.elim (start_ne_challenge x c1 t eq)
  | succ i =>
    cases i with
    | zero => exact ⟨0,c1,w,by omega,rfl⟩
    | succ i => simp at hit

/-- Actual oracle Program, not a frame-address independence example. Its
returned private run is empty; provider/log conformance is NOT claimed. -/
def unprefixedCode (s : State) :
    Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .ask (Fixed.challengeInput s) fun _ =>
    .done (Round47.replay x h ⟨[],[],none⟩)

theorem code_violator (x : Public) (s : State) :
    ¬ CodeRow0BeforeChallenge (unprefixedCode s) := by
  intro good
  exact row0_violator x s s
    (good () x Provenance.empty.history (fun _ => s))

/-- HonestCodeWellFormed3 alone checks the returned private run. This shows
non-implication from that predicate ALONE, not from the provider/joint-law
premises together, and is not an accepted-context counterexample. -/
theorem old_honest_allows (s : State) :
    Round68.HonestCodeWellFormed3 (unprefixedCode s) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro seed x h H
    exact Round54.honest_satisfier.1 seed x h H
  · intro seed x h H
    exact Round54.honest_satisfier.2 seed x h H
  · intro seed x h H
    exact Round68.honest_satisfier.2 seed x h H

theorem code_satisfier : CodeRow0BeforeChallenge Round49.emptyCode := by
  intro seed x h H i s v hit
  simp [Round49.emptyCode,eval] at hit

#print axioms start_ne_challenge
#print axioms row0_violator
#print axioms row0_satisfier
#print axioms code_violator
#print axioms old_honest_allows
#print axioms code_satisfier
end AspisRR.Round76
end
```
