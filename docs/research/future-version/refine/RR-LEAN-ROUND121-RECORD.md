# Round 121 — STOP: conditional salt-law implication is false as stated

Status: target not yet established. The requested derivation is NOT delivered.
The binding false-obligation rule is invoked for the pointwise conditional
claim; no model/event/quantifier was weakened. Obligation 10 remains OPEN.

Read /Users/dominic/ZK/AGENTS.md in full, including security sections 1–8;
Round55's thirteen-item list; and the entire Round120 lead review and its
18-Nov correction in RR-LEAN-ROUND21.md:7705-7719. Merged origin/future-version
FIRST: fetch exit0, merge exit0, merge commit 9a4fb9d6851, target 8e7b29e2e1a.
Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e. New files only,
except the authorized Round121 append to the master record. Rust, emission,
old proofs, source events and prior predicates are unchanged.

## What the pin actually draws

Path: crates/aspis-prover/src/state_only_entropy.rs, at the client pin.
The 96-byte entry point, lines 349-357, reads:

```rust
let mut bytes = Zeroizing::new([0u8; 96]);
entropy.fill(bytes.as_mut())?;
// ...
let mut leaf_salt_seed = Zeroizing::new([0u8; 32]);
// ...
leaf_salt_seed.copy_from_slice(&bytes[64..]);
```

The preselected-public-nonce entry point, lines 391-398, reads:

```rust
let mut bytes = Zeroizing::new([0u8; 64]);
entropy.fill(bytes.as_mut())?;
let mut field_mask_entropy = Zeroizing::new([0u8; 32]);
let mut leaf_salt_seed = Zeroizing::new([0u8; 32]);
field_mask_entropy.copy_from_slice(&bytes[..32]);
leaf_salt_seed.copy_from_slice(&bytes[32..]);
if *field_mask_entropy != [0; 32] && *leaf_salt_seed != [0; 32] {
```

Thus the seed itself is **32 bytes, w=8*32=256 bits**; neither 64 nor 96 bytes
is its width. Width was inspected, not inferred from the hash-output name.
Both entry points reject zero blocks (359 and 398) and can abort at 368/406.
E3' is a named ideal provider-draw law, NOT a proof about getrandom or a
uniform law for the returned nonzero, post-rejection seed. A uniform raw seed
has zero probability 1/2^256; a successfully returned seed has zero probability
zero. Source conformance/retry normalization remains separate even if the
conditional-history problem below is repaired.

CoinLawE3 is a Prop-valued def: for EVERY context containing all earlier
draws, attempts, calls and secrets at the seed cut, its conditional expectation
of every seed test equals the uniform mean on Fin(2^w). This expresses both
full-width uniformity and independence from that preceding context. It is
HW-SPEC section13 E3', corrected by the task; K2 concerns note salts and is
not used. The merged HW-SPEC still spells the historical name CoinLawK2;
this file uses the instructed name CoinLawE3. No axiom and no conclusion-
carrying record is introduced. The uniform kernel is a satisfier; point mass
at zero is a violator, with the witness test `if s=0 then 1 else 0`.

## Source shape and exact limit of round 102

Confirmed PE:791-808: validation precedes one attempt-binding digest and one
salt digest. PE:799-808 is:

```rust
let attempt_binding =
    pool_v1_private_attempt_binding_with_digest(hash, &self.precommit_binding, context);
Ok(hash.digest(&[
    LEAF_SALT_DOMAIN,
    &attempt_binding,
    &self.mask_nonce,
    &[tree_tag],
    &leaf_index.to_le_bytes(),
    self.leaf_salt_seed.as_ref(),
]))
```

PE:69 fixes the ASCII salt domain, and 61-64/1118-1129 fix the attempt-binding
domain, precommit/context/descriptor concatenation. The new file mirrors
these exact concatenated bytes with a u32 index and a 32-byte State, and
`saltDraw` re-reads the attempt-binding frame on EVERY iteration, including
cached binding reads. It is the valid-context hash-read body, not a proof of
context validation, entropy generation, or the complete client.

Cross references only, NO imports or objects from the privacy lane:
HonestPrelude.lean at codex/pv-sim-prov-20261117, 48fc248ffae,
`evidence/pv-pmodel-20261118/lean/HonestPrelude.lean`:59-81 (frames),
257 (`saltFrame`), 260 (`saltTrace`). CarrierFacts.lean at 4c8cb2045cb,
`evidence/pv-pmodel-20261118/lean/CarrierFacts.lean`:
`salt_seed_injective` is actually at **95**, not the brief's 43; 43 at that
revision is the index-injectivity proof. The seed-injectivity fact is the
relevant fixed-frame fact; no claim that it was imported or replayed here.

`fresh_salt_presample` applies Round102.presample_cell to the mirrored salt
address, preserving arbitrary continuation/view tests, with its actual
hypothesis `t (saltFrame ...) = none`. E3' at the attempt-seed cut does not
prove that premise at every later conditional salt history. Round102's
8-coordinate domination also needs fresh, distinct reserved coordinates;
it cannot delete already cached salt cells. No freshness conclusion is
installed as a premise of the desired salt theorem.

## Positive-mass finite conditional diagnostic

This is a mathematical kernel diagnostic, not an emitted/source refinement,
a client security counterexample, or an alias/duplicate mass theorem.
It already holds under the ideal full-width seed premise, so strengthening
provider quality cannot by itself prove the requested implication.

Let N=2^w, with salt answers also having N values, and fix one distinguished
seed and two distinct salt coordinates (for two indices). At the seed cut
the seed is uniform and independent of all earlier history. Fix a prior
oracle table in which those two coordinates for the distinguished seed have
answer zero. This table history has positive probability under the uniform
oracle and is independent of the new seed. All other salt cells remain lazy
uniform. Binding-frame reads repeat the same cached binding and do not alter
this kernel. A count of eight reads generously covers the two cached salt
reads, a producing binding read, and both two-read salt iterations.

The exact finite kernel is `outputs s x y`: s,x,y are independent uniform
Fin N variables; output pair is (0,0) when s is the distinguished seed, and
(x,y) otherwise. Unused x,y in the distinguished branch are integrated out.
They are not a new independence premise about derived salts: they are the
two fresh oracle cells on the other branch. The distinguished seed can be
relabeled; the zero output symbol is unrelated to rejecting a zero seed.
This kernel is what lazy sampling gives for two distinct source-shaped
coordinates with those cached values. Source-to-kernel execution transport
is not proved in this file.

Condition on the first output being zero, an allowed past-salt history in
Round120's explicit full pre-draw context. Direct uniform means give:

    h = Pr[first=0] = 1/N + (1-1/N)/N > 0
    j = Pr[first=0 AND second=0] = 1/N^2 + (1-1/N^2)/N
    Pr[second=0 | first=0] = j/h
                            = (N^2+N-1)/(2*N^2-N).

For every N>=32 the last quantity is strictly greater than 1/N + 8/N.
For N=2^256 it is approximately 1/2, whereas the proposed pointwise
conditional cap (even with eight reads) is 9/2^256. The seed was independent
uniform at its draw, but it is not independent uniform after this later
conditioning. `adaptive_minEntropy_failure` refutes the UNCHANGED
Round120.AdaptiveSaltMinEntropy predicate for the normalized conditional
kernel and that cap. No probability-zero context, repeated salt coordinate,
nonuniform initial seed, or assumed desired conclusion is involved.

The expressions reads/2^w and 1/N+reads/2^w can be useful for an UNCONDITIONED
bad-event/coupling bound; they are not automatically bounds conditioned on
every positive-mass later prefix. Conditioning divides by the prefix mass.
This round does not substitute an averaged theorem for the requested one.
A next deliverable should retain a global seed-guess event with an
unconditioned charge and prove the uniform fresh-cell law off that event,
then transport that coupling to the unchanged semantic mass target. A
pointwise statement would instead need an explicitly posterior-dependent
error. Neither replacement is silently adopted here. Retry/abort transport
must additionally distinguish raw fills from accepted entropy.

## Theorems, hypotheses and exact statements

All theorems are finite model/local-helper results. None is a source
refinement or full salt-law discharge. Every full statement and definition
is reproduced verbatim below. Their source locations are:

- `CoinLawE3`: AspisRR121SaltLawDiagnostic.lean:20
- `coinLawE3_satisfier`: AspisRR121SaltLawDiagnostic.lean:23
- `coinLawE3_violator`: AspisRR121SaltLawDiagnostic.lean:27
- `saltDraw`: AspisRR121SaltLawDiagnostic.lean:50
- `fresh_salt_presample`: AspisRR121SaltLawDiagnostic.lean:57
- `outputs`: AspisRR121SaltLawDiagnostic.lean:69
- `history_mass`: AspisRR121SaltLawDiagnostic.lean:88
- `joint_mass`: AspisRR121SaltLawDiagnostic.lean:105
- `history_positive`: AspisRR121SaltLawDiagnostic.lean:134
- `conditional_bound_fails`: AspisRR121SaltLawDiagnostic.lean:143
- `actual_width_conditional_failure`: AspisRR121SaltLawDiagnostic.lean:152
- `conditional_at_zero`: AspisRR121SaltLawDiagnostic.lean:164
- `adaptive_minEntropy_failure`: AspisRR121SaltLawDiagnostic.lean:174

Hypotheses: finite types/decidable equality are mathematical carriers;
`[NeZero N]` means the uniform finite carrier is inhabited; `32<=N` is only
the diagnostic inequality range and is proved for the actual width.
`fresh_salt_presample` retains the explicit table-empty precondition required
by Round102; it is a valid local fresh-cell theorem, not the asked-for law.
There are NO hypotheses on history_mass, joint_mass, conditional_at_zero,
actual_width_conditional_failure or adaptive_minEntropy_failure carrying a
salt law, a posterior bound, a seed-guess mass, or the desired conclusion.
The concrete experiment is defined by nested uniform means and therefore
has the named seed law at its seed cut. Satisfier/violator results do not
establish OS conformance. The source-shape definitions are not assigned
unproved operational equivalence hypotheses.

## Validation and receipts

Every compile used a new attempt, HOLD checked before launch and again by
the wrapper; one 8GiB capped scope at a time, MemoryHigh=6GiB,
MemoryMax=8GiB, MemorySwapMax=0. Exact target for all attempts:
AspisRR121SaltLawDiagnostic.lean. Exact commands, revision, source SHA256,
expanded X20 LEAN_PATH, admission/reservation, resource limits, stdout,
stderr and all #print axioms are in RR-LEAN-ROUND121-RECEIPTS.json.
The final source hash is
`cad4a1d874f8b1fce3ff779d8d1f81f8a1e1ca5b16e403815d8d910b746a1a67`.
The source revision is 93206b731e55846b436840e18feb00c52159d474.

| Receipt W/receipts/ | Source revision | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | ---: | ---: | ---: | ---: |
| rr-r121-diagnostic-1 | 99517b2408b | 1 | 0:04.45 | 4440256 | 0 |
| rr-r121-diagnostic-2 | 77c055bcce4 | 1 | 0:03.53 | 4445396 | 0 |
| rr-r121-diagnostic-3 | 6aead618b80 | 0 | 0:03.64 | 4452324 | 0 |
| rr-r121-diagnostic-4 | b0c4d046017 | 1 | 0:04.02 | 4445316 | 0 |
| rr-r121-diagnostic-5 | 93206b731e5 | 0 | 0:03.97 | 4450188 | 0 |

W=/home/dombarker/project-offloads/future-version-20261111. All invocations
use `FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash W/p0/rr/rr50-compile.sh
AspisRR121SaltLawDiagnostic REV`, whose Lean command is
`lean -j1 -M7000 -DElab.async=false -o ...olean.new ...lean`, with overlay
W/p0/rr/objs-x20 followed by the exact rebuild-x20 final path, by reference.
No retired p0/rr/objs, no privacy-lane objects and no copied object trees.
Unchanged imported dependency objects reused. No full regression, manifest,
Aeneas, emission, Rust, SBF, or heavy arithmetic gate was run.

Attempts1/2 had ordinary symbolic algebra/binder simplification errors;
attempt3 passed. Attempt4 added the exact min-entropy refutation but
encountered elaborator recursion at `congr` on the concrete carrier. It was
restructured into width-generic conditional_at_zero, not rerun with raised
limits; attempt5 passed. Final ten #print axioms are ALL exactly
[propext, Classical.choice, Quot.sound]. No external emission axioms occur.
Failed-attempt diagnostics are retained and are not successful evidence.
No source was changed after the final successful compile.

Out of scope: obligations11–13; joins(2)/(3); the endpoint; Rust conformance.
Obligation4 remains DONE at its Round90 lead-accepted conditional-model scope.
Obligation10 and the requested law derivation remain OPEN/STOP as stated;
the theorem does not justify closing either. Next: lead selection of a
same-experiment global coupling formulation, with raw-fill retry handling.
Status: target not yet established.

## Exact Lean source / statements

```lean
import AspisRR120AliasDesign
import AspisRR102ReservedSampling

/-! Round 121: the requested pointwise conditional conclusion does not follow
from a fresh seed at the attempt cut. This file does not replace that target
by an averaged or good-history statement. All probability kernels are finite. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round121
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

/-- PE:349-357 and 391-397: a 32-byte seed, hence 256 bits. -/
def seedWidth : Nat := 8 * 32
abbrev Seed := Fin (2 ^ seedWidth)
/-- P includes all earlier draws, attempts, calls and secrets at the SEED cut.
This is E3' of HW-SPEC section 13, not the note-salt premise K2. -/
def CoinLawE3 {P : Type} (law : P → (Seed → ℚ) → ℚ) : Prop :=
  ∀ context score, law context score = mean score

theorem coinLawE3_satisfier {P : Type} :
    CoinLawE3 (fun (_ : P) score => mean score) := by
  intro _ _; rfl

theorem coinLawE3_violator :
    ¬ CoinLawE3 (fun (_ : Unit) score => score 0) := by
  intro h
  have bad := h () (fun s => if s = 0 then (1 : ℚ) else 0)
  norm_num [mean, seedWidth] at bad

/-- Source-shape mirror; no dependency on the privacy lane's retired objects.
Cross references: HonestPrelude at 48fc248ffae:59-81,257,260;
CarrierFacts at 4c8cb2045cb:salt_seed_injective (line 95 at that revision).
The index is a Rust u32 and the seed is exactly 32 bytes. -/
def ascii (s : String) : Bytes := s.toUTF8.toList.map fun b =>
  ⟨b.toNat % 256, Nat.mod_lt _ (by omega)⟩
def le32 (i : Fin (2^32)) : Bytes := (List.range 4).map fun j =>
  ⟨i.val / 256^j % 256, Nat.mod_lt _ (by omega)⟩
def bindingFrame (precommit digest nonce : State) : Bytes :=
  ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" ++ bytes precommit ++
  AspisRR.Fixed.contextBytes digest nonce ++
  ascii "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203"
def saltFrame (binding nonce : State) (tag : Fin 256) (i : Fin (2^32))
    (seed : State) : Bytes :=
  ascii "aspis:state-only:private-leaf-salt:v1" ++ bytes binding ++ bytes nonce ++
  [tag] ++ le32 i ++ bytes seed
/-- Each salt iteration re-reads the attempt binding, including cached hits. -/
def saltDraw (precommit digest nonce seed : State) (tag : Fin 256)
    (i : Fin (2^32)) : Program Bytes State State :=
  .ask (bindingFrame precommit digest nonce) fun binding =>
    .ask (saltFrame binding nonce tag i seed) fun salt => .done salt

/-- The valid fresh-cell application of round 102. Its freshness premise is
not established by E3' at every later conditioned salt history. -/
theorem fresh_salt_presample (p : Program Bytes State State)
    (t : Table Bytes State) (binding nonce seed : State) (tag : Fin 256)
    (i : Fin (2^32)) (fresh : t (saltFrame binding nonce tag i seed) = none)
    (score : View Bytes State State → ℚ) :
    lazyMean p t score = mean (fun a =>
      lazyMean p (put t (saltFrame binding nonce tag i seed) a) score) :=
  Round102.presample_cell p t _ fresh score

/-- One distinguished seed has two cached outputs, both equal to zero.
For every other seed the two distinct salt cells have independent uniform
answers x,y. All three arguments are sampled independently and uniformly.
This is the exact lazy-oracle kernel after fixing the two cached answers. -/
def outputs {N : Nat} [NeZero N] (s x y : Fin N) : Fin N × Fin N :=
  if s = 0 then (0,0) else (x,y)
def historyMass {N : Nat} [NeZero N] : ℚ :=
  mean (fun s : Fin N => mean (fun x : Fin N => mean (fun y : Fin N =>
    if (outputs s x y).1 = 0 then (1 : ℚ) else 0)))
def jointMass {N : Nat} [NeZero N] : ℚ :=
  mean (fun s : Fin N => mean (fun x : Fin N => mean (fun y : Fin N =>
    if (outputs s x y).1 = 0 ∧ (outputs s x y).2 = 0 then (1 : ℚ) else 0)))

private theorem branch_mean {N : Nat} [NeZero N] (a b : ℚ) :
    mean (fun s : Fin N => if s = 0 then a else b) = b + (a-b)/(N : ℚ) := by
  have eq : (fun s : Fin N => if s = 0 then a else b) =
      (fun s => b + if s = 0 then a-b else 0) := by
    funext s; split <;> simp_all
  rw [eq]
  simp [mean, Finset.sum_add_distrib]
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hn]

theorem history_mass {N : Nat} [NeZero N] :
    historyMass (N := N) = 1/(N:ℚ) + (1-1/(N:ℚ))/(N:ℚ) := by
  unfold historyMass
  have eq : ∀ s x y : Fin N, (outputs s x y).1 = 0 ↔ s = 0 ∨ x = 0 := by
    intro s x y; by_cases h : s = 0 <;> simp [outputs,h]
  simp_rw [eq]
  have eq2 : ∀ s : Fin N,
      mean (fun x : Fin N => mean (fun _y : Fin N =>
        if s = 0 ∨ x = 0 then (1:ℚ) else 0)) =
      if s = 0 then 1 else 1/(N:ℚ) := by
    intro s; by_cases h : s = 0
    · simp [h,mean_const]
    · simp only [h, false_or, mean_const, ite_false]
      simp [mean]
  simp_rw [eq2]
  exact branch_mean _ _

theorem joint_mass {N : Nat} [NeZero N] :
    jointMass (N := N) = 1/(N:ℚ)^2 + (1-1/(N:ℚ)^2)/(N:ℚ) := by
  unfold jointMass
  have eq : ∀ s x y : Fin N,
      ((outputs s x y).1 = 0 ∧ (outputs s x y).2 = 0) ↔
      s = 0 ∨ (x = 0 ∧ y = 0) := by
    intro s x y; by_cases h : s = 0 <;> simp [outputs,h]
  simp_rw [eq]
  have eq2 : ∀ s : Fin N,
      mean (fun x : Fin N => mean (fun y : Fin N =>
        if s = 0 ∨ (x = 0 ∧ y = 0) then (1:ℚ) else 0)) =
      if s = 0 then 1 else 1/(N:ℚ)^2 := by
    intro s; by_cases h : s = 0
    · simp [h,mean_const]
    · simp only [h, false_or, ite_false]
      have inner : ∀ x : Fin N,
          mean (fun y : Fin N => if x = 0 ∧ y = 0 then (1:ℚ) else 0) =
          if x = 0 then 1/(N:ℚ) else 0 := by
        intro x; by_cases hx : x = 0
        · simp [hx,mean]
        · simp [hx,mean_const]
      simp_rw [inner]
      simp [mean]
      ring
  simp_rw [eq2]
  exact branch_mean _ _

/-- Positive-probability history, so this is ordinary conditioning, not a
zero-mass counterexample. The seed was uniform before the first output. -/
theorem history_positive {N : Nat} [NeZero N] : 0 < historyMass (N := N) := by
  rw [history_mass]
  have hn : (1:ℚ) ≤ N := by exact_mod_cast NeZero.pos N
  have hp : (0:ℚ) < N := lt_of_lt_of_le (by norm_num) hn
  have hi : 1/(N:ℚ) ≤ 1 := (div_le_one hp).2 hn
  positivity

/-- Even allowing eight counted reads, the pointwise conditional bound
1/N + reads/N fails. This uses a symbolic N, never a huge oracle table. -/
theorem conditional_bound_fails {N : Nat} [NeZero N] (large : 32 ≤ N) :
    1/(N:ℚ) + 8/(N:ℚ) < jointMass (N := N) / historyMass (N := N) := by
  apply (lt_div_iff₀ history_positive).2
  rw [history_mass,joint_mass]
  have hn : (32:ℚ) ≤ N := by exact_mod_cast large
  have hp : (0:ℚ) < N := by linarith
  field_simp
  nlinarith [sq_nonneg ((N:ℚ)-16)]

theorem actual_width_conditional_failure :
    1/(2:ℚ)^seedWidth + 8/(2:ℚ)^seedWidth <
      jointMass (N := 2^seedWidth) / historyMass (N := 2^seedWidth) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (conditional_bound_fails (N := 2^seedWidth) (by norm_num [seedWidth]))

/-- Conditional expectation after observing the first output equal to zero. -/
def conditionalLaw {N : Nat} [NeZero N] (_ : Unit) (score : Fin N → ℚ) : ℚ :=
  mean (fun s : Fin N => mean (fun x : Fin N => mean (fun y : Fin N =>
    if (outputs s x y).1 = 0 then score (outputs s x y).2 else 0))) /
      historyMass (N := N)

theorem conditional_at_zero {N : Nat} [NeZero N] :
    conditionalLaw (N := N) () (fun b => if (0 : Fin N) = b then 1 else 0) =
      jointMass (N := N) / historyMass (N := N) := by
  unfold conditionalLaw jointMass
  congr 1
  apply mean_congr; intro s
  apply mean_congr; intro x
  apply mean_congr; intro y
  by_cases h : (outputs s x y).1 = 0 <;> simp [h, eq_comm]

theorem adaptive_minEntropy_failure :
    ¬ Round120.AdaptiveSaltMinEntropy (conditionalLaw (N := 2^seedWidth))
      (1/(2:ℚ)^seedWidth + 8/(2:ℚ)^seedWidth) := by
  intro bound
  have atZero := bound () 0
  rw [conditional_at_zero] at atZero
  exact (not_le_of_gt actual_width_conditional_failure) atZero

#print axioms coinLawE3_satisfier
#print axioms coinLawE3_violator
#print axioms fresh_salt_presample
#print axioms history_mass
#print axioms joint_mass
#print axioms history_positive
#print axioms conditional_bound_fails
#print axioms actual_width_conditional_failure
#print axioms conditional_at_zero
#print axioms adaptive_minEntropy_failure
end AspisRR.Round121
end
```
