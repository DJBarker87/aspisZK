import E2EExtractorCost
import E2EUtxoConservation
import AspisRRFastDecExt
import AspisRREnvParser

/-!
# E2EWitnessHardnessN1 — M-F2-3: the witness-hardness term under assumption N1

Job mf2-3, 10 December 2026. Result record: `docs/end-to-end/MF2-3-RESULT.md`.

Contents:

1. Constants: `p8 = (2^31-1)^8`, the N1 bound `epsKeyRec N = (N+1)/p^8` and the plan's term
   `B4 = N_U (N+1)/p^8` (`epsB4`).
2. Assumption N1 of `F2F3-PLAN.md` section 4.4, adopted by the owner on 10 December 2026:
   key recovery in the Poseidon2 query model (`N1KeyRecovery`) and the nullifier sponge added to
   the collision-resistant primitives of K2 (`Poseidon2CR4Bound`).  N1 is stated as a NAMED
   HYPOTHESIS (a `def ... : Prop`), never as an `axiom`.
3. The deterministic core of the reduction on the real relation `RelS` and the real parser
   `realSourceParser`: a win of `WitnessWinAnyX` yields, for some candidate witness `w`, either
   `w.sk` equal to an honest key or a nullifier-sponge collision inside the run.
4. The probability composition: the witness-game mass is at most `epsB4 N_U N + epsP2Coll N`
   under N1 for the per-user reduction algorithms and the four-primitive collision bound.
5. Poseidon2 count of the one extractor call that `witnessAdversaryFirst` makes: a counted copy
   of `AspisRRFastDec.extFast` with first component equal to `extFast` and at most 8000
   permutation calls, plus the mechanical reach audit.
6. The numbers at the plan's range (`N_U ≤ 2^32`, `N ≤ 2^114`), each as a multiple of `2^-100`.
7. Non-vacuity: N1 holds (as a theorem) for the constant-guess algorithm.

What is NOT proved here (see the result record, section 3): the redirect theorem's witness term
is about a FIXED honest schedule (fixed nullifier keys) and an adversary `A` that is bounded in
SHA-256 work only, so its Poseidon2 evaluations are not a resource of that experiment.  Neither
the key law of N1 nor a count `N` exists for it; the composition of section 4 is therefore not
instantiated at `e2e_redirect_resistance_fixed_schedule`.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace AspisE2E.WitnessHardnessN1

open HonestCall
open AspisV8R15.ExactTowerBase
open AspisR1.SpendRelation
open AspisRR.RealStatement AspisRR.RealDeliveredB
open AspisE2E.MerkleForest (poseidon2DigestCard poseidon2BirthdayBound
  poseidon2DigestCard_mul_two_ge poseidon2BirthdayBound_le_pow248)
open AspisE2E.UtxoConservation (epsP2Coll GlobalPoseidon2Collision)

/-! ## 1. Constants -/

/-- `p^8 = (2^31 - 1)^8`, the size of the key space `F_p^8` and of the digest space. -/
def p8 : ℚ := (poseidon2DigestCard : ℚ)

theorem two_pow_248_le_two_p8 : (2 : ℚ) ^ 248 ≤ 2 * p8 := by
  unfold p8
  exact_mod_cast poseidon2DigestCard_mul_two_ge

theorem two_pow_247_le_p8 : (2 : ℚ) ^ 247 ≤ p8 := by
  have h := two_pow_248_le_two_p8
  have e : (2 : ℚ) ^ 248 = 2 * 2 ^ 247 := by norm_num
  linarith

theorem p8_pos : 0 < p8 := lt_of_lt_of_le (by positivity) two_pow_247_le_p8

/-- The N1 key-recovery bound for one user: `(N + 1) / p^8`. -/
def epsKeyRec (N : Nat) : ℚ := ((N : ℚ) + 1) / p8

/-- The plan's term B4 for `NU` users: `NU (N + 1) / p^8`. -/
def epsB4 (NU N : Nat) : ℚ := (NU : ℚ) * epsKeyRec N

/-! ## 2. Assumption N1 -/

/-- Nullifier keys, salts and digests: eight M31 words. -/
abbrev Key := R0P.Digest M31Exact

/-- The width-16 Poseidon2 permutation as an explicit parameter (as in `E2EExtractorCost`). -/
abbrev Perm := AspisE2E.ExtractorCost.Perm M31Exact

/-- A key-recovery algorithm in the Poseidon2 query model.  It receives exactly what N1 allows:
the owner key `ownerKey nk`, the nullifiers `nullifierHash nk s` for the salts `s` it chooses
(`salts a`), and auxiliary data `a` (which the experiment must make independent of `nk`, see
`KeyUniformIndep`).  It receives the permutation as the parameter `π` and returns its guess
together with its count of `π` calls. -/
structure KeyRecoveryAlg (Aux : Type) where
  salts : Aux → List Key
  run : Perm → Key → List Key → Aux → Key × Nat

/-- The algorithm's output and count on key `nk` and auxiliary data `a`, with `π` the real
permutation. -/
def KeyRecoveryAlg.output {Aux : Type} (alg : KeyRecoveryAlg Aux) (nk : Key) (a : Aux) : Key × Nat :=
  alg.run R0P.poseidonPermutation (R0P.ownerKey nk) ((alg.salts a).map (R0P.nullifierHash nk)) a

/-- At most `N` counted permutation calls on every input. -/
def KeyRecoveryAlg.CountLe {Aux : Type} (alg : KeyRecoveryAlg Aux) (N : Nat) : Prop :=
  ∀ pk nfs a, (alg.run R0P.poseidonPermutation pk nfs a).2 ≤ N

/-- The key `key ω` is uniform on `F_p^8` and independent of the auxiliary data `aux ω`. -/
def KeyUniformIndep {Ω Aux : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux) : Prop :=
  ∀ (k : Key) (E : Aux → Prop),
    law.mass (fun ω => key ω = k ∧ E (aux ω)) = law.mass (fun ω => E (aux ω)) / p8

/-- **ASSUMPTION N1, part 1 (key recovery), ADOPTED by the owner on 10 December 2026, about
11:40 UTC ("Accept all recommendations"; `docs/end-to-end/F2F3-PLAN.md`, archive branch
`codex/f2f3-plan-20261210`, section 4.4 row N1 and question Q3).  Owner, 10 December 2026, about
12:00 UTC: industry-standard assumptions allowed (one-wayness in the query model).**

Plan text, verbatim: "Key recovery and nullifier collision in the Poseidon2 query model. For `nk`
uniform on `F_p^8`, any algorithm that makes at most `N` Poseidon2 permutation evaluations and is
given `ownerKey(nk)`, nullifiers `nf(nk, s)` for salts `s` of its choice, and any data independent
of `nk`, outputs `nk` with probability at most `(N+1)/p^8`; and the nullifier sponge joins K2's list
of collision-resistant primitives."  It replaces the unnumbered one-wayness wording of 1 December
2026 (`ONE-TRANSACTION-GAME.md:1836-1856`, K4).

Lean form, for ONE algorithm `alg` in ONE experiment `(Ω, law)`: if the key is uniform and
independent of the auxiliary data, and `alg` makes at most `N` counted permutation calls, then
`alg` outputs the key with probability at most `(N + 1)/p^8`.

Why it is per algorithm, like `Poseidon2CR3Bound`, and not one universally quantified
proposition: a Lean function `alg.run` may evaluate `R0P.poseidonPermutation` directly, without
calling its parameter `π`, so its count does not bound its real Poseidon2 work (for example an
exhaustive search through `F_p^8` written without `π` has count 0).  Quantified over all Lean
functions, the plan's sentence would be false.  The assumption is therefore applied to the
reduction algorithms that a proof constructs, whose count is the literal count of their
permutation calls, under the counting convention of `E2EExtractorCost`.  Applying it to an
algorithm that evaluates Poseidon2 outside its parameter is a misuse of the assumption. -/
def N1KeyRecovery {Ω Aux : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux)
    (alg : KeyRecoveryAlg Aux) (N : Nat) : Prop :=
  KeyUniformIndep law key aux → alg.CountLe N →
    law.mass (fun ω => (alg.output (key ω) (aux ω)).1 = key ω) ≤ epsKeyRec N

/-- A collision of the nullifier sponge `nullifierHash` (`spend.rs:15`, `R0P/Semantics.lean:42`). -/
def HasNullifierCollision : Prop :=
  ∃ a b c d : Key, (a, b) ≠ (c, d) ∧ R0P.nullifierHash a b = R0P.nullifierHash c d

/-- K2's collision event with the nullifier sponge added as the fourth primitive. -/
def GlobalPoseidon2Collision4 : Prop :=
  GlobalPoseidon2Collision ∨ HasNullifierCollision

/-- **ASSUMPTION N1, part 2 (nullifier sponge joins K2), ADOPTED by the owner on 10 December
2026, about 11:40 UTC ("Accept all recommendations"; `F2F3-PLAN.md` section 4.4 row N1, Q3).**
The form and the bound are those of the adopted `Poseidon2CR3Bound` (9 December 2026,
`E2EUtxoConservation.lean`), with the collision event extended by `HasNullifierCollision`.  The
plan keeps the bound `epsP2Coll(N_P) = 3 N_P^2 / (2 p^8)` for the four primitives (`F2F3-PLAN.md`
section 3.1 row B2); it is used unchanged here.  As for K2, the clause
`collFound ω → GlobalPoseidon2Collision4` is satisfied trivially (a compression function has
collisions); the content of the assumption is the probability bound for the run-local event
`collFound` of the stated experiment. -/
def Poseidon2CR4Bound {Ω : Type} (prob : (Ω → Prop) → ℚ) (Q_P_tot : Nat) (ε_coll : Nat → ℚ)
    (collFound : Ω → Prop) : Prop :=
  (∀ (E1 E2 : Ω → Prop), (∀ ω, E1 ω → E2 ω) → prob E1 ≤ prob E2) ∧
  (∀ ω, collFound ω → GlobalPoseidon2Collision4) ∧
  prob collFound ≤ ε_coll Q_P_tot

/-! ## 3. Deterministic core of the reduction (real relation, real parser) -/

/-- Every win of the witness game on the real relation names a candidate witness whose nullifier
`nullifierHash w.sk w.salt` is the nullifier of a handed (honest) statement. -/
theorem witnessWin_nullifier (handed : List AspisRR.Public)
    (cands : List (AspisRR.Public × Wspend))
    (h : WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS handed cands) :
    ∃ x w, (x, w) ∈ cands ∧ ∃ u ∈ handed.filterMap AspisRREnv.realSourceParser.parse,
      u.nullifier = R0P.nullifierHash w.sk w.salt := by
  obtain ⟨x, w, s, hmem, hparse, ⟨u, hu, nf, hnfs, hnfu⟩, dec, hdec, hR⟩ := h
  refine ⟨x, w, hmem, u, hu, ?_⟩
  have hs : s = dec := by
    have h1 : AspisRREnv.realSourceParser.parse x = some dec := hdec
    rw [hparse] at h1
    exact Option.some.inj h1
  subst hs
  have e1 : nf = s.nullifier := List.mem_singleton.mp hnfs
  have e2 : nf = u.nullifier := List.mem_singleton.mp hnfu
  rw [← e2, e1]
  exact hR.2.1.nullifier

/-- Run-local nullifier collision: a candidate witness and an honest key with a salt give the same
nullifier while the keys differ. -/
def RunNullifierCollision (keys : List Key) (cands : List (AspisRR.Public × Wspend)) : Prop :=
  ∃ x w, (x, w) ∈ cands ∧ ∃ k ∈ keys, ∃ salt : Key,
    w.sk ≠ k ∧ R0P.nullifierHash w.sk w.salt = R0P.nullifierHash k salt

theorem runNullifierCollision_global (keys : List Key) (cands : List (AspisRR.Public × Wspend))
    (h : RunNullifierCollision keys cands) : GlobalPoseidon2Collision4 := by
  obtain ⟨_, w, _, k, _, salt, hne, heq⟩ := h
  refine Or.inr ⟨w.sk, w.salt, k, salt, ?_, heq⟩
  intro hp
  exact hne (Prod.mk.inj hp).1

/-- **Reduction core.** If every handed statement's nullifier is `nullifierHash k salt` for an
honest key `k ∈ keys` (a property of the handed statements of this run only), then a win of the
witness game gives a candidate whose key is an honest key, or a run-local nullifier collision. -/
theorem witnessWin_key_or_collision (keys : List Key) (handed : List AspisRR.Public)
    (cands : List (AspisRR.Public × Wspend))
    (hHon : ∀ u ∈ handed.filterMap AspisRREnv.realSourceParser.parse,
      ∃ k ∈ keys, ∃ salt : Key, u.nullifier = R0P.nullifierHash k salt)
    (h : WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS handed cands) :
    (∃ x w, (x, w) ∈ cands ∧ w.sk ∈ keys) ∨ RunNullifierCollision keys cands := by
  classical
  obtain ⟨x, w, hmem, u, hu, hnf⟩ := witnessWin_nullifier handed cands h
  obtain ⟨k, hk, salt, hks⟩ := hHon u hu
  by_cases he : w.sk = k
  · exact Or.inl ⟨x, w, hmem, he ▸ hk⟩
  · exact Or.inr ⟨x, w, hmem, k, hk, salt, he, by rw [← hnf, hks]⟩

/-! ## 4. Probability composition -/

section Mass
variable {Ω : Type}

theorem mass_exists_list_le (law : Law Ω) {ι : Type} (E : ι → Ω → Prop) :
    ∀ l : List ι, law.mass (fun ω => ∃ i ∈ l, E i ω) ≤ (l.map fun i => law.mass (E i)).sum
  | [] => by
    have h0 : law.mass (fun ω => ∃ i ∈ ([] : List ι), E i ω) ≤ law.mass (fun _ => False) :=
      AspisRR.RealComposition.mass_mono law _ _ (fun _ h => by simp at h)
    have hF : law.mass (fun _ : Ω => False) = 0 := by
      unfold Law.mass
      simp
    simp only [List.map_nil, List.sum_nil]
    linarith
  | i :: l => by
    have h1 : law.mass (fun ω => ∃ j ∈ i :: l, E j ω) ≤
        law.mass (fun ω => E i ω ∨ ∃ j ∈ l, E j ω) :=
      AspisRR.RealComposition.mass_mono law _ _ (fun ω h => by simpa using h)
    have h2 := AspisRR.RealComposition.mass_or_le law (E i) (fun ω => ∃ j ∈ l, E j ω)
    have h3 := mass_exists_list_le law E l
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem mass_exists_fin_le (law : Law Ω) {n : Nat} (E : Fin n → Ω → Prop) (b : ℚ)
    (hb : ∀ i, law.mass (E i) ≤ b) :
    law.mass (fun ω => ∃ i, E i ω) ≤ (n : ℚ) * b := by
  have h1 : law.mass (fun ω => ∃ i, E i ω) ≤ law.mass (fun ω => ∃ i ∈ List.finRange n, E i ω) :=
    AspisRR.RealComposition.mass_mono law _ _ (fun ω ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩)
  have h2 := mass_exists_list_le law E (List.finRange n)
  have h3 : ((List.finRange n).map fun i => law.mass (E i)).sum ≤
      ((List.finRange n).map fun _ => b).sum :=
    List.sum_le_sum (fun i _ => hb i)
  have h4 : ((List.finRange n).map fun _ : Fin n => b).sum = (n : ℚ) * b := by
    simp [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
  linarith

end Mass

/-- **Witness term under N1 (composition).**  An experiment `(Ω, law)` produces in each draw the
handed (honest) statements `handed ω` and the candidate list `cands ω` of the witness game, and
the honest users' keys `key ω i`, `i : Fin NU`.  Premises:

- `hHon`: each handed statement's nullifier is `nullifierHash (key ω i) salt` for some user `i`
  (a property of the handed statements of the same draw);
- `hRed`: the per-user reduction algorithm `alg i` outputs `key ω i` whenever a candidate of
  the same draw has that key;
- `hUnif`, `hCount`: the key of user `i` is uniform and independent of `alg i`'s auxiliary data,
  and `alg i` makes at most `N` counted permutation calls;
- `hN1`: assumption N1 (part 1) for each `alg i`;
- `hCollRed`, `hCR`: every run-local nullifier collision is in `collFound`, and assumption N1
  (part 2), `Poseidon2CR4Bound` at `N` with the bound `epsP2Coll`.

Conclusion: the witness game's mass is at most `NU (N + 1)/p^8 + 3 N^2 / (2 p^8)`. -/
theorem witness_mass_le_N1 {Ω : Type} (law : Law Ω) (NU : Nat) (key : Ω → Fin NU → Key)
    (handed : Ω → List AspisRR.Public) (cands : Ω → List (AspisRR.Public × Wspend))
    (hHon : ∀ ω, ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
      ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω i) salt)
    (Aux : Fin NU → Type) (aux : ∀ i, Ω → Aux i) (alg : ∀ i, KeyRecoveryAlg (Aux i)) (N : Nat)
    (hRed : ∀ i ω, (∃ x w, (x, w) ∈ cands ω ∧ w.sk = key ω i) →
      ((alg i).output (key ω i) (aux i ω)).1 = key ω i)
    (hUnif : ∀ i, KeyUniformIndep law (fun ω => key ω i) (aux i))
    (hCount : ∀ i, (alg i).CountLe N)
    (hN1 : ∀ i, N1KeyRecovery law (fun ω => key ω i) (aux i) (alg i) N)
    (collFound : Ω → Prop)
    (hCollRed : ∀ ω, RunNullifierCollision ((List.finRange NU).map (key ω)) (cands ω) → collFound ω)
    (hCR : Poseidon2CR4Bound law.mass N epsP2Coll collFound) :
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω)) ≤ epsB4 NU N + epsP2Coll N := by
  have hstep : ∀ ω, WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω) →
      (∃ i, ((alg i).output (key ω i) (aux i ω)).1 = key ω i) ∨ collFound ω := by
    intro ω hw
    have hHon' : ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ k ∈ (List.finRange NU).map (key ω), ∃ salt : Key, u.nullifier = R0P.nullifierHash k salt := by
      intro u hu
      obtain ⟨i, salt, h⟩ := hHon ω u hu
      exact ⟨key ω i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, salt, h⟩
    rcases witnessWin_key_or_collision _ _ _ hHon' hw with ⟨x, w, hmem, hk⟩ | hc
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp hk
      exact Or.inl ⟨i, hRed i ω ⟨x, w, hmem, hi.symm⟩⟩
    · exact Or.inr (hCollRed ω hc)
  have h1 := AspisRR.RealComposition.mass_mono law _ _ hstep
  have h2 := AspisRR.RealComposition.mass_or_le law
    (fun ω => ∃ i, ((alg i).output (key ω i) (aux i ω)).1 = key ω i) collFound
  have h3 : law.mass (fun ω => ∃ i, ((alg i).output (key ω i) (aux i ω)).1 = key ω i) ≤
      (NU : ℚ) * epsKeyRec N :=
    mass_exists_fin_le law (fun i ω => ((alg i).output (key ω i) (aux i ω)).1 = key ω i)
      (epsKeyRec N) (fun i => hN1 i (hUnif i) (hCount i))
  have h4 := hCR.2.2
  unfold epsB4
  linarith

/-! ## 5. Poseidon2 count of the extractor call inside `witnessAdversaryFirst` -/

section ExtCount
open AspisWideTower AspisR1 CompPoly CompPoly.GuruswamiSudan
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)

/-- Counted copy of `AspisRRFastDec.extFast`: the statement parse, the word recovery and the
decoder bank make no permutation call (reach audit below); the candidate scan is the counted
`literalExtractP` of `E2EExtractorCost`. -/
def extFastP {Publication : Type} (π : Perm)
    (toIn : Publication → Input) (D : AspisR1.LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : AspisRRFastDec.InterpOK interp) (c' : AspisRRFastDec.Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) : Option Wspend × Nat :=
  match SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes with
  | none => (none, 0)
  | some decoded =>
    match AspisRRFastDec.Bank.run interp hok (AspisRRFastDec.recoveredWords toIn D t pub) c' with
    | none => (none, 0)
    | some out =>
      AspisE2E.ExtractorCost.literalExtractP π decoded (AspisRRFastDec.recoveredWords toIn D t pub)
        (AspisRRFastDec.Bank.decodedLists (AspisRRFastDec.recoveredWords toIn D t pub) out)

theorem extFastP_fst {Publication : Type}
    (toIn : Publication → Input) (D : AspisR1.LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : AspisRRFastDec.InterpOK interp) (c' : AspisRRFastDec.Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) :
    (extFastP R0P.poseidonPermutation toIn D interp hok c' t pub).1 =
      AspisRRFastDec.extFast toIn D interp hok c' t pub := by
  unfold extFastP AspisRRFastDec.extFast
  show _ = (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes).bind fun decoded =>
    (AspisRRFastDec.Bank.run interp hok (AspisRRFastDec.recoveredWords toIn D t pub) c').bind fun out =>
      LiteralComputedCandidateExtract.extract decoded (AspisRRFastDec.recoveredWords toIn D t pub)
        (AspisRRFastDec.Bank.decodedLists (AspisRRFastDec.recoveredWords toIn D t pub) out)
  generalize SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes = o1
  generalize AspisRRFastDec.Bank.run interp hok (AspisRRFastDec.recoveredWords toIn D t pub) c' = o2
  cases o1 with
  | none => rfl
  | some decoded =>
    cases o2 with
    | none => rfl
    | some out =>
      simp only [Option.bind_some]
      exact AspisE2E.ExtractorCost.literalExtractP_fst decoded
        (AspisRRFastDec.recoveredWords toIn D t pub)
        (AspisRRFastDec.Bank.decodedLists (AspisRRFastDec.recoveredWords toIn D t pub) out)

theorem extFastP_snd_le_8000 {Publication : Type} (π : Perm)
    (toIn : Publication → Input) (D : AspisR1.LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : AspisRRFastDec.InterpOK interp) (c' : AspisRRFastDec.Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) :
    (extFastP π toIn D interp hok c' t pub).2 ≤ 8000 := by
  unfold extFastP
  generalize SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes = o1
  generalize AspisRRFastDec.Bank.run interp hok (AspisRRFastDec.recoveredWords toIn D t pub) c' = o2
  cases o1 with
  | none => exact Nat.zero_le _
  | some decoded =>
    cases o2 with
    | none => exact Nat.zero_le _
    | some out => exact AspisE2E.ExtractorCost.literalExtractP_snd_le π decoded _ _

end ExtCount

/-! ## 6. The terms at the plan's range, as multiples of `2^-100` -/

/-- B4 at `N_U ≤ 2^32`: `N_U (N+1)/p^8 ≤ 2^-100 · (N+1)/2^115` (from `p^8 ≥ 2^247`). -/
theorem epsB4_le_mult (NU N : Nat) (hNU : NU ≤ 2 ^ 32) :
    epsB4 NU N ≤ (((N : ℚ) + 1) / 2 ^ 115) / 2 ^ 100 := by
  unfold epsB4 epsKeyRec
  have hp := two_pow_247_le_p8
  have hpp := p8_pos
  have hNUq : (NU : ℚ) ≤ 2 ^ 32 := by exact_mod_cast hNU
  have hN0 : (0 : ℚ) ≤ (N : ℚ) + 1 := by positivity
  rw [mul_div_assoc', div_div, div_le_div_iff₀ hpp (by positivity)]
  calc (NU : ℚ) * ((N : ℚ) + 1) * (2 ^ 115 * 2 ^ 100)
      ≤ 2 ^ 32 * ((N : ℚ) + 1) * (2 ^ 115 * 2 ^ 100) := by gcongr
    _ = ((N : ℚ) + 1) * 2 ^ 247 := by ring
    _ ≤ ((N : ℚ) + 1) * p8 := by gcongr

/-- B2 at `N ≤ 2^114`: `3 N^2 / (2 p^8) ≤ 2^-100 · 3 N / 2^34` (from `2 p^8 ≥ 2^248`). -/
theorem epsP2Coll_le_mult (N : Nat) (hN : N ≤ 2 ^ 114) :
    epsP2Coll N ≤ (3 * (N : ℚ) / 2 ^ 34) / 2 ^ 100 := by
  unfold epsP2Coll
  have h1 := poseidon2BirthdayBound_le_pow248 N
  have hNq : (N : ℚ) ≤ 2 ^ 114 := by exact_mod_cast hN
  have hN0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have h2 : ((N : ℚ) ^ 2) / (2 : ℚ) ^ 248 ≤ ((N : ℚ) / 2 ^ 34) / 2 ^ 100 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (N : ℚ) ^ 2 * (2 ^ 34 * 2 ^ 100) = (N : ℚ) * N * 2 ^ 134 := by ring
      _ ≤ (N : ℚ) * 2 ^ 114 * 2 ^ 134 := by gcongr
      _ = (N : ℚ) * 2 ^ 248 := by ring
  calc 3 * poseidon2BirthdayBound N ≤ 3 * (((N : ℚ) / 2 ^ 34) / 2 ^ 100) := by linarith
    _ = (3 * (N : ℚ) / 2 ^ 34) / 2 ^ 100 := by ring

/-- The witness term at the plan's range: `N_U ≤ 2^32`, `N ≤ 2^114`. -/
theorem witness_term_at_range (NU N : Nat) (hNU : NU ≤ 2 ^ 32) (hN : N ≤ 2 ^ 114) :
    epsB4 NU N + epsP2Coll N ≤ (((N : ℚ) + 1) / 2 ^ 115 + 3 * (N : ℚ) / 2 ^ 34) / 2 ^ 100 := by
  have h1 := epsB4_le_mult NU N hNU
  have h2 := epsP2Coll_le_mult N hN
  rw [add_div]
  linarith

/-- At `N ≤ 2^114` the B4 part is below `2^-100` itself: `(N+1)/2^115 ≤ 1`. -/
theorem epsB4_le_two_pow_neg100 (NU N : Nat) (hNU : NU ≤ 2 ^ 32) (hN : N ≤ 2 ^ 114) :
    epsB4 NU N ≤ 1 / 2 ^ 100 := by
  have h1 := epsB4_le_mult NU N hNU
  have hNq : (N : ℚ) + 1 ≤ 2 ^ 115 := by
    have : (N : ℚ) ≤ 2 ^ 114 := by exact_mod_cast hN
    have : (1 : ℚ) ≤ 2 ^ 114 := by norm_num
    have e : (2 : ℚ) ^ 115 = 2 ^ 114 + 2 ^ 114 := by norm_num
    linarith
  have h2 : ((N : ℚ) + 1) / 2 ^ 115 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hNq
  calc epsB4 NU N ≤ (((N : ℚ) + 1) / 2 ^ 115) / 2 ^ 100 := h1
    _ ≤ 1 / 2 ^ 100 := by gcongr

/-! ## 7. Non-vacuity of N1 -/

/-- The algorithm that ignores its input and guesses the constant `c`, with no permutation call. -/
def constGuess (Aux : Type) (c : Key) : KeyRecoveryAlg Aux :=
  ⟨fun _ => [], fun _ _ _ _ => (c, 0)⟩

/-- N1 (part 1) is a THEOREM for the constant guess, in every experiment: the premise set of
`N1KeyRecovery` is satisfiable together with its conclusion, and the bound `(N+1)/p^8` is
attained up to the `+1` at `N = 0`. -/
theorem n1_constGuess {Ω Aux : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux) (c : Key)
    (N : Nat) : N1KeyRecovery law key aux (constGuess Aux c) N := by
  intro hU _
  have h1 : law.mass (fun ω => ((constGuess Aux c).output (key ω) (aux ω)).1 = key ω) =
      law.mass (fun ω => key ω = c ∧ (fun _ : Aux => True) (aux ω)) :=
    AspisRR.RealComposition.mass_congr law _ _ (fun ω => by
      simp only [constGuess, KeyRecoveryAlg.output, and_true]
      exact eq_comm)
  have h2 := hU c (fun _ => True)
  have h3 : law.mass (fun ω => (fun _ : Aux => True) (aux ω)) ≤ 1 := by
    have hm : law.mass (fun _ : Ω => True) = 1 := by
      unfold Law.mass
      simpa using law.normalized
    have := AspisRR.RealComposition.mass_mono law (fun ω => (fun _ : Aux => True) (aux ω))
      (fun _ => True) (fun _ _ => trivial)
    linarith
  rw [h1, h2]
  unfold epsKeyRec
  have hpp := p8_pos
  have hN : (1 : ℚ) ≤ (N : ℚ) + 1 := by have := Nat.cast_nonneg (α := ℚ) N; linarith
  exact div_le_div_of_nonneg_right (le_trans h3 hN) hpp.le

end AspisE2E.WitnessHardnessN1

/-! ### Audits -/

#reach_audit AspisRRFastDec.extFast => R0P.poseidonPermutation

#check @AspisE2E.WitnessHardnessN1.N1KeyRecovery
#check @AspisE2E.WitnessHardnessN1.Poseidon2CR4Bound
#check @AspisE2E.WitnessHardnessN1.witnessWin_key_or_collision
#check @AspisE2E.WitnessHardnessN1.witness_mass_le_N1
#print axioms AspisE2E.WitnessHardnessN1.two_pow_247_le_p8
#print axioms AspisE2E.WitnessHardnessN1.witnessWin_nullifier
#print axioms AspisE2E.WitnessHardnessN1.runNullifierCollision_global
#print axioms AspisE2E.WitnessHardnessN1.witnessWin_key_or_collision
#print axioms AspisE2E.WitnessHardnessN1.mass_exists_fin_le
#print axioms AspisE2E.WitnessHardnessN1.witness_mass_le_N1
#print axioms AspisE2E.WitnessHardnessN1.extFastP_fst
#print axioms AspisE2E.WitnessHardnessN1.extFastP_snd_le_8000
#print axioms AspisE2E.WitnessHardnessN1.epsB4_le_mult
#print axioms AspisE2E.WitnessHardnessN1.epsP2Coll_le_mult
#print axioms AspisE2E.WitnessHardnessN1.witness_term_at_range
#print axioms AspisE2E.WitnessHardnessN1.epsB4_le_two_pow_neg100
#print axioms AspisE2E.WitnessHardnessN1.n1_constGuess
