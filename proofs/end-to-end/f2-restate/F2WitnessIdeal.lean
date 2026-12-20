import F2IdealKeyRecovery
import E2EWitnessHardnessN1

/-!
# F2WitnessIdeal — the witness-hardness term with N1 part 1 as a theorem

Job f2-restate, 10 December 2026.  Result record: `docs/end-to-end/F2-RESTATE-RESULT.md`.

1. `card_key`: the key space `F_p^8` has `p^8 = poseidon2DigestCard` elements.
2. The Poseidon2 key derivation as one function of (key slot, rest): `realKDF (k, none) = ownerKey k`,
   `realKDF (k, some s) = nullifierHash k s`.
3. Key-recovery algorithms written as query programs against the key derivation (`QAlg`), their
   real form (`QAlg.toAlg`, a `KeyRecoveryAlg` of mf2-3 whose count is its literal number of oracle
   queries) and their ideal form (`QAlg.ideal`, the same program against a random oracle).
4. The NAMED industry-standard assumption `KDFRandomOracle` (random-oracle model for the Poseidon2
   key derivation, per algorithm), and `n1_of_kdf_random_oracle`: N1 part 1 (`N1KeyRecovery`, with
   the bound `(N+1)/p^8`) is a THEOREM for every `QAlg` under it, by `ideal_key_recovery_prob`.
   Non-vacuity: `kdfRandomOracle_constGuess` proves the assumption for the constant guess.
5. The per-user reduction as a three-phase query program (`SimPhases`: adversary, extractor,
   honest data): `hRed` is proved from the named open premise `SimFaithful` plus at most one
   candidate (`sim_hRed`), `hCount` from the phase counts as `Q_P + 8000 e + N_hon` (`phase_count`).
6. `witness_mass_le_ideal` / `witness_mass_le_phased`: the witness term of one experiment is at most
   `N_U (N+1)/p^8 + 3N^2/(2p^8)`, with every premise restricted to the support of the law.
7. `hUnif`: `keyUniformIndep_of_shift`, key uniformity from a measure-preserving key shift.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.F2WitnessIdeal

open HonestCall
open AspisE2E.WitnessHardnessN1
open AspisE2E.IdealKeyRecovery
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisR1.SpendRelation (Wspend)
open AspisRR.RealDeliveredB (WitnessWinAnyX)
open Classical

/-! ## 1. The key space -/

theorem card_key : Fintype.card Key = AspisE2E.MerkleForest.poseidon2DigestCard := by
  simp only [Key, R0P.Digest, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num [AspisV8R15.ExactTowerBase.P, AspisE2E.MerkleForest.poseidon2DigestCard]

theorem card_key_q : (Fintype.card Key : ℚ) = p8 := by
  unfold p8; rw [card_key]

/-! ## 2. The key derivation as one function of (key slot, rest) -/

/-- The Poseidon2 key derivation of the wallet: `none` is the owner-key input, `some s` the
nullifier input with salt `s` (`R0P/Semantics.lean`). -/
def realKDF (x : Key × Option Key) : Key :=
  match x.2 with
  | none => R0P.ownerKey x.1
  | some s => R0P.nullifierHash x.1 s

/-! ## 3. Query-program key-recovery algorithms -/

/-- A key-recovery algorithm that reaches the key derivation only through its oracle. -/
structure QAlg (Aux : Type) where
  salts : Aux → List Key
  prog : Aux → Key → List Key → QProg (Key × Option Key) Key Key

/-- The real algorithm: the program run against the real key derivation; its count is the literal
number of oracle queries. -/
def QAlg.toAlg {Aux : Type} (A : QAlg Aux) : KeyRecoveryAlg Aux where
  salts := A.salts
  run := fun _ pk nfs a => (run realKDF (A.prog a pk nfs), (qs realKDF (A.prog a pk nfs)).length)

/-- The same program against an arbitrary oracle `F`, given the slice `c` of the key. -/
def QAlg.ideal {Aux : Type} (A : QAlg Aux) (a : Aux) :
    (Option Key → Key) → QProg (Key × Option Key) Key Key :=
  fun c => A.prog a (c none) ((A.salts a).map (fun s => c (some s)))

/-- At most `N` oracle queries, against every oracle. -/
def QAlg.QCountLe {Aux : Type} (A : QAlg Aux) (N : Nat) : Prop :=
  ∀ a pk nfs (F : Key × Option Key → Key), (qs F (A.prog a pk nfs)).length ≤ N

/-- Winning probability of the program in the random-oracle world: key uniform on `F_p^8`, oracle
uniform on all functions `Key × Option Key → Key`, independent. -/
def idealWinProb {Aux : Type} (A : QAlg Aux) (a : Aux) : ℚ :=
  ((∑ k : Key, ∑ F : Key × Option Key → Key, ind (Win (A.ideal a) k F) : ℕ) : ℚ) /
    ((Fintype.card Key : ℚ) * (Fintype.card (Key × Option Key → Key) : ℚ))

/-- The `Fintype` instances in `ideal_key_recovery_prob` (generic key type, classical decidable
equality on `K × Z`) differ from the ones found here for the concrete `Key`; they are equal as
subsingletons, which `convert` uses.  (A plain `exact` unfolds the cardinalities and runs out of
recursion depth.) -/
theorem idealWinProb_le {Aux : Type} (A : QAlg Aux) (N : Nat) (hC : A.QCountLe N) (a : Aux) :
    idealWinProb A a ≤ epsKeyRec N := by
  have h := ideal_key_recovery_prob (A.ideal a) N (fun c F => hC a _ _ F)
  have e : epsKeyRec N = ((N : ℚ) + 1) / (Fintype.card Key : ℚ) := by
    unfold epsKeyRec
    rw [card_key_q]
  rw [e]
  unfold idealWinProb
  convert h

theorem toAlg_output {Aux : Type} (A : QAlg Aux) (nk : Key) (a : Aux) :
    (A.toAlg.output nk a).1 = run realKDF (A.ideal a (slice realKDF nk)) := by
  unfold KeyRecoveryAlg.output QAlg.toAlg QAlg.ideal
  have h1 : realKDF (nk, none) = R0P.ownerKey nk := rfl
  have h2 : ∀ s, realKDF (nk, some s) = R0P.nullifierHash nk s := fun s => rfl
  simp only [slice, h1, h2]

/-! ## 4. The random-oracle assumption and N1 part 1 as a theorem -/

/-- **ASSUMPTION (random-oracle model for the Poseidon2 key derivation), per algorithm.**
Owner 10 Dec 2026: industry-standard assumptions allowed ("ROM or ideal permutation for SHA-256 and
Poseidon2"; the lead's decision of 10 December: Poseidon2 ideal, the adversary's queries counted).

Statement: for the algorithm `A`, in the experiment `(law, key, aux)` in which the key is uniform and
independent of `aux`, the real key derivation (`ownerKey`, `nullifierHash` of `R0P`) gives `A` no
more success than a uniformly random function would: any bound `ε` on `A`'s random-oracle success,
uniform in its data, bounds its real success.

Citation: Bellare and Rogaway, "Random oracles are practical", CCS 1993 (the random-oracle model);
for a sponge on an ideal permutation, Bertoni, Daemen, Peeters and Van Assche, "On the
indifferentiability of the sponge construction", Eurocrypt 2008 (the sponge is indifferentiable
from a random oracle up to about `N^2 / 2^(c+1)` for capacity `c`; for Poseidon2's 8-word capacity
this is of the order of the collision term `3 N^2 / (2 p^8)` already in the bound, and is not added
separately: the assumption is the random-oracle model itself).

Concrete bound: through `ideal_key_recovery_prob` it gives `(N + 1)/p^8` for `N` queries.

Per-algorithm reading, as for `N1KeyRecovery` (mf2-3): a Lean program may compute the real key
derivation inside its continuations instead of querying it, and for such programs the sentence is
false (exhaustive search with no query).  It is applied only to the reduction algorithms a proof
constructs, which reach the key derivation through their oracle. -/
def KDFRandomOracle {Ω Aux : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux)
    (A : QAlg Aux) : Prop :=
  KeyUniformIndep law key aux → ∀ ε : ℚ, (∀ a, idealWinProb A a ≤ ε) →
    law.mass (fun ω => (A.toAlg.output (key ω) (aux ω)).1 = key ω) ≤ ε

/-- **N1 part 1 is a theorem in the random-oracle model.**  For every query-program algorithm with
at most `N` queries, `KDFRandomOracle` implies `N1KeyRecovery` with the bound `(N + 1)/p^8`. -/
theorem n1_of_kdf_random_oracle {Ω Aux : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux)
    (A : QAlg Aux) (N : Nat) (hROM : KDFRandomOracle law key aux A) (hC : A.QCountLe N) :
    N1KeyRecovery law key aux A.toAlg N := by
  intro hU _
  exact hROM hU (epsKeyRec N) (idealWinProb_le A N hC)

theorem toAlg_countLe {Aux : Type} (A : QAlg Aux) (N : Nat) (hC : A.QCountLe N) :
    A.toAlg.CountLe N := fun pk nfs a => hC a pk nfs realKDF

/-- The constant guess as a query program. -/
def constQ (Aux : Type) (g : Key) : QAlg Aux := ⟨fun _ => [], fun _ _ _ => .ret g⟩

theorem mass_true {Ω : Type} (law : Law Ω) : law.mass (fun _ => True) = 1 := by
  unfold Law.mass; simpa using law.normalized

theorem div_aux (x y : ℚ) (hx : 0 < x) (hy : 0 < y) : y / (x * y) = 1 / x := by
  field_simp

/-- Non-vacuity: the random-oracle assumption is a THEOREM for the constant guess, in every
experiment with a uniform key (its real and ideal success are both `1/p^8`). -/
theorem kdfRandomOracle_constGuess {Ω Aux : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux)
    (g : Key) (a0 : Aux) : KDFRandomOracle law key aux (constQ Aux g) := by
  intro hU ε hε
  have hcK : (0 : ℚ) < (Fintype.card Key : ℚ) := by rw [card_key_q]; exact p8_pos
  have hcO : (0 : ℚ) < (Fintype.card (Key × Option Key → Key) : ℚ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Key × Option Key → Key))
  have e : ∀ (k : Key) (F : Key × Option Key → Key),
      ind (Win ((constQ Aux g).ideal a0) k F) = if g = k then 1 else 0 := by
    intro k F
    unfold ind
    have : Win ((constQ Aux g).ideal a0) k F ↔ g = k := Iff.rfl
    simp only [this]
  have hsum : (∑ k : Key, ∑ F : Key × Option Key → Key, ind (Win ((constQ Aux g).ideal a0) k F)) =
      Fintype.card (Key × Option Key → Key) := by
    -- explicit rewriting only: a `simp` here expands `Fintype.card (Key × Option Key → Key)` into a
    -- tower of powers of `p^8` and runs the interpreter out of memory
    have hF : ∀ k : Key, ∑ F : Key × Option Key → Key, ind (Win ((constQ Aux g).ideal a0) k F) =
        if g = k then Fintype.card (Key × Option Key → Key) else 0 := by
      intro k
      by_cases h : g = k
      · rw [if_pos h, Finset.sum_congr rfl (fun F _ => (e k F).trans (if_pos h))]
        exact (Finset.card_eq_sum_ones (Finset.univ : Finset (Key × Option Key → Key))).symm.trans
          Finset.card_univ
      · rw [Finset.sum_congr rfl (fun F _ => (e k F).trans (if_neg h)), Finset.sum_const_zero,
          if_neg h]
    rw [Finset.sum_congr rfl (fun k _ => hF k), Finset.sum_ite_eq]
    exact if_pos (Finset.mem_univ g)
  have hideal : idealWinProb (constQ Aux g) a0 = 1 / p8 := by
    unfold idealWinProb
    rw [hsum, ← card_key_q]
    exact div_aux _ _ hcK hcO
  have hmass : law.mass (fun ω => ((constQ Aux g).toAlg.output (key ω) (aux ω)).1 = key ω) = 1 / p8 := by
    have h1 := hU g (fun _ => True)
    have e2 : (fun ω => ((constQ Aux g).toAlg.output (key ω) (aux ω)).1 = key ω) =
        (fun ω => key ω = g ∧ True) := by
      funext ω
      apply propext
      have : ((constQ Aux g).toAlg.output (key ω) (aux ω)).1 = g := rfl
      rw [this]
      exact ⟨fun h => ⟨h.symm, trivial⟩, fun h => h.1.symm⟩
    rw [e2, h1, mass_true]
  rw [hmass, ← hideal]
  exact hε a0

/-! ## 5. Phased simulators: `N = Q_P + 8000 e + N_hon` as a theorem about the phase counts -/

/-- Sequential composition of query programs. -/
def _root_.AspisE2E.IdealKeyRecovery.QProg.bind {X Y R S : Type} :
    QProg X Y R → (R → QProg X Y S) → QProg X Y S
  | .ret r, k => k r
  | .query x f, k => .query x (fun y => (f y).bind k)

/-- Post-composition with a pure function. -/
def _root_.AspisE2E.IdealKeyRecovery.QProg.map {X Y R S : Type} (f : R → S) (p : QProg X Y R) :
    QProg X Y S :=
  p.bind (fun r => .ret (f r))

section Bind
variable {X Y R S : Type}

theorem run_bind (F : X → Y) (p : QProg X Y R) (k : R → QProg X Y S) :
    run F (p.bind k) = run F (k (run F p)) := by
  induction p with
  | ret r => rfl
  | query x f ih => simp only [QProg.bind, run]; exact ih (F x)

theorem qs_bind (F : X → Y) (p : QProg X Y R) (k : R → QProg X Y S) :
    qs F (p.bind k) = qs F p ++ qs F (k (run F p)) := by
  induction p with
  | ret r => simp [QProg.bind, qs, run]
  | query x f ih => simp only [QProg.bind, qs, run, List.cons_append]; rw [ih (F x)]

theorem run_map (F : X → Y) (f : R → S) (p : QProg X Y R) :
    run F (p.map f) = f (run F p) := by
  unfold QProg.map; rw [run_bind]; rfl

theorem qs_map (F : X → Y) (f : R → S) (p : QProg X Y R) :
    qs F (p.map f) = qs F p := by
  unfold QProg.map; rw [qs_bind]; simp [qs]

theorem qs_length_bind_le (F : X → Y) (p : QProg X Y R) (k : R → QProg X Y S) (a b : Nat)
    (hp : (qs F p).length ≤ a) (hk : ∀ r, (qs F (k r)).length ≤ b) :
    (qs F (p.bind k)).length ≤ a + b := by
  rw [qs_bind, List.length_append]
  exact Nat.add_le_add hp (hk _)

end Bind

/-- Query programs of the reduction against the key derivation. -/
abbrev KQ (R : Type) := QProg (Key × Option Key) Key R

/-- A reduction for one user, in three phases that reach the key derivation only through the
oracle: `adv` runs the adversary and computes everything of the experiment up to its candidate
extraction; `ext` runs the extractor on what `adv` produced; `hon` computes the honest public data
that the winning event reads and returns the secret keys of the candidates.  Its input is exactly what
N1 gives: auxiliary data independent of the challenge key, `ownerKey nk`, and the nullifiers
`nullifierHash nk s` for the salts `s` it chooses. -/
structure SimPhases (Aux A1 A2 : Type) where
  salts : Aux → List Key
  adv : Aux → Key → List Key → KQ A1
  ext : A1 → KQ A2
  hon : A2 → KQ (List Key)

/-- The whole program: `adv`, then `ext`, then `hon`. -/
def SimPhases.prog {Aux A1 A2 : Type} (S : SimPhases Aux A1 A2) (a : Aux) (pk : Key)
    (nfs : List Key) : KQ (List Key) :=
  (S.adv a pk nfs).bind (fun r1 => (S.ext r1).bind S.hon)

/-- The key-recovery algorithm: output the secret key of the first candidate. -/
def SimPhases.toQAlg {Aux A1 A2 : Type} (S : SimPhases Aux A1 A2) : QAlg Aux where
  salts := S.salts
  prog := fun a pk nfs => (S.prog a pk nfs).map (fun l => l.headD 0)

/-- Per-phase counts of oracle queries (key-derivation evaluations; each is at least one
permutation call, so these are bounded by the corresponding permutation-call budgets). -/
structure PhaseCounts {Aux A1 A2 : Type} (S : SimPhases Aux A1 A2) (QP E NH : Nat) : Prop where
  adv : ∀ a pk nfs (F : Key × Option Key → Key), (qs F (S.adv a pk nfs)).length ≤ QP
  ext : ∀ r (F : Key × Option Key → Key), (qs F (S.ext r)).length ≤ E
  hon : ∀ r (F : Key × Option Key → Key), (qs F (S.hon r)).length ≤ NH

/-- **The budget decomposition `N = Q_P + E + N_hon`** (with `E = 8000 e` for `e` extractor calls). -/
theorem phase_count {Aux A1 A2 : Type} (S : SimPhases Aux A1 A2) (QP E NH : Nat)
    (h : PhaseCounts S QP E NH) : S.toQAlg.QCountLe (QP + E + NH) := by
  intro a pk nfs F
  show (qs F ((S.prog a pk nfs).map (fun l => l.headD 0))).length ≤ QP + E + NH
  rw [qs_map]
  unfold SimPhases.prog
  have hext : ∀ r1, (qs F ((S.ext r1).bind S.hon)).length ≤ E + NH := fun r1 =>
    qs_length_bind_le F _ _ E NH (h.ext r1 F) (fun r2 => h.hon r2 F)
  exact qs_length_bind_le F _ _ QP (E + NH) (h.adv a pk nfs F) hext |>.trans (by omega)

/-- Faithfulness of the simulation: on every draw of the experiment, running the program against
the real key derivation, from the challenge and the auxiliary data only, returns the secret keys of
the experiment's own candidates.  NAMED OPEN PREMISE: it says that the experiment's candidate list
is a function of (auxiliary data, `ownerKey nk`, nullifiers of chosen salts); proving it for the
redirect experiment is the independence of the honest transcript from the key (HVZK of the
translated prover, the wallet's ciphertexts: item M-F2-6 of the plan). -/
def SimFaithful {Ω Aux A1 A2 : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux)
    (cands : Ω → List (AspisRR.Public × Wspend)) (S : SimPhases Aux A1 A2) : Prop :=
  ∀ ω ∈ law.weights.map Prod.fst,
    run realKDF (S.prog (aux ω) (R0P.ownerKey (key ω))
        ((S.salts (aux ω)).map (R0P.nullifierHash (key ω)))) = (cands ω).map (fun c => c.2.sk)

/-- `hRed` is a theorem: with at most one candidate per draw, a candidate with the key makes the
reduction output the key. -/
theorem sim_hRed {Ω Aux A1 A2 : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux)
    (cands : Ω → List (AspisRR.Public × Wspend)) (S : SimPhases Aux A1 A2)
    (hF : SimFaithful law key aux cands S)
    (hOne : ∀ ω ∈ law.weights.map Prod.fst, (cands ω).length ≤ 1) :
    ∀ ω ∈ law.weights.map Prod.fst,
      (∃ x w, (x, w) ∈ cands ω ∧ w.sk = key ω) →
        (S.toQAlg.toAlg.output (key ω) (aux ω)).1 = key ω := by
  intro ω hω ⟨x, w, hmem, hsk⟩
  have hrun := hF ω hω
  have hlen := hOne ω hω
  have hl : cands ω = [(x, w)] := by
    generalize cands ω = l at hmem hlen
    match l, hmem, hlen with
    | [c], hm, _ => simp at hm; rw [hm]
    | [], hm, _ => simp at hm
    | _ :: _ :: _, _, hl => simp at hl
  have hout : (S.toQAlg.toAlg.output (key ω) (aux ω)).1 =
      ((run realKDF (S.prog (aux ω) (R0P.ownerKey (key ω))
        ((S.salts (aux ω)).map (R0P.nullifierHash (key ω))))).headD 0) := by
    show run realKDF ((S.prog _ _ _).map (fun l => l.headD 0)) = _
    rw [run_map]
    rfl
  rw [hout, hrun, hl]
  simpa using hsk

/-! ## 6. The witness term, support-restricted, with N1 part 1 from the random-oracle lemma -/

theorem witness_mass_le_ideal {Ω : Type} (law : Law Ω) (NU : Nat) (key : Ω → Fin NU → Key)
    (handed : Ω → List AspisRR.Public) (cands : Ω → List (AspisRR.Public × Wspend))
    (hHon : ∀ ω ∈ law.weights.map Prod.fst,
      ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω i) salt)
    (Aux : Fin NU → Type) (aux : ∀ i, Ω → Aux i) (A : ∀ i, QAlg (Aux i)) (N : Nat)
    (hRed : ∀ i, ∀ ω ∈ law.weights.map Prod.fst,
      (∃ x w, (x, w) ∈ cands ω ∧ w.sk = key ω i) →
        ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
    (hUnif : ∀ i, KeyUniformIndep law (fun ω => key ω i) (aux i))
    (hCount : ∀ i, (A i).QCountLe N)
    (hROM : ∀ i, KDFRandomOracle law (fun ω => key ω i) (aux i) (A i))
    (collFound : Ω → Prop)
    (hCollRed : ∀ ω ∈ law.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω)) (cands ω) → collFound ω)
    (hCR : Poseidon2CR4Bound law.mass N epsP2Coll collFound) :
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω)) ≤ epsB4 NU N + epsP2Coll N := by
  have hstep : ∀ ω ∈ law.weights.map Prod.fst,
      WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS (handed ω) (cands ω) →
      (∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i) ∨ collFound ω := by
    intro ω hω hw
    have hHon' : ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ k ∈ (List.finRange NU).map (key ω), ∃ salt : Key,
          u.nullifier = R0P.nullifierHash k salt := by
      intro u hu
      obtain ⟨i, salt, h⟩ := hHon ω hω u hu
      exact ⟨key ω i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, salt, h⟩
    rcases witnessWin_key_or_collision _ _ _ hHon' hw with ⟨x, w, hmem, hk⟩ | hc
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp hk
      exact Or.inl ⟨i, hRed i ω hω ⟨x, w, hmem, hi.symm⟩⟩
    · exact Or.inr (hCollRed ω hω hc)
  have h1 := AspisRR.RealDelivered.mass_mono_support law _ _ hstep
  have h2 := AspisRR.RealComposition.mass_or_le law
    (fun ω => ∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i) collFound
  have h3 : law.mass (fun ω => ∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i) ≤
      (NU : ℚ) * epsKeyRec N :=
    mass_exists_fin_le law (fun i ω => ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
      (epsKeyRec N)
      (fun i => n1_of_kdf_random_oracle law (fun ω => key ω i) (aux i) (A i) N (hROM i) (hCount i)
        (hUnif i) (toAlg_countLe (A i) N (hCount i)))
  have h4 := hCR.2.2
  unfold epsB4
  linarith

/-- The witness term with the per-user reductions built from phased simulators: `hRed` from
`SimFaithful` (`sim_hRed`), `hCount` from the phase counts (`phase_count`), the bound
`epsB4 NU N + epsP2Coll N` with `N = Q_P + 8000 e + N_hon`. -/
theorem witness_mass_le_phased {Ω : Type} (law : Law Ω) (NU : Nat) (key : Ω → Fin NU → Key)
    (handed : Ω → List AspisRR.Public) (cands : Ω → List (AspisRR.Public × Wspend))
    (hHon : ∀ ω ∈ law.weights.map Prod.fst,
      ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω i) salt)
    (hOne : ∀ ω ∈ law.weights.map Prod.fst, (cands ω).length ≤ 1)
    (Aux A1 A2 : Fin NU → Type) (aux : ∀ i, Ω → Aux i) (S : ∀ i, SimPhases (Aux i) (A1 i) (A2 i))
    (QP e NH : Nat)
    (hFaith : ∀ i, SimFaithful law (fun ω => key ω i) (aux i) cands (S i))
    (hPh : ∀ i, PhaseCounts (S i) QP (8000 * e) NH)
    (hUnif : ∀ i, KeyUniformIndep law (fun ω => key ω i) (aux i))
    (hROM : ∀ i, KDFRandomOracle law (fun ω => key ω i) (aux i) (S i).toQAlg)
    (collFound : Ω → Prop)
    (hCollRed : ∀ ω ∈ law.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω)) (cands ω) → collFound ω)
    (hCR : Poseidon2CR4Bound law.mass (QP + 8000 * e + NH) epsP2Coll collFound) :
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω)) ≤
      epsB4 NU (QP + 8000 * e + NH) + epsP2Coll (QP + 8000 * e + NH) :=
  witness_mass_le_ideal law NU key handed cands hHon Aux aux (fun i => (S i).toQAlg)
    (QP + 8000 * e + NH)
    (fun i => sim_hRed law (fun ω => key ω i) (aux i) cands (S i) (hFaith i) hOne)
    hUnif (fun i => phase_count (S i) QP (8000 * e) NH (hPh i)) hROM collFound hCollRed hCR

/-! ## 7. `hUnif`: key uniformity from a measure-preserving key shift -/

theorem sum_mass_partition {Ω : Type} (law : Law Ω) (key : Ω → Key) (P : Ω → Prop) :
    ∑ k : Key, law.mass (fun ω => key ω = k ∧ P ω) = law.mass P := by
  unfold Law.mass
  have hl : ∀ l : List (Ω × ℚ),
      ∑ k : Key, (l.map fun z => @ite ℚ (key z.1 = k ∧ P z.1) (Classical.propDecidable _) z.2 0).sum =
      (l.map fun z => @ite ℚ (P z.1) (Classical.propDecidable _) z.2 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      have hz : ∑ k : Key, @ite ℚ (key z.1 = k ∧ P z.1) (Classical.propDecidable _) z.2 0 =
          @ite ℚ (P z.1) (Classical.propDecidable _) z.2 0 := by
        by_cases hp : P z.1
        · rw [if_pos hp, Finset.sum_eq_single (key z.1)]
          · rw [if_pos ⟨rfl, hp⟩]
          · intro b _ hb
            rw [if_neg]
            rintro ⟨h, _⟩
            exact hb h.symm
          · intro h
            exact absurd (Finset.mem_univ _) h
        · rw [if_neg hp]
          apply Finset.sum_eq_zero
          intro b _
          rw [if_neg]
          rintro ⟨_, h⟩
          exact hp h
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      rw [hz]
  exact hl law.weights

/-- `KeyUniformIndep` follows from a measure-preserving shift of the key that fixes the auxiliary
data: for every pair of keys `k, k'` a bijection `τ` of the draws preserving the law (`∀ F, mass (F ∘ τ)
= mass F`) that carries the event `key = k` onto `key = k'` and does not change `aux`.  This is
the shape of an experiment whose tape draws the key uniformly (`F_p^8` is a group) and builds
everything else from the auxiliary data. -/
theorem keyUniformIndep_of_shift {Ω Aux : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux)
    (hshift : ∀ k k' : Key, ∃ τ : Equiv.Perm Ω,
      (∀ F : Ω → Prop, law.mass (fun ω => F (τ ω)) = law.mass F) ∧
      ∀ ω, (key (τ ω) = k' ↔ key ω = k) ∧ aux (τ ω) = aux ω) :
    KeyUniformIndep law key aux := by
  intro k E
  have hconst : ∀ k', law.mass (fun ω => key ω = k' ∧ E (aux ω)) =
      law.mass (fun ω => key ω = k ∧ E (aux ω)) := by
    intro k'
    obtain ⟨τ, hτ, hk⟩ := hshift k k'
    rw [← hτ (fun ω => key ω = k' ∧ E (aux ω))]
    congr 1
    funext ω
    apply propext
    rw [(hk ω).2, (hk ω).1]
  have hsum := sum_mass_partition law key (fun ω => E (aux ω))
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [card_key_q] at hsum
  have hp := p8_pos
  rw [eq_div_iff hp.ne']
  linarith

end AspisE2E.F2WitnessIdeal

#print axioms AspisE2E.F2WitnessIdeal.card_key
#print axioms AspisE2E.F2WitnessIdeal.idealWinProb_le
#print axioms AspisE2E.F2WitnessIdeal.n1_of_kdf_random_oracle
#print axioms AspisE2E.F2WitnessIdeal.kdfRandomOracle_constGuess
#print axioms AspisE2E.F2WitnessIdeal.phase_count
#print axioms AspisE2E.F2WitnessIdeal.sim_hRed
#print axioms AspisE2E.F2WitnessIdeal.witness_mass_le_ideal
#print axioms AspisE2E.F2WitnessIdeal.witness_mass_le_phased
#print axioms AspisE2E.F2WitnessIdeal.keyUniformIndep_of_shift
