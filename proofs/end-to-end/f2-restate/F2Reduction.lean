import F2WitnessIdeal

/-!
# F2Reduction — the per-user key-recovery reduction, constructed

Job gm-f2red, 11 December 2026.  Result record: `docs/end-to-end/F2-RESTATE-RESULT.md`, section 7.

`F2WitnessIdeal` left the reduction abstract: a `SimPhases` simulator with the premises `SimFaithful`
and `PhaseCounts`.  This module builds the simulator.

## The game it is built for

The witness game of the redirect chain (`AspisRR.RealWitnessGame`) gives the adversary only the
oracle data and the answers of the public-statement oracle `pubOracle d.family`; the extractor then
reads the simulated journal.  A candidate list is therefore a function of (i) the key-independent
view `aux`, (ii) the answers of the public-statement oracle, (iii) the adversary's and extractor's
own evaluations of the key derivation.  `Inter` is the adversary with BOTH oracles explicit: a query
tree whose nodes are public-statement queries and key-derivation (Poseidon2) queries.  A key-derivation
query node is the only way such an adversary reaches the derivation, so the number of those nodes is
its `Q_P` in the literal sense of the ideal-permutation model.

## The reduction (`RedData.toSim`)

`RedData` is the data of one reduction for user `u`:

* `salts`: the salts for which it asks the challenge nullifiers;
* `pre`: the honest public data, computed from the challenge `(ownerKey nk, nullifiers)` by a query
  program (its queries are the counted honest Poseidon2 computations);
* `ans`: the public-statement oracle answered from that data;
* `adv`: the adversary tree, run against `ans` (public nodes) and the key-derivation oracle (kdf nodes);
* `ext`: the extractor and candidate scan, a query program.

`RedData.toSim` is the three-phase `SimPhases`: phase `adv` = `pre` then `adv`; phase `ext` = `ext`;
phase `hon` returns the secret keys of the candidates.

## What is proved

* `run_toKQ`, `qs_toKQ`: running the compiled program is evaluating the tree, and its queries are the
  tree's kdf nodes.
* `simFaithful_toSim`: `SimFaithful` for the constructed reduction, from two statements
  `hReal` (the experiment's candidate list IS the evaluation of this adversary and extractor against
  the real derivation and the experiment's public answers: the definition of the game) and
  `hFac` (the public answers of the draw are the answers computed from the challenge alone,
  `RedData.table`: the exact missing lemma, item M-F2-6, not proved here for the redirect chain).
* `phaseCounts_toSim`: `PhaseCounts (toSim) (NPre + QA) E 0`: the budget is the honest
  precomputation, plus the adversary's kdf nodes, plus the extractor.
* `witness_mass_le_constructed`: `witness_mass_le_phased` with the simulator constructed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.F2Reduction

open HonestCall
open AspisE2E.WitnessHardnessN1
open AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisR1.SpendRelation (Wspend)
open AspisRR.RealDeliveredB (WitnessWinAnyX)
open Classical

/-! ## 1. Adversary trees with the public-statement oracle and the key-derivation oracle -/

/-- A query tree with two oracles: `pub` asks the public-statement oracle (the answers of
`pubOracle`), `kdf` asks the key derivation (the Poseidon2 evaluations the adversary pays for). -/
inductive Inter (Req Pub R : Type) where
  | done : R → Inter Req Pub R
  | pub : Req → (Option Pub → Inter Req Pub R) → Inter Req Pub R
  | kdf : (Key × Option Key) → (Key → Inter Req Pub R) → Inter Req Pub R

namespace Inter

variable {Req Pub R : Type}

/-- Evaluation against a public-statement oracle `O` and a key derivation `F`: the result and the
statements handed out (as `AspisRR.RealWitnessGame.qeval` records them). -/
def eval (O : Req → Option Pub) (F : Key × Option Key → Key) : Inter Req Pub R → R × List Pub
  | .done r => (r, [])
  | .pub q k => (((k (O q)).eval O F).1, (O q).toList ++ ((k (O q)).eval O F).2)
  | .kdf x k => (k (F x)).eval O F

/-- The key-derivation points the evaluation queries, in order. -/
def kdfQs (O : Req → Option Pub) (F : Key × Option Key → Key) : Inter Req Pub R → List (Key × Option Key)
  | .done _ => []
  | .pub q k => (k (O q)).kdfQs O F
  | .kdf x k => x :: (k (F x)).kdfQs O F

/-- The query program that answers the public nodes from `O` and sends the kdf nodes to the oracle. -/
def toKQ (O : Req → Option Pub) : Inter Req Pub R → KQ (R × List Pub)
  | .done r => .ret (r, [])
  | .pub q k => ((k (O q)).toKQ O).map (fun z => (z.1, (O q).toList ++ z.2))
  | .kdf x k => .query x (fun y => (k y).toKQ O)

theorem run_toKQ (O : Req → Option Pub) (F : Key × Option Key → Key) (p : Inter Req Pub R) :
    run F (p.toKQ O) = p.eval O F := by
  induction p with
  | done r => rfl
  | pub q k ih =>
    simp only [toKQ, eval]
    rw [run_map, ih (O q)]
  | kdf x k ih =>
    simp only [toKQ, eval, run]
    exact ih (F x)

theorem qs_toKQ (O : Req → Option Pub) (F : Key × Option Key → Key) (p : Inter Req Pub R) :
    qs F (p.toKQ O) = p.kdfQs O F := by
  induction p with
  | done r => rfl
  | pub q k ih =>
    simp only [toKQ, kdfQs]
    rw [qs_map, ih (O q)]
  | kdf x k ih =>
    simp only [toKQ, kdfQs, qs]
    rw [ih (F x)]

end Inter

/-! ## 2. The reduction -/

/-- The data of the reduction for one user.  `Tbl` is the honest public data computed from the
challenge, `J` the adversary's intermediate result (the simulated journal). -/
structure RedData (Aux Req Tbl J : Type) where
  salts : Aux → List Key
  pre : Aux → Key → List Key → KQ Tbl
  ans : Aux → Tbl → Req → Option AspisRR.Public
  adv : Aux → Inter Req AspisRR.Public J
  ext : J × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend))

namespace RedData

variable {Aux Req Tbl J : Type}

/-- The three-phase simulator: `pre` then the adversary tree (public nodes answered from the
challenge table, kdf nodes sent to the oracle); then the extractor; then the secret keys of the
candidates. -/
def toSim (D : RedData Aux Req Tbl J) :
    SimPhases Aux (J × List AspisRR.Public) (List (AspisRR.Public × Wspend)) where
  salts := D.salts
  adv := fun a pk nfs => (D.pre a pk nfs).bind (fun t => (D.adv a).toKQ (D.ans a t))
  ext := D.ext
  hon := fun cs => .ret (cs.map (fun c => c.2.sk))

/-- The honest public data that the reduction computes from the challenge of key `nk` (the owner key
and the nullifiers of its salts), against the real key derivation. -/
def table (D : RedData Aux Req Tbl J) (a : Aux) (nk : Key) : Tbl :=
  run realKDF (D.pre a (R0P.ownerKey nk) ((D.salts a).map (R0P.nullifierHash nk)))

/-- The candidate list of the game against the public answers `O`: the adversary tree against the
real key derivation, then the extractor. -/
def realCands (D : RedData Aux Req Tbl J) (a : Aux) (O : Req → Option AspisRR.Public) :
    List (AspisRR.Public × Wspend) :=
  run realKDF (D.ext ((D.adv a).eval O realKDF))

end RedData

/-! ## 3. `SimFaithful` for the constructed reduction -/

/-- **`SimFaithful` is a theorem for the constructed reduction.**

* `hReal` (definition of the game): the candidate list of each draw is the evaluation of the
  adversary tree and the extractor against the real key derivation and the draw's public answers.
* `hFac` (the exact missing lemma, M-F2-6): the draw's public answers are the answers computed
  from the challenge alone: `ans` applied to `table`, the honest data the reduction computes from
  `ownerKey nk` and the nullifiers of its salts.  For the redirect chain this is the statement that the
  public inputs of the honest rows depend on the honest key only through `ownerKey` and `nullifierHash`
  (it also needs the other users' keys and notes to be in `aux`). -/
theorem simFaithful_toSim {Ω Aux Req Tbl J : Type} (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux)
    (cands : Ω → List (AspisRR.Public × Wspend)) (D : RedData Aux Req Tbl J)
    (pubAns : Ω → Req → Option AspisRR.Public)
    (hReal : ∀ ω ∈ law.weights.map Prod.fst, cands ω = D.realCands (aux ω) (pubAns ω))
    (hFac : ∀ ω ∈ law.weights.map Prod.fst, pubAns ω = D.ans (aux ω) (D.table (aux ω) (key ω))) :
    SimFaithful law key aux cands D.toSim := by
  intro ω hω
  have h1 := hReal ω hω
  have h2 := hFac ω hω
  unfold SimPhases.prog
  simp only [RedData.toSim, AspisE2E.F2WitnessIdeal.run_bind, Inter.run_toKQ]
  rw [h1, h2]
  rfl

/-! ## 4. `PhaseCounts` for the constructed reduction -/

/-- **`PhaseCounts` is a theorem for the constructed reduction**: the adversary phase makes at most
`NPre` (honest precomputation) plus `QA` (kdf nodes of the adversary tree) queries, the extractor at
most `E`, and the last phase none. -/
theorem phaseCounts_toSim {Aux Req Tbl J : Type} (D : RedData Aux Req Tbl J) (NPre QA E NH : Nat)
    (hpre : ∀ a pk nfs (F : Key × Option Key → Key), (qs F (D.pre a pk nfs)).length ≤ NPre)
    (hadv : ∀ a (O : Req → Option AspisRR.Public) (F : Key × Option Key → Key),
      ((D.adv a).kdfQs O F).length ≤ QA)
    (hext : ∀ r (F : Key × Option Key → Key), (qs F (D.ext r)).length ≤ E) :
    PhaseCounts D.toSim (NPre + QA) E NH where
  adv := by
    intro a pk nfs F
    exact qs_length_bind_le F _ _ NPre QA (hpre a pk nfs F) (fun t => by
      rw [Inter.qs_toKQ]; exact hadv a _ F)
  ext := hext
  hon := by
    intro r F
    simp [RedData.toSim, qs]

/-- `PhaseCounts` for the constructed reduction at any budget `QP >= NPre + QA` and any `NH`. -/
theorem phaseCounts_toSim_le {Aux Req Tbl J : Type} (D : RedData Aux Req Tbl J)
    (NPre QA QP E NH : Nat) (hQ : NPre + QA ≤ QP)
    (hpre : ∀ a pk nfs (F : Key × Option Key → Key), (qs F (D.pre a pk nfs)).length ≤ NPre)
    (hadv : ∀ a (O : Req → Option AspisRR.Public) (F : Key × Option Key → Key),
      ((D.adv a).kdfQs O F).length ≤ QA)
    (hext : ∀ r (F : Key × Option Key → Key), (qs F (D.ext r)).length ≤ E) :
    PhaseCounts D.toSim QP E NH := by
  have h := phaseCounts_toSim D NPre QA E NH hpre hadv hext
  exact ⟨fun a pk nfs F => (h.adv a pk nfs F).trans hQ, h.ext, h.hon⟩

/-! ## 5. The witness term with the reduction constructed -/

/-- `witness_mass_le_phased` with the simulator constructed: `hFaith` and `hPh` are replaced by
`hReal`, `hFac` and the three count bounds of `D`.  The budget is `N = (NPre + QA) + 8000 e + 0`. -/
theorem witness_mass_le_constructed {Ω : Type} (law : Law Ω) (NU : Nat) (key : Ω → Fin NU → Key)
    (handed : Ω → List AspisRR.Public) (cands : Ω → List (AspisRR.Public × Wspend))
    (hHon : ∀ ω ∈ law.weights.map Prod.fst,
      ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω i) salt)
    (hOne : ∀ ω ∈ law.weights.map Prod.fst, (cands ω).length ≤ 1)
    (Aux Req Tbl J : Fin NU → Type) (aux : ∀ i, Ω → Aux i)
    (D : ∀ i, RedData (Aux i) (Req i) (Tbl i) (J i))
    (pubAns : ∀ i, Ω → Req i → Option AspisRR.Public)
    (NPre QA e : Nat)
    (hReal : ∀ i, ∀ ω ∈ law.weights.map Prod.fst, cands ω = (D i).realCands (aux i ω) (pubAns i ω))
    (hFac : ∀ i, ∀ ω ∈ law.weights.map Prod.fst,
      pubAns i ω = (D i).ans (aux i ω) ((D i).table (aux i ω) (key ω i)))
    (hpre : ∀ i a pk nfs (F : Key × Option Key → Key), (qs F ((D i).pre a pk nfs)).length ≤ NPre)
    (hadv : ∀ i a (O : Req i → Option AspisRR.Public) (F : Key × Option Key → Key),
      (((D i).adv a).kdfQs O F).length ≤ QA)
    (hext : ∀ i r (F : Key × Option Key → Key), (qs F ((D i).ext r)).length ≤ 8000 * e)
    (hUnif : ∀ i, KeyUniformIndep law (fun ω => key ω i) (aux i))
    (hROM : ∀ i, KDFRandomOracle law (fun ω => key ω i) (aux i) ((D i).toSim).toQAlg)
    (collFound : Ω → Prop)
    (hCollRed : ∀ ω ∈ law.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω)) (cands ω) → collFound ω)
    (hCR : Poseidon2CR4Bound law.mass ((NPre + QA) + 8000 * e + 0) epsP2Coll collFound) :
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω)) ≤
      epsB4 NU ((NPre + QA) + 8000 * e + 0) + epsP2Coll ((NPre + QA) + 8000 * e + 0) :=
  witness_mass_le_phased law NU key handed cands hHon hOne Aux
    (fun i => J i × List AspisRR.Public) (fun _ => List (AspisRR.Public × Wspend)) aux
    (fun i => (D i).toSim) (NPre + QA) e 0
    (fun i => simFaithful_toSim law (fun ω => key ω i) (aux i) cands (D i) (pubAns i)
      (hReal i) (hFac i))
    (fun i => phaseCounts_toSim (D i) NPre QA (8000 * e) 0 (hpre i) (hadv i) (hext i))
    hUnif hROM collFound hCollRed hCR

end AspisE2E.F2Reduction

#print axioms AspisE2E.F2Reduction.Inter.run_toKQ
#print axioms AspisE2E.F2Reduction.Inter.qs_toKQ
#print axioms AspisE2E.F2Reduction.simFaithful_toSim
#print axioms AspisE2E.F2Reduction.phaseCounts_toSim
#print axioms AspisE2E.F2Reduction.witness_mass_le_constructed
#print axioms AspisE2E.F2Reduction.phaseCounts_toSim_le
