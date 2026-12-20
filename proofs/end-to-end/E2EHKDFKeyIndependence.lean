import F2NonVacuity
import ProgramFiniteBind

/-!
# E2EHKDFKeyIndependence — Adopted HKDF-SHA256 PRF key-independence assumption and ideal key product

Owner decision, 13 December 2026 (building on the 10 December 2026 standard cryptographic
assumptions policy, `F2F3-PLAN.md` Q1–Q11 and Q7): adopt one named HKDF-SHA256 PRF
key-independence assumption with explicit advantage bound and literature citations, matching the
exact wallet key derivation in `crates/aspis-pq-notes/src/kdf.rs` and
`demo-solflare-browser/web/keys.js`.

Contents:
1. Exact domain-separation labels and derivation structure from `crates/aspis-pq-notes/src/kdf.rs`
   and `demo-solflare-browser/web/keys.js`, plus the explicit advantage bound
   `epsHKDFKeyIndep epsPrf NU t Q = NU * (4 * epsPrf t Q)` and concrete SHA-256 PRF instantiation
   `epsSha256Prf t Q = (t + Q) / 2^128`.
2. Named Lean assumption `HKDFKeyIndependence` (stated as a `def ... : Prop`, never as a Lean
   `axiom`), together with its monotonicity lemma and satisfiability witness.
3. Explicit independent-uniform-key product law `idealKeyProduct baseLaw NU` over
   `Base × (Fin NU → Key)`, together with the **proved theorem** `idealKeyProduct_keyUniformIndep`
   (and its pushforward `push_idealKeyProduct_keyUniformIndep`): `KeyUniformIndep` holds
   unconditionally for every user `u : Fin NU` against any auxiliary view that does not read
   coordinate `u` (including views reading `Base` and every other user's key `v ≠ u`).
4. Replacement of `hUnif` in `F2WitnessIdeal.witness_mass_le_ideal` by `HKDFKeyIndependence`
   (`witness_mass_le_ideal_of_hkdf_prf`).

No `sorry`, no `native_decide`, no new `axiom`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.HKDFKeyIndep

open Classical
open scoped BigOperators
open HonestCall
open ManySpend.FiniteLaw (bind point expectation expectation_bind expectation_point)
open AspisE2E.WitnessHardnessN1 (Key KeyUniformIndep p8 epsB4 Poseidon2CR4Bound)
open AspisE2E.F2WitnessIdeal (QAlg KDFRandomOracle witness_mass_le_ideal keyUniformIndep_of_shift
  card_key_q)
open AspisE2E.F2NonVacuity (uniformKey uniformKey_mass)
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisR1.SpendRelation (Wspend)
open AspisRR.RealDeliveredB (WitnessWinAnyX)

/-! ## 1. Exact `kdf.rs` derivation labels and advantage bound -/

/-- Exact Solflare sign-in message (`crates/aspis-pq-notes/src/kdf.rs:36-37`,
`demo-solflare-browser/web/keys.js:7`). -/
def solflareSignMessageV1 : String :=
  "Aspis key derivation\nSite: aspis.djbmaths.uk\nVersion: 1\nOnly sign this on aspis.djbmaths.uk."

/-- Exact HKDF-SHA256 salt for per-account seed derivation (`crates/aspis-pq-notes/src/kdf.rs:40`,
`demo-solflare-browser/web/keys.js:11`). -/
def solflareSeedHkdfSaltV1 : String := "aspis-wallet-seed-v1"

/-- Info string for account seed `N` (`crates/aspis-pq-notes/src/kdf.rs:213`,
`demo-solflare-browser/web/keys.js:4`): `"account/{N}"`. -/
def accountSeedInfo (accountIndex : Nat) : String := s!"account/{accountIndex}"

/-- Counter-mode SHA-256 label for `nullifier_key` (`crates/aspis-pq-notes/src/kdf.rs:43, 325`):
`SHA-256("aspis/identity-key/v1" || account_seed || u32_le(counter))`, rejection-sampled into
8 canonical M31 limbs (`F_p^8`), followed by `owner_key = Poseidon2(nullifier_key)`
(`crates/aspis-pq-notes/src/kdf.rs:287`). -/
def legacyIdentityKeyLabelV1 : String := "aspis/identity-key/v1"

/-- Legacy v1 viewing-key SHA-256 prefix (`crates/aspis-pq-notes/src/kdf.rs:46, 242`). -/
def legacyViewingKeyLabelV1 : String := "aspis/view-key/v1"

/-- Domain-separated HKDF-SHA256 salt for v2 post-quantum subkeys
(`crates/aspis-pq-notes/src/kdf.rs:49, 260, 272`). -/
def pqAccountKdfSaltV2 : String := "aspis:pq-notes:v2:account-kdf"

/-- HKDF-SHA256 info string for the 32-byte X-Wing decapsulation seed
(`crates/aspis-pq-notes/src/kdf.rs:52, 262`). -/
def pqXwingKeyInfoV2 : String := "aspis/pq-xwing-key/v2"

/-- HKDF-SHA256 info string for the 32-byte symmetric change-note master key
(`crates/aspis-pq-notes/src/kdf.rs:55, 274`). -/
def pqChangeKeyInfoV2 : String := "aspis/pq-change-key/v2"

/-- Standard concrete PRF advantage for one HKDF-SHA256 / SHA-256 derivation step against an
adversary running in computation time `t` and making `Q` oracle queries: `(t + Q) / 2^128`. -/
def epsSha256Prf (t Q : Nat) : ℚ := ((t : ℚ) + (Q : ℚ)) / (2 : ℚ) ^ 128

/-- Multi-user HKDF-SHA256 key-independence advantage bound across `NU` users, each performing four
domain-separated key-derivation steps from their Q7 secret Solflare signature:
1. `account_seed` via `HKDF-SHA256(salt = "aspis-wallet-seed-v1", ikm = sig, info = "account/{N}")`
   (`crates/aspis-pq-notes/src/kdf.rs:208-218`, `demo-solflare-browser/web/keys.js:9-12`);
2. `nullifier_key` via counter-mode SHA-256 with label `"aspis/identity-key/v1"` and rejection
   sampling into `F_p^8` (`crates/aspis-pq-notes/src/kdf.rs:316-350`);
3. `xwing_seed` via `HKDF-SHA256(salt = "aspis:pq-notes:v2:account-kdf", ikm = account_seed, info = "aspis/pq-xwing-key/v2")`
   (`crates/aspis-pq-notes/src/kdf.rs:259-267`);
4. `change_key` via `HKDF-SHA256(salt = "aspis:pq-notes:v2:account-kdf", ikm = account_seed, info = "aspis/pq-change-key/v2")`
   (`crates/aspis-pq-notes/src/kdf.rs:271-277`).

Taking a union bound over the 4 derivations per user and `NU` users gives `NU * (4 * epsPrf t Q)`. -/
def epsHKDFKeyIndep (epsPrf : Nat → Nat → ℚ) (NU t Q : Nat) : ℚ :=
  (NU : ℚ) * (4 * epsPrf t Q)

/-- Concrete SHA-256 instantiation of `epsHKDFKeyIndep`: `NU * 4 * (t + Q) / 2^128`. -/
def epsHKDFKeyIndepSha256 (NU t Q : Nat) : ℚ :=
  epsHKDFKeyIndep epsSha256Prf NU t Q

theorem epsSha256Prf_nonneg (t Q : Nat) : 0 ≤ epsSha256Prf t Q := by
  unfold epsSha256Prf
  positivity

theorem epsHKDFKeyIndep_nonneg (epsPrf : Nat → Nat → ℚ) (NU t Q : Nat)
    (h : 0 ≤ epsPrf t Q) : 0 ≤ epsHKDFKeyIndep epsPrf NU t Q := by
  unfold epsHKDFKeyIndep
  have hNU : (0 : ℚ) ≤ (NU : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- At the F2 user regime `NU ≤ 2^20`, the concrete SHA-256 HKDF key-independence term is at most
`(t + Q) / (64 * 2^100)`, leaving 6 bits of headroom below the 100-bit target. -/
theorem epsHKDFKeyIndepSha256_le_headroom (NU t Q : Nat) (hNU : NU ≤ 2 ^ 20) :
    epsHKDFKeyIndepSha256 NU t Q ≤ ((t : ℚ) + (Q : ℚ)) / (64 * (2 : ℚ) ^ 100) := by
  unfold epsHKDFKeyIndepSha256 epsHKDFKeyIndep epsSha256Prf
  have hNUq : (NU : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hNU
  have htq : (0 : ℚ) ≤ (t : ℚ) + (Q : ℚ) := by positivity
  have hmul : (NU : ℚ) * (4 * (((t : ℚ) + (Q : ℚ)) / (2 : ℚ) ^ 128)) ≤
      (2 : ℚ) ^ 20 * (4 * (((t : ℚ) + (Q : ℚ)) / (2 : ℚ) ^ 128)) := by
    refine mul_le_mul_of_nonneg_right hNUq ?_
    positivity
  refine le_trans hmul ?_
  have hEq : (2 : ℚ) ^ 20 * (4 * (((t : ℚ) + (Q : ℚ)) / (2 : ℚ) ^ 128)) =
      ((t : ℚ) + (Q : ℚ)) / (64 * (2 : ℚ) ^ 100) := by
    ring
  exact le_of_eq hEq

/-! ## 2. Adopted named assumption `HKDFKeyIndependence` -/

/-- **ASSUMPTION `HKDFKeyIndependence` (HKDF-SHA256 PRF key independence), ADOPTED by the owner
on 13 December 2026** (under the 10 December 2026 standard cryptographic assumptions policy,
`F2F3-PLAN.md` Q1–Q11 and Q7 key custody).

Statement: for `NU` honest users whose per-user key tuples `(nk_u, xwingSeed_u, changeKey_u)` are
derived by `crates/aspis-pq-notes/src/kdf.rs` (`derive_account_seed_from_solflare_signature` at
lines 208–218, `derive_legacy_identity_key_v1` at lines 316–350, `derive_xwing_key_from_account_seed`
at lines 259–267, and `derive_change_key_from_account_seed` at lines 271–277; browser mirror
`demo-solflare-browser/web/keys.js:9-12`) from independent secret Q7 Ed25519 signatures, no
distinguisher event `E` computable within computation time `t` and oracle query budget `Q`
distinguishes the real derived-key experiment `realLaw` from the ideal experiment `idealLaw` (where
each user's `nk_u` is uniform on `F_p^8` independently of `(xwingSeed_u, changeKey_u)`, all other
users' keys, and the public schedule/plan) by more than `epsHKDFKeyIndep epsPrf NU t Q`.

Literature citations:
- H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  IETF RFC 5869, May 2010.
- H. Krawczyk, *Cryptographic Extraction and Key Derivation: The HKDF Scheme*,
  CRYPTO 2010, LNCS 6223, pp. 631–648 (IACR ePrint 2010/264).
- M. Bellare, *New Proofs for NMAC and HMAC: Security without Collision-Resistance*,
  CRYPTO 2006 / J. Cryptology 28(4), 2015 (HMAC-SHA256 PRF security).

Per-event reading (matching `N1KeyRecovery` and `KDFRandomOracle`): Lean functions are unbounded in
time, so the assumption is parameterized by the experiment pair `(realLaw, idealLaw)` and the
distinguisher event `E` actually realized by the `(t, Q)`-bounded security game. -/
def HKDFKeyIndependence {Ω : Type} (realLaw idealLaw : Law Ω)
    (epsPrf : Nat → Nat → ℚ) (NU t Q : Nat) (E : Ω → Prop) : Prop :=
  |realLaw.mass E - idealLaw.mass E| ≤ epsHKDFKeyIndep epsPrf NU t Q

theorem hkdfKeyIndependence_mass_le {Ω : Type} {realLaw idealLaw : Law Ω}
    {epsPrf : Nat → Nat → ℚ} {NU t Q : Nat} {E : Ω → Prop}
    (h : HKDFKeyIndependence realLaw idealLaw epsPrf NU t Q E) :
    realLaw.mass E ≤ idealLaw.mass E + epsHKDFKeyIndep epsPrf NU t Q := by
  have h1 : realLaw.mass E - idealLaw.mass E ≤ epsHKDFKeyIndep epsPrf NU t Q :=
    (le_abs_self _).trans h
  linarith

/-- Satisfiability witness: whenever `realLaw = idealLaw` and `0 ≤ epsPrf t Q`,
`HKDFKeyIndependence` holds for every event `E`. -/
theorem hkdfKeyIndependence_sat {Ω : Type} (law : Law Ω)
    (epsPrf : Nat → Nat → ℚ) (NU t Q : Nat) (hNonneg : 0 ≤ epsPrf t Q) (E : Ω → Prop) :
    HKDFKeyIndependence law law epsPrf NU t Q E := by
  unfold HKDFKeyIndependence
  rw [sub_self, abs_zero]
  exact epsHKDFKeyIndep_nonneg epsPrf NU t Q hNonneg

/-! ## 3. Independent-uniform-key ideal product law (`KeyUniformIndep` proved as a theorem) -/

/-- Pushforward of a `Law` without requiring a `Fintype` instance on the source type. -/
def pushLaw {T Z : Type} (L : Law T) (f : T → Z) : Law Z where
  weights := L.weights.map (fun z => (f z.1, z.2))
  nonnegative := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    exact L.nonnegative t ht
  normalized := by simpa only [List.map_map, Function.comp_def] using L.normalized

theorem mass_pushLaw {T Z : Type} (L : Law T) (f : T → Z) (event : Z → Prop) :
    (pushLaw L f).mass event = L.mass (fun t => event (f t)) := by
  simp only [Law.mass, pushLaw, List.map_map, Function.comp_def]

theorem expectation_pushLaw {T Z : Type} (L : Law T) (f : T → Z) (test : Z → ℚ) :
    expectation (pushLaw L f) test = expectation L (fun t => test (f t)) := by
  simp only [expectation, ManySpend.FiniteLaw.listExpect, pushLaw, List.map_map, Function.comp_def]

/-- Exact relation between `Law.mass` and `expectation`. -/
private theorem mass_eq_expectation {Ω : Type} (law : Law Ω) (E : Ω → Prop) :
    law.mass E = expectation law (fun ω => if E ω then 1 else 0) := by
  unfold Law.mass expectation ManySpend.FiniteLaw.listExpect
  congr 1
  apply List.map_congr_left
  intro z _
  by_cases h : E z.1 <;> simp [h]

/-- Uniform product distribution on `Fin m → Key`, defined recursively without evaluating
`(Fin m → Key)` as a flat finset. -/
def uniformKeys : (m : Nat) → Law (Fin m → Key)
  | 0 => point Fin.elim0
  | m + 1 => bind uniformKey (fun k => pushLaw (uniformKeys m) (fun rest => Fin.cons k rest))

/-- Ideal experiment law pairing an arbitrary base distribution `baseLaw` (holding all non-`nk`
randomness, including `xwingSeed`, `changeKey`, and schedule parameters) with `NU` independent
uniform nullifier keys on `F_p^8`. -/
def idealKeyProduct {Base : Type} (baseLaw : Law Base) (NU : Nat) :
    Law (Base × (Fin NU → Key)) :=
  bind baseLaw (fun b => pushLaw (uniformKeys NU) (fun ks => (b, ks)))

/-- Additive shift permutation on a single key coordinate. -/
private def keyShift (δ : Key) : Equiv.Perm Key where
  toFun := fun k => k + δ
  invFun := fun k => k - δ
  left_inv := fun k => add_sub_cancel_right k δ
  right_inv := fun k => sub_add_cancel k δ

/-- Coordinate-wise additive shift permutation on `Fin m → Key`. -/
private def shiftAt {m : Nat} (u : Fin m) (δ : Key) : Equiv.Perm (Fin m → Key) where
  toFun := fun ks => Function.update ks u (ks u + δ)
  invFun := fun ks => Function.update ks u (ks u - δ)
  left_inv := fun ks => by
    funext v
    by_cases hv : v = u
    · subst hv; simp [Function.update]
    · simp [Function.update, hv]
  right_inv := fun ks => by
    funext v
    by_cases hv : v = u
    · subst hv; simp [Function.update]
    · simp [Function.update, hv]

/-- `uniformKey` is invariant under additive shifts on `Key = F_p^8`. -/
private theorem uniformKey_shift_expectation (δ : Key) (f : Key → ℚ) :
    expectation uniformKey (fun k => f (k + δ)) = expectation uniformKey f := by
  have hexp : ∀ g : Key → ℚ,
      expectation uniformKey g = ∑ k : Key, (1 / (Fintype.card Key : ℚ)) * g k := by
    intro g
    unfold expectation ManySpend.FiniteLaw.listExpect uniformKey
    rw [List.map_map]
    rw [← Finset.sum_map_toList (Finset.univ : Finset Key)
      (fun k => (1 / (Fintype.card Key : ℚ)) * g k)]
    rfl
  rw [hexp, hexp]
  exact Fintype.sum_equiv (keyShift δ) _ _ (fun _ => rfl)

private theorem shiftAt_zero_cons {m : Nat} (δ : Key) (k : Key) (rest : Fin m → Key) :
    shiftAt (0 : Fin (m + 1)) δ (Fin.cons k rest) = Fin.cons (k + δ) rest := by
  funext v
  refine Fin.cases ?_ ?_ v
  · simp [shiftAt, Function.update]
  · intro j
    simp [shiftAt, Function.update]

private theorem shiftAt_succ_cons {m : Nat} (u : Fin m) (δ : Key) (k : Key) (rest : Fin m → Key) :
    shiftAt u.succ δ (Fin.cons k rest) = Fin.cons k (shiftAt u δ rest) := by
  funext v
  refine Fin.cases ?_ ?_ v
  · simp [shiftAt, Function.update, (Fin.succ_ne_zero u).symm]
  · intro j
    by_cases hj : j = u
    · subst hj; simp [shiftAt, Function.update]
    · have hne : j.succ ≠ u.succ := fun h => hj (Fin.succ_injective _ h)
      simp [shiftAt, Function.update, hj, hne]

/-- `uniformKeys m` is invariant under shifting any coordinate `u : Fin m` by `δ : Key`. -/
private theorem uniformKeys_shift_expectation :
    ∀ {m : Nat} (u : Fin m) (δ : Key) (f : (Fin m → Key) → ℚ),
      expectation (uniformKeys m) (fun ks => f (shiftAt u δ ks)) =
        expectation (uniformKeys m) f
  | 0, u, _, _ => Fin.elim0 u
  | m + 1, u, δ, f => by
    refine Fin.cases ?_ ?_ u
    · simp only [uniformKeys, expectation_bind, expectation_pushLaw, shiftAt_zero_cons]
      exact uniformKey_shift_expectation δ (fun k => expectation (uniformKeys m) (fun rest => f (Fin.cons k rest)))
    · intro j
      simp only [uniformKeys, expectation_bind, expectation_pushLaw, shiftAt_succ_cons]
      congr 1
      funext k
      exact uniformKeys_shift_expectation j δ (fun rest => f (Fin.cons k rest))

/-- **Theorem (`KeyUniformIndep` for `idealKeyProduct`).** Under `idealKeyProduct baseLaw NU`,
every user's nullifier key `z.2 u` is uniform on `F_p^8` and independent of any auxiliary view
`aux z` that does not depend on coordinate `u` (including views reading `Base` and every other
user's key `v ≠ u`). -/
theorem idealKeyProduct_keyUniformIndep {Base Aux : Type} (baseLaw : Law Base) (NU : Nat)
    (u : Fin NU) (aux : Base × (Fin NU → Key) → Aux)
    (hIndep : ∀ b (ks ks' : Fin NU → Key), (∀ v, v ≠ u → ks v = ks' v) → aux (b, ks) = aux (b, ks')) :
    KeyUniformIndep (idealKeyProduct baseLaw NU) (fun z => z.2 u) aux := by
  apply keyUniformIndep_of_shift
  intro k k'
  let δ : Key := k' - k
  let τ : Equiv.Perm (Base × (Fin NU → Key)) := Equiv.prodCongr (Equiv.refl Base) (shiftAt u δ)
  refine ⟨τ, ?_, ?_⟩
  · intro F
    rw [mass_eq_expectation, mass_eq_expectation]
    simp only [idealKeyProduct, expectation_bind, expectation_pushLaw]
    congr 1
    funext b
    exact uniformKeys_shift_expectation u δ (fun ks => if F (b, ks) then 1 else 0)
  · intro ⟨b, ks⟩
    refine ⟨?_, ?_⟩
    · change Function.update ks u (ks u + (k' - k)) u = k' ↔ ks u = k
      simp only [Function.update_self]
      constructor
      · intro h
        have h' : ks u = k' - (k' - k) := eq_sub_of_add_eq h
        simpa [sub_sub_cancel] using h'
      · intro h
        rw [h, add_sub_cancel]
    · apply hIndep b (shiftAt u δ ks) ks
      intro v hv
      simp [shiftAt, Function.update, hv]

/-- Pushforward form of `idealKeyProduct_keyUniformIndep`: pushing `idealKeyProduct baseLaw NU`
through any scenario constructor `mkI : Base × (Fin NU → Key) → I` proves `KeyUniformIndep` on `I`
for every user `u : Fin NU`. -/
theorem push_idealKeyProduct_keyUniformIndep {Base I Aux : Type} (baseLaw : Law Base) (NU : Nat)
    (mkI : Base × (Fin NU → Key) → I) (u : Fin NU)
    (key : I → Key) (aux : I → Aux)
    (hKey : ∀ b ks, key (mkI (b, ks)) = ks u)
    (hIndep : ∀ b (ks ks' : Fin NU → Key), (∀ v, v ≠ u → ks v = ks' v) →
      aux (mkI (b, ks)) = aux (mkI (b, ks'))) :
    KeyUniformIndep (pushLaw (idealKeyProduct baseLaw NU) mkI) key aux := by
  have hBase := idealKeyProduct_keyUniformIndep baseLaw NU u (fun z => aux (mkI z)) hIndep
  intro k E
  rw [mass_pushLaw, mass_pushLaw]
  have hEq : (fun t : Base × (Fin NU → Key) => key (mkI t) = k ∧ E (aux (mkI t))) =
      (fun t : Base × (Fin NU → Key) => t.2 u = k ∧ E (aux (mkI t))) := by
    funext ⟨b, ks⟩
    rw [hKey b ks]
  rw [hEq]
  exact hBase k E

/-! ## 4. Replacing `hUnif` in `F2WitnessIdeal.witness_mass_le_ideal` -/

attribute [local irreducible] uniformKey uniformKeys idealKeyProduct pushLaw Finset.univ

/-- **`F2WitnessIdeal.witness_mass_le_ideal` with `hUnif` removed and replaced by the adopted
`HKDFKeyIndependence` assumption.**

Before (`F2WitnessIdeal.witness_mass_le_ideal`): required
`hUnif : ∀ i, KeyUniformIndep law (fun ω => key ω i) (aux i)` as an open hypothesis on the real law.
After: `KeyUniformIndep` is proved as a theorem on the pushed ideal key product `idealLaw`, and the
real-law witness-win probability is bounded via `HKDFKeyIndependence` by
`epsB4 NU N + epsP2Coll N + epsHKDFKeyIndep epsPrf NU t Q`. -/
theorem witness_mass_le_ideal_of_hkdf_prf {Base Ω : Type}
    (realLaw : Law Ω) (baseLaw : Law Base) (NU : Nat)
    (mkΩ : Base × (Fin NU → Key) → Ω)
    (key : Ω → Fin NU → Key)
    (handed : Ω → List AspisRR.Public)
    (cands : Ω → List (AspisRR.Public × Wspend))
    (Aux : Fin NU → Type) (aux : ∀ i, Ω → Aux i) (A : ∀ i, QAlg (Aux i)) (N : Nat)
    (epsPrf : Nat → Nat → ℚ) (t Q : Nat)
    (hKey : ∀ u b ks, key (mkΩ (b, ks)) u = ks u)
    (hIndep : ∀ u b (ks ks' : Fin NU → Key), (∀ v, v ≠ u → ks v = ks' v) →
      aux u (mkΩ (b, ks)) = aux u (mkΩ (b, ks')))
    (hHKDF : HKDFKeyIndependence realLaw (pushLaw (idealKeyProduct baseLaw NU) mkΩ) epsPrf NU t Q
      (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
        (handed ω) (cands ω)))
    (hHon : ∀ ω ∈ (pushLaw (idealKeyProduct baseLaw NU) mkΩ).weights.map Prod.fst,
      ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω i) salt)
    (hRed : ∀ i, ∀ ω ∈ (pushLaw (idealKeyProduct baseLaw NU) mkΩ).weights.map Prod.fst,
      (∃ x w, (x, w) ∈ cands ω ∧ w.sk = key ω i) →
        ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
    (hCount : ∀ i, (A i).QCountLe N)
    (hROM : ∀ i, KDFRandomOracle (pushLaw (idealKeyProduct baseLaw NU) mkΩ)
      (fun ω => key ω i) (aux i) (A i))
    (collFound : Ω → Prop)
    (hCollRed : ∀ ω ∈ (pushLaw (idealKeyProduct baseLaw NU) mkΩ).weights.map Prod.fst,
      AspisE2E.WitnessHardnessN1.RunNullifierCollision ((List.finRange NU).map (key ω)) (cands ω) →
        collFound ω)
    (hCR : Poseidon2CR4Bound (pushLaw (idealKeyProduct baseLaw NU) mkΩ).mass N epsP2Coll collFound) :
    realLaw.mass (fun ω =>
      WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
        (handed ω) (cands ω)) ≤
      epsB4 NU N + epsP2Coll N + epsHKDFKeyIndep epsPrf NU t Q := by
  let idealLaw := pushLaw (idealKeyProduct baseLaw NU) mkΩ
  have hUnif : ∀ u, KeyUniformIndep idealLaw (fun ω => key ω u) (aux u) :=
    fun u => push_idealKeyProduct_keyUniformIndep baseLaw NU mkΩ u
      (fun ω => key ω u) (aux u) (hKey u) (hIndep u)
  have hIdeal := witness_mass_le_ideal idealLaw NU key handed cands
    hHon Aux aux A N hRed hUnif hCount hROM collFound hCollRed hCR
  exact (hkdfKeyIndependence_mass_le hHKDF).trans (add_le_add hIdeal le_rfl)

#print axioms epsHKDFKeyIndepSha256_le_headroom
#print axioms hkdfKeyIndependence_mass_le
#print axioms hkdfKeyIndependence_sat
#print axioms idealKeyProduct_keyUniformIndep
#print axioms push_idealKeyProduct_keyUniformIndep
#print axioms witness_mass_le_ideal_of_hkdf_prf

end AspisE2E.HKDFKeyIndep
