import ConstructedSecrets
noncomputable section
namespace V2.ClientProof.Seeded
open Aeneas Aeneas.Std Coupling Sound.RO Sound.RO.Exchange ProverRefine2
open AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed)
open Construction (blank array_eq_u8_iff)
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Under unified `AspisV2Client` / `AspisV2Prover` externals (`clientproof7/externals.py`),
`wrapC` and `wrapP` are definitionally equal (`rfl`). -/
theorem wrapC_eq_wrapP (b : Seed) : wrapC b = wrapP b := rfl

/-- Under unified `AspisV2Client` / `AspisV2Prover` externals, `readC` and `readP` are
definitionally equal (`rfl`) on the shared `_root_.zeroize.Zeroizing Seed` type. -/
theorem readC_eq_readP (z : _root_.zeroize.Zeroizing Seed) : readC z = readP z := rfl

/-- Exact equality of the constructed client and prover secret records on the shared
`_root_.zeroize.Zeroizing Seed` wrapper type (no `ZeroizingNewTransparent` required). -/
def exactSecrets (x : Inputs) (c : CSecrets) (p : PSecrets) : Prop :=
  c.mask_nonce = x.2.1 ∧ p.mask_nonce = x.2.1 ∧
  c.field_mask_entropy = p.field_mask_entropy ∧
  c.leaf_salt_seed = p.leaf_salt_seed

/-- Unconditional construction of matching client and prover secret records whenever
neither wrap fails or diverges (`¬jointStop x`). Completely discharges `ZeroizingNewTransparent`. -/
theorem constructedPair7 (x : Inputs) (ok : nonzero x) (hno : ¬jointStop x) :
    ∃ c p, clientSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok c ∧
      proverSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok p ∧ exactSecrets x c p := by
  obtain ⟨n, f, l⟩ := ok
  cases h1 : wrapP x.2.2.2.2.1 with
  | div =>
    exfalso
    apply hno
    exact ⟨none, Or.inl (by rw [wrapC_eq_wrapP]; exact h1), Or.inl h1⟩
  | vis e k =>
    cases e with
    | fail err =>
      exfalso
      apply hno
      have hf : wrapP x.2.2.2.2.1 = Result.fail err := by
        rw [h1]; unfold Result.fail; congr 1; funext a; nomatch a
      exact ⟨some err, Or.inl (by rw [wrapC_eq_wrapP]; exact hf), Or.inl hf⟩
  | ret a =>
    cases h2 : wrapP x.2.2.2.2.2 with
    | div =>
      exfalso
      apply hno
      exact ⟨none,
        Or.inr ⟨⟨a, by rw [wrapC_eq_wrapP]; exact h1⟩, by rw [wrapC_eq_wrapP]; exact h2⟩,
        Or.inr ⟨⟨a, h1⟩, h2⟩⟩
    | vis e k =>
      cases e with
      | fail err =>
        exfalso
        apply hno
        have hf : wrapP x.2.2.2.2.2 = Result.fail err := by
          rw [h2]; unfold Result.fail; congr 1; funext a; nomatch a
        exact ⟨some err,
          Or.inr ⟨⟨a, by rw [wrapC_eq_wrapP]; exact h1⟩, by rw [wrapC_eq_wrapP]; exact hf⟩,
          Or.inr ⟨⟨a, h1⟩, hf⟩⟩
    | ret b =>
      have haC : wrapC x.2.2.2.2.1 = .ok a := by rw [wrapC_eq_wrapP]; exact h1
      have hbC : wrapC x.2.2.2.2.2 = .ok b := by rw [wrapC_eq_wrapP]; exact h2
      refine ⟨⟨x.2.1, a, b⟩, ⟨x.2.1, a, b⟩, ?_, ?_, rfl, rfl, rfl, rfl⟩
      · unfold wrapC at haC hbC
        unfold clientSecret AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
        simp [← show blank = Array.repeat 32#usize 0#u8 from rfl, array_eq_u8_iff, n, f, l, massert, haC, hbC]
      · unfold wrapP at h1 h2
        unfold proverSecret AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
        simp [← show blank = Array.repeat 32#usize 0#u8 from rfl, array_eq_u8_iff, n, f, l, massert, h1, h2]

def reservedSuffix7 (H : MultiRho3.Hash) (w : WorkerScratch24)
    (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (seed : Interval.Seed) : Prop :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClient H v seed = .ok x →
    nonzero x → ∀ c p, exactSecrets x c p →
    clientSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok c →
    proverSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok p →
    remaining H w (ClientHash.AspisV2Client.f5w24_prover.withSecrets (host H) (fast H) s t v x c) =
    OpenHash.AspisV2Prover.f5w24_prover.withSecrets (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x p

/-- Reduces `continuing` to `reservedSuffix7` unconditionally (no `ZeroizingNewTransparent`). -/
theorem resumeBoth7 (H : MultiRho3.Hash) (w : WorkerScratch24)
    (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (seed : Interval.Seed)
    (rest : reservedSuffix7 H w s t lo hi seed) :
    continuing H w s t lo hi seed := by
  intro v hv x hx ok hno
  obtain ⟨c, p, hc, hp, exact⟩ := constructedPair7 x ok hno
  rw [resumeClient H s t v x c hc, resumeProver H s t lo hi v x p hp]
  exact rest v hv x hx ok c p exact hc hp

#print axioms wrapC_eq_wrapP
#print axioms readC_eq_readP
#print axioms constructedPair7
#print axioms resumeBoth7
end V2.ClientProof.Seeded
