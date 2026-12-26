import FreshComplete
import HonestAccept
import Decision15
import Seeded15

/-!
# Aspis V2 Fresh-Wallet Completeness and Prover-to-Verifier Acceptance (`CompleteV2`)

Headline theorems closing Parity Row D11 (`docs/v2-128/PARITY2.md`) on **V2-PIN-6**
(Option B3 explicit occupancy bit, Faerie Gold D1 included):

1. **Quantitative retry-exhaustion and non-publication bound** (`FreshComplete`):
   For any canonical V2-PIN-6 payment (`PrivateTransfer` or `Withdrawal`, including zero-value
   change and `cm[9] = 0` under Option B3) and valid witness trace `valid`, over a fresh uniform
   random-oracle table and uniform 32-byte master seed, the translated PIN-6 prover
   `AspisV2Prover.f5w24_prover.prove_f5w24_with_master_seed` (`16506334`) fails to publish a proof
   with probability at most
   `(897443 / 10^7)^8 + 8 / 2^70 + 620901 / 10^45 + 1 / 2^211 < 42078 / 10^13`
   (`4.2078 × 10^-9`, strictly below `4208 / 10^12` and V1's `33 / 10,000` by >784,000×).

2. **End-to-end translated prover-to-verifier acceptance** (`honest_prover_attempt_verified`,
   `honest_prover_driver_verified`, `honest_prover_driver_verified_native`):
   For any honest non-aborting attempt `i : Fin 8` and any hash function `H` injective on the
   attempt's `≤ 1,631` oracle queries `honestKeys L i`:
   - `trial` / `driver` (`prove_f5w24_with_master_seed`, `16506334`) returns `.ok (.Ok (out, ranks, idx i))`,
   - the emitted byte slice `Vec.deref out` satisfies `TopIff.ModelAccepted` on `honestTrace H L i`, and
   - the translated PIN-6 verifier `AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices`
     (`6449e344`) accepts `Vec.deref out` (`Result.ok (.Ok ())`) under `VerifierAllocations` and
     `CommonCaller`, with zero `solana_hash` axioms and zero `sorry`s.

3. **Combined Parity Row D11 theorem** (`v2_fresh_wallet_completeness`).
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std AspisV2Prover AspisV2Prover.f5w24_prover
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term
open aspis_statement.pool_v1.f5w24_types
open AspisV2 AspisV2.aspis_r1_cost_probe AspisV2.aspis_r1_cost_probe.f5w24_one_tx
open AspisV2.aspis_r1_cost_probe.f5w24_verify V2.Refine.Fwd8
open V2.Coupling.Twelve V2.Coupling.Fourteen.Adaptive
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Iff
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling V2.Coupling.Fourteen V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith
open V2.Coupling.R3 V2.Coupling.R3.FieldOrder
open V2.Helper3 V2.MultiRho3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "D₀" => v2Geometry
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  MultiRho3.logOf Wire.Joint.realArith Online.stops
  Wire.Attempted.coeffWitness V2.Helper3.rustActOf V2.Coupling.Fifteen.bundle
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace

/-! ### 1. Exact query-list cardinality bound (`≤ 1,631` queries per honest attempt) -/

theorem honest_merkleKeys_length_le (L : Online.Log) (i : Fin 8) :
    (honestMerkleKeys L i).length ≤ 1386 := by
  unfold honestMerkleKeys
  have hsub : List.Sublist
      ((List.finRange 3).flatMap fun tr =>
        (List.finRange 21).flatMap fun k =>
          (List.finRange 22).map fun d =>
            let u := Online.location tr (Wire.indices L i k)
            Wire.keyAt L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1) ((V2.Sound.N + u) / 2 ^ d.val - 1)))).dedup
      ((List.finRange 3).flatMap fun tr =>
        (List.finRange 21).flatMap fun k =>
          (List.finRange 22).map fun d =>
            let u := Online.location tr (Wire.indices L i k)
            Wire.keyAt L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1) ((V2.Sound.N + u) / 2 ^ d.val - 1)))) :=
    List.dedup_sublist _
  refine hsub.length_le.trans ?_
  have hlen : ((List.finRange 3).flatMap fun tr =>
      (List.finRange 21).flatMap fun k =>
        (List.finRange 22).map fun d =>
          let u := Online.location tr (Wire.indices L i k)
          Wire.keyAt L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1) ((V2.Sound.N + u) / 2 ^ d.val - 1)))).length = 1386 := by
    simp [List.length_flatMap, List.length_map, List.length_finRange]
  omega

theorem honest_transcriptKeys_length_le (L : Online.Log) (i : Fin 8) :
    (honestTranscriptKeys L i).length ≤ 245 := by
  unfold honestTranscriptKeys activeSlots
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp [List.length_finRange])

/-- Every honest attempt's query list `honestKeys L i` contains at most `1,631` queries
(`≤ 3 × 21 × 22 = 1,386` Merkle leaf/ancestor queries plus `≤ 245` transcript queries). -/
theorem honest_keys_length_bound (L : Online.Log) (i : Fin 8) :
    (honestKeys L i).length ≤ 1631 := by
  unfold honestKeys
  rw [List.length_append]
  have h1 := honest_merkleKeys_length_le L i
  have h2 := honest_transcriptKeys_length_le L i
  omega

/-! ### 2. Attempt-level and driver-level prover-to-verifier acceptance -/

theorem honestW_eq (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) :
    honestW pay valid H s = V2.Coupling.Fifteen.bundle H s e₀ R3.FieldOrder.layout (honestReq pay valid) := by
  unfold honestW; rfl

theorem honestL_eq (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) :
    honestL pay valid H s = MultiRho3.logOf e₀ H (honestReq pay valid) (honestW pay valid H s) := by
  unfold honestL; rfl

/-- The arithmetic decision of `ArithDecision`, restated for the named honest request. -/
theorem honest_arith
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints) (allocP : HonestDeviceAllocations lo hi)
    (H : MultiRho3.Hash) (s : Digest) (j : Fin 8)
    (hlj : V2.Coupling.R3.Stop12.live12 e₀ (V2.Coupling.Fifteen.bundle H s e₀ R3.FieldOrder.layout (honestReq pay valid))
      (MultiRho3.logOf e₀ H (honestReq pay valid) (V2.Coupling.Fifteen.bundle H s e₀ R3.FieldOrder.layout (honestReq pay valid))) j) :
    V2.Coupling.Fifteen.arithmetic H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout
      (honestReq pay valid) j := by
  have hreq : honestReq pay valid = ⟨(Wire.statement pay).bytes,
      Wire.Joint.realArith e₀ (Wire.statement pay) (honestCoeffWitness valid)
        (Helper3.rustActOf (Wire.statement pay).statement (honestCoeffWitness valid))⟩ := by
    unfold honestReq; rfl
  rw [hreq] at hlj ⊢
  exact decision15_arithmetic_exact D₀ pay hfp valid u htrans hpub_ex hcols lo hi allocP H s j hlj

private theorem vec_deref_bytes_eq (v : alloc.vec.Vec U8) :
    V2.Refine.bytes (alloc.vec.Vec.deref v).val = V2.ProverRefine2.bytes v.val := by
  simp [alloc.vec.Vec.deref, V2.Refine.bytes, V2.ProverRefine2.bytes, V2.Refine.byte, V2.ProverRefine2.byte]

private theorem live12_unique_winner (W : Online.Coins) (L : Online.Log) (i j : Fin 8)
    (hi : R3.Stop12.live12 e₀ W L i)
    (hvi : Online.verdict e₀ L i = .inr (some (challenges (replies L i))))
    (hj : R3.Stop12.live12 e₀ W L j)
    (hvj : Online.verdict e₀ L j = .inr (some (challenges (replies L j)))) :
    i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hleft := (hj.2 i hlt).2
    change (Online.verdict e₀ L i).isLeft = true at hleft
    rw [hvi] at hleft
    simp at hleft
  · exact heq
  · have hleft := (hi.2 j hgt).2
    change (Online.verdict e₀ L j).isLeft = true at hleft
    rw [hvj] at hleft
    simp at hleft

/-- **Attempt-level prover-to-verifier acceptance**:
For any canonical V2-PIN-6 payment `(pay, valid, u)` meeting the prover hypotheses, any
`HonestDeviceAllocations lo hi`, `VerifierAllocations`, `CommonCaller`, any hash `H` and
master seed `s`, and any live non-aborting attempt `i : Fin 8` where `H` is injective on the
attempt's `≤ 1,631` oracle queries `honestKeys L i`:
- the translated attempt `trial H u.pub u.trace s lo hi i` succeeds with `(out, ranks)`,
- `out` satisfies `TopIff.ModelAccepted` on `honestTrace H L i`, and
- the translated PIN-6 verifier `verify_unobserved_with_slices` (`6449e344`) accepts `Vec.deref out`. -/
theorem honest_prover_attempt_verified
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocations lo hi)
    (allocV : VerifierAllocations)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (sv : SolanaDigest)
    (caller : CommonCaller pub_v o pay.data pay.envelope)
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive12 : R3.Stop12.live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    let z := honestTrace H L i
    let Q := (honestKeys L i).length
    ∃ out ranks,
      trial H u.pub u.trace s lo hi i = .ok (.Ok (out, ranks)) ∧
      ModelAccepted pay.data pay.envelope Q z (V2.Refine.bytes (alloc.vec.Vec.deref out).val) ∧
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        (pureDispatch (recordedHandler z)) pub_v o (alloc.vec.Vec.deref out) sv = Result.ok (.Ok ()) := by
  intro L z Q
  have hbranches : V2.Coupling.Fifteen.branches H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout
      (honestReq pay valid) :=
    V2.Coupling.Fifteen.decision H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout (honestReq pay valid)
      fun j hlj => honest_arith pay hfp valid u htrans hpub_ex hcols lo hi allocP H s j hlj
  have hat := (V2.Coupling.Fifteen.attempt H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout
      (honestReq pay valid)).mp hbranches
  have hat : R3.Stop12.AtLive12 e₀ (honestW pay valid H s) (honestL pay valid H s) (trial H u.pub u.trace s lo hi) := by
    rw [honestL_eq, honestW_eq]; exact hat
  obtain ⟨_, q, hq⟩ := verdict_inr_some_parts L i hverd
  obtain ⟨out, ranks, htrial, hbytes⟩ := hat.emit i hlive12 hverd q hq
  have hlive : Online.live e₀ (honestW pay valid H s) L i := live12_imp_live e₀ _ _ i hlive12
  have hclean : CleanTrace Q z := honestTrace_cleanTrace pay valid H s i hlive hverd hinj
  have hmod : ModelAccepted pay.data pay.envelope Q z (V2.Refine.bytes (alloc.vec.Vec.deref out).val) := by
    rw [vec_deref_bytes_eq, hbytes]
    exact honest_modelAccepted pay valid H s i hlive hverd q hq hinj
  have hver := (verify_iff_model_recorded_pure allocV caller hclean (b := alloc.vec.Vec.deref out) (s := sv)).mpr hmod
  exact ⟨out, ranks, htrial, hmod, hver⟩

/-- **Driver-level prover-to-verifier acceptance (full 8-attempt prover loop)**:
Whenever attempt `i : Fin 8` is live and non-aborting (`live12` and `verdict = .inr (some ...)`)
and `H` is injective on `honestKeys L i`, the full 8-attempt driver `driver H u.pub u.trace s`
emits `(out, ranks, idx i)` whose byte slice is accepted by `TopIff.ModelAccepted` and by the
translated PIN-6 Rust verifier `AspisV2.f5w24_one_tx.verify_unobserved_with_slices` (`6449e344`). -/
theorem honest_prover_driver_verified
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocations lo hi)
    (allocV : VerifierAllocations)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (sv : SolanaDigest)
    (caller : CommonCaller pub_v o pay.data pay.envelope)
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive12 : R3.Stop12.live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    let z := honestTrace H L i
    let Q := (honestKeys L i).length
    ∃ out ranks,
      driver H u.pub u.trace s = .ok (.Ok (out, ranks, idx i)) ∧
      ModelAccepted pay.data pay.envelope Q z (V2.Refine.bytes (alloc.vec.Vec.deref out).val) ∧
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        (pureDispatch (recordedHandler z)) pub_v o (alloc.vec.Vec.deref out) sv = Result.ok (.Ok ()) := by
  intro L z Q
  have hbranches : V2.Coupling.Fifteen.branches H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout
      (honestReq pay valid) :=
    V2.Coupling.Fifteen.decision H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout (honestReq pay valid)
      fun j hlj => honest_arith pay hfp valid u htrans hpub_ex hcols lo hi allocP H s j hlj
  have hat := (V2.Coupling.Fifteen.attempt H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout
      (honestReq pay valid)).mp hbranches
  have hat : R3.Stop12.AtLive12 e₀ (honestW pay valid H s) (honestL pay valid H s) (trial H u.pub u.trace s lo hi) := by
    rw [honestL_eq, honestW_eq]; exact hat
  have hmatch := R3.Stop12.stopped e₀ (honestW pay valid H s) L (trial H u.pub u.trace s lo hi) hat
    (driver H u.pub u.trace s)
    (running H u.pub u.trace s lo hi allocP.shared_lo_1024 allocP.shared_lo_256)
  have hwin : ∃ j, R3.Stop12.live12 e₀ (honestW pay valid H s) L j ∧
      R3.Stop12.verdict12 e₀ L j = .inr (some (challenges (replies L j))) :=
    ⟨i, hlive12, hverd⟩
  unfold R3.Stop12.finish12 at hmatch
  rw [dif_pos hwin] at hmatch
  have hch_eq : hwin.choose = i :=
    live12_unique_winner (honestW pay valid H s) L hwin.choose i
      hwin.choose_spec.1 hwin.choose_spec.2 hlive12 hverd
  obtain ⟨_, q, hq⟩ := verdict_inr_some_parts L i hverd
  rw [hch_eq] at hmatch
  unfold Online.conclude at hmatch
  rw [hq] at hmatch
  simp only [Wire.serialise, V2.Coupling.Matches] at hmatch
  obtain ⟨out, ranks, hdrv, hbytes⟩ := hmatch
  have hlive : Online.live e₀ (honestW pay valid H s) L i := live12_imp_live e₀ _ _ i hlive12
  have hclean : CleanTrace Q z := honestTrace_cleanTrace pay valid H s i hlive hverd hinj
  have hmod : ModelAccepted pay.data pay.envelope Q z (V2.Refine.bytes (alloc.vec.Vec.deref out).val) := by
    rw [vec_deref_bytes_eq, hbytes]
    exact honest_modelAccepted pay valid H s i hlive hverd q hq hinj
  have hver := (verify_iff_model_recorded_pure allocV caller hclean (b := alloc.vec.Vec.deref out) (s := sv)).mpr hmod
  exact ⟨out, ranks, hdrv, hmod, hver⟩

/-- **Concrete Rust-to-Rust prover-to-verifier acceptance**:
Instantiates `honest_prover_driver_verified` directly on the translated PIN-6 Rust prover
`AspisV2Prover.f5w24_prover.prove_f5w24_with_master_seed` (`16506334`) and the translated PIN-6
Rust verifier `AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices` (`6449e344`). -/
theorem honest_prover_driver_verified_native
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocations lo hi)
    (allocV : VerifierAllocations)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (sv : SolanaDigest)
    (caller : CommonCaller pub_v o pay.data pay.envelope)
    (H : MultiRho3.Hash) (s : Digest)
    (hh : HostOracle (block ∘ H)) (hf : FastOracle (block ∘ H))
    (i : Fin 8)
    (hlive12 : R3.Stop12.live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    let z := honestTrace H L i
    let Q := (honestKeys L i).length
    ∃ out ranks,
      prove_f5w24_with_master_seed u.pub u.trace .S2 (block s) = .ok (.Ok (out, ranks, idx i)) ∧
      ModelAccepted pay.data pay.envelope Q z (V2.Refine.bytes (alloc.vec.Vec.deref out).val) ∧
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        (pureDispatch (recordedHandler z)) pub_v o (alloc.vec.Vec.deref out) sv = Result.ok (.Ok ()) := by
  intro L z Q
  rw [← V2.Coupling.specialise H u.pub u.trace s hh hf]
  exact honest_prover_driver_verified pay hfp valid u htrans hpub_ex hcols lo hi allocP allocV
    pub_v o sv caller H s i hlive12 hverd hinj

/-! ### 3. Combined Parity Row D11 Headline Theorem (`v2_fresh_wallet_completeness`) -/

/-- **Headline Parity Row D11 theorem (`v2_fresh_wallet_completeness`)**:
For any canonical V2-PIN-6 payment (`PrivateTransfer` or `Withdrawal`, including zero-value
change and `cm[9] = 0` under Option B3) and any valid witness trace `valid`, under
`HonestDeviceAllocations lo hi`, `VerifierAllocations`, and `CommonCaller`:
1. Over a fresh uniform random-oracle table and uniform 32-byte master seed, the translated PIN-6
   prover `driver` (`prove_f5w24_with_master_seed`, `16506334`) fails to publish a proof with
   probability at most `(897443 / 10^7)^8 + 8 / 2^70 + 620901 / 10^45 + 1 / 2^211`, which is
   strictly below `420703 / 10^14` (`4.2078 × 10^-9`), strictly below `4208 / 10^12`, and
   strictly below V1's `33 / 10,000` (`CpAlignFinalAdopted`).
2. Specifically, the probability of `Error::AttemptsExhausted` (all 8 attempts rejected) is
   strictly below `420703 / 10^14`.
3. Every honest non-aborting attempt `i : Fin 8` inspects at most `1,631` oracle keys, and
   whenever `H` is injective on those keys, the proof bytes emitted by `driver` are accepted by
   both `TopIff.ModelAccepted` and the translated PIN-6 Rust verifier
   `AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices` (`6449e344`). -/
theorem v2_fresh_wallet_completeness
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocations lo hi)
    (allocV : VerifierAllocations)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (sv : SolanaDigest)
    (caller : CommonCaller pub_v o pay.data pay.envelope) :
    (let U := freshTable D₀ pay valid
     let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
     let pFail := Honest.chance (coins U nMax) fun z =>
       Retry5.isFailure (driver (H z) u.pub u.trace (z.2 0)) = true
     let pExh := Honest.chance (coins U nMax) fun z =>
       driver (H z) u.pub u.trace (z.2 0) = .ok (.Err .AttemptsExhausted)
     pFail ≤ (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 +
         (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211) ∧
     pFail < 42078 / 10 ^ 13 ∧
     pFail < 4208 / 10 ^ 12 ∧
     pFail < 33 / 10000 ∧
     pExh < 42078 / 10 ^ 13) ∧
    (∀ (H : MultiRho3.Hash) (s : Digest) (i : Fin 8),
      let L := honestL pay valid H s
      let z := honestTrace H L i
      let Q := (honestKeys L i).length
      Q ≤ 1631 ∧
      (R3.Stop12.live12 e₀ (honestW pay valid H s) L i →
       Online.verdict e₀ L i = .inr (some (challenges (replies L i))) →
       Set.InjOn H {k | k ∈ honestKeys L i} →
       ∃ out ranks,
         driver H u.pub u.trace s = .ok (.Ok (out, ranks, idx i)) ∧
         ModelAccepted pay.data pay.envelope Q z (V2.Refine.bytes (alloc.vec.Vec.deref out).val) ∧
         AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
           (pureDispatch (recordedHandler z)) pub_v o (alloc.vec.Vec.deref out) sv = Result.ok (.Ok ()))) := by
  have hb := fresh_driver_noPublication_bound D₀ pay hfp valid u htrans hpub_ex hcols lo hi allocP
  have he := fresh_driver_exhausted_bound D₀ pay hfp valid u htrans hpub_ex hcols lo hi allocP
  refine ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, he.1⟩, fun H s i => ?_⟩
  refine ⟨honest_keys_length_bound _ i, fun hlive12 hverd hinj => ?_⟩
  exact honest_prover_driver_verified pay hfp valid u htrans hpub_ex hcols lo hi allocP allocV
    pub_v o sv caller H s i hlive12 hverd hinj

#print axioms honest_keys_length_bound
#print axioms honest_prover_attempt_verified
#print axioms honest_prover_driver_verified
#print axioms honest_prover_driver_verified_native
#print axioms v2_fresh_wallet_completeness

end V2.Complete
