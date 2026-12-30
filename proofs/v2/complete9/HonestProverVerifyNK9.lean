import complete9.HonestAcceptNK9
import complete9.TopReverseNK9
import complete9.OracleRevNK9
import nkwallet.join.Client7NK

/-!
# V2-PIN-8 Prover-to-Verifier Acceptance Bridge (`HonestProverVerifyNK9`)

Connects the translated V2-PIN-8 prover (`AspisV2ProverPin8`, `4c82b27d`) directly to the
translated V2-PIN-8 verifier (`AspisV2Pin8`, `a99cc563`, `verify_unobserved_with_slices` with
`SolanaDigest`) with no inner verifier-acceptance premise:

1. `honest_inj_of_release_nk`: absence of a collision in the released path log implies
   injectivity of `H8 H` (`HeaderTransport.pin8Oracle H`) on `honestKeys L i`.
2. `honest_prover_driver_verified_nk`: for any canonical V2-PIN-8 payment `(pay, valid, u)`
   and honest device/verifier allocations, whenever `V2.Coupling.NK.driver H u.pub u.trace s`
   publishes (`Retry5.NK.isFailure = false`), `¬ SeedRejectedNK`, `¬ HonestCollisionNK`, and
   `V2.Refine.SHA (V2.Coupling.block ∘ H)` holds, the driver emits `(out, ranks, k)` and
   `AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices` returns
   `Result.ok (.Ok ())` on `alloc.vec.Vec.deref out`.
3. `honest_prover_driver_verified_native_nk`: specialisation to
   `AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_master_seed` under `HostOracle` and `FastOracle`.
-/

noncomputable section
namespace V2.Complete9.HonestNK

open Aeneas Aeneas.Std
open AspisV2Prover AspisV2Prover.f5w24_prover
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term
open AspisV2 AspisV2.aspis_r1_cost_probe AspisV2.aspis_r1_cost_probe.f5w24_one_tx
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling.NK V2.Coupling.NK.R3 V2.Coupling.NK.R3.Stop12 V2.Coupling.NK.Fifteen
open V2.NKWallet.Arith V2.NKWallet.Mask.HeaderTransport
open V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.ArithDecisionBridgeNK
open V2.Complete9.RevNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "D₀" => v2Geometry
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  V2.NKWallet.Join.ReorderNK.logOfNK V2.Coupling.NK.R3.Stop12.log12
  V2.NKWallet.Join.RealArithInstanceNK.realArithNK Online.stops
  Wire.Attempted.coeffWitness V2.NKWallet.Join.Helper3NK.rustActOfNK
  V2.Coupling.NK.Fifteen.bundle
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace

/-! ### 1. Disclosed-path collision event and injectivity of `H8 H` -/

/-- Two log entries with distinct keys and equal values. -/
def LogCollisionNK (l : Online.Log) : Prop :=
  ∃ j j' k k' v, l j = some (k, v) ∧ l j' = some (k', v) ∧ k ≠ k'

/-- Collision among the disclosed entries of a published outcome. -/
def PathCollisionNK : Online.Outcome → Prop
  | .published _ _ p => LogCollisionNK p
  | _ => False

/-- Honest-key path-collision event for the V2-PIN-8 model outcome. -/
def HonestCollisionNK (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) : Prop :=
  PathCollisionNK (finish12 e₀ (honestW pay valid H s) (honestL pay valid H s))

/-- Failed-seed event for the V2-PIN-8 model outcome. -/
def SeedRejectedNK (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) : Prop :=
  Wire.serialise (finish12 e₀ (honestW pay valid H s) (honestL pay valid H s)) =
    Wire.Result.failedSeed

theorem vertex_disclosed_nk (i : Fin 8) (s : Sound.Sample) (L : Online.Log) (tr : Fin 3)
    (kk : Fin 21) (d : Fin 22) (hu : (Wire.indices L i kk) ∈ s.val) :
    Online.disclose i s (.inl ((i, tr),
      Fin.ofNat (2 * V2.Sound.N - 1) ((V2.Sound.N + Online.location tr (Wire.indices L i kk)) / 2 ^ d.val - 1))) := by
  refine ⟨rfl, Wire.indices L i kk, hu, d, ?_⟩
  have hl := location_lt_N tr (Wire.indices L i kk)
  have hN : V2.Sound.N = 2097152 := rfl
  have hd : 2 ^ d.val ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX : 1 ≤ (V2.Sound.N + Online.location tr (Wire.indices L i kk)) / 2 ^ d.val := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    omega
  have hX2 : (V2.Sound.N + Online.location tr (Wire.indices L i kk)) / 2 ^ d.val ≤
      V2.Sound.N + Online.location tr (Wire.indices L i kk) :=
    Nat.div_le_self _ _
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem honestKeys_disclosed_nk
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (sd : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H sd) (honestL pay valid H sd) i)
    (hverd : verdict12 e₀ (honestL pay valid H sd) i =
      .inr (some (challenges (replies (honestL pay valid H sd) i))))
    (s : Sound.Sample) (hs : chooseSet (challenges (replies (honestL pay valid H sd) i)).1.2 = some s)
    (k : Bytes) (hk : k ∈ honestKeys (honestL pay valid H sd) i) :
    ∃ ev, Online.disclose i s ev ∧ honestL pay valid H sd ev = some (k, H8 H k) := by
  unfold honestKeys at hk
  rcases List.mem_append.mp hk with hk | hk
  · unfold honestMerkleKeys at hk
    rw [List.mem_dedup] at hk
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hk
    obtain ⟨tr, kk, d, rfl⟩ := hk
    obtain ⟨h1, h2, _⟩ := merkle_node_key_and_reply pay valid H sd i hlive hverd tr
      (Fin.ofNat (2 * V2.Sound.N - 1) ((V2.Sound.N + Online.location tr (Wire.indices (honestL pay valid H sd) i kk)) / 2 ^ d.val - 1))
    refine ⟨_, vertex_disclosed_nk i s (honestL pay valid H sd) tr kk d ?_, ?_⟩
    · exact (Wire.covers _ i s hs _).mpr ⟨kk, rfl⟩
    · rw [h2]; exact h1
  · unfold honestTranscriptKeys activeSlots at hk
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hk
    obtain ⟨j, ha, rfl⟩ := hk
    obtain ⟨_, h2, _⟩ := active_slot_key_and_reply pay valid H sd i hlive hverd j ha
    exact ⟨Sum.inr (i, j), rfl, h2⟩

theorem honest_inj_of_release_nk
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (sd : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H sd) (honestL pay valid H sd) i)
    (hverd : verdict12 e₀ (honestL pay valid H sd) i =
      .inr (some (challenges (replies (honestL pay valid H sd) i))))
    (hnc : ∀ s, chooseSet (challenges (replies (honestL pay valid H sd) i)).1.2 = some s →
      ¬ LogCollisionNK (Online.release (honestL pay valid H sd) i s)) :
    Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H sd) i} := by
  obtain ⟨_, s, hs⟩ := verdict_inr_some_parts _ _ hverd
  intro k hk k' hk' hkk
  by_contra hne
  obtain ⟨ev, hd, he⟩ := honestKeys_disclosed_nk pay valid H sd i hlive hverd s hs k hk
  obtain ⟨ev', hd', he'⟩ := honestKeys_disclosed_nk pay valid H sd i hlive hverd s hs k' hk'
  apply hnc s hs
  refine ⟨ev, ev', k, k', H8 H k, ?_, ?_, hne⟩
  · simp only [Online.release, if_pos hd, he]
  · simp only [Online.release, if_pos hd', he', hkk]

theorem release_noncollision_nk (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest)
    (hwin : ∃ j, live12 e₀ (honestW pay valid H s) (honestL pay valid H s) j ∧
      verdict12 e₀ (honestL pay valid H s) j =
        .inr (some (challenges (replies (honestL pay valid H s) j))))
    (hnc : ¬ HonestCollisionNK pay valid H s) :
    ∀ s', chooseSet (challenges (replies (honestL pay valid H s) hwin.choose)).1.2 = some s' →
      ¬ LogCollisionNK (Online.release (honestL pay valid H s) hwin.choose s') := by
  intro s' hs' hlc
  apply hnc
  unfold HonestCollisionNK finish12
  rw [dif_pos hwin]
  unfold Online.conclude
  rw [hs']
  exact hlc

/-! ### 2. Driver-level V2-PIN-8 prover-to-verifier acceptance -/

private theorem honestW_eq_nk (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) :
    honestW pay valid H s = V2.Coupling.NK.Fifteen.bundle H s e₀ layoutNK (honestReq pay valid) := by
  unfold honestW; rfl

private theorem honestL_eq_nk (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) :
    honestL pay valid H s = V2.Coupling.NK.R3.Stop12.log12 e₀ (honestReq pay valid) (honestW pay valid H s) H := by
  unfold honestL; rfl

private theorem honest_arith_nk
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (u : V2.Coupling.NK.InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (V2.Coupling.NK.Fifteen.Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints) (allocP : HonestDeviceAllocationsNK lo hi)
    (H : MultiRho3.Hash) (s : Digest) (j : Fin 8)
    (hlj : live12 e₀ (V2.Coupling.NK.Fifteen.bundle H s e₀ layoutNK (honestReq pay valid))
      (V2.Coupling.NK.R3.Stop12.log12 e₀ (honestReq pay valid)
        (V2.Coupling.NK.Fifteen.bundle H s e₀ layoutNK (honestReq pay valid)) H) j) :
    V2.Coupling.NK.Fifteen.arithmetic H u.pub u.trace s lo hi e₀ layoutNK (honestReq pay valid) j := by
  have hreq : honestReq pay valid = ⟨(Wire.statement pay).bytes,
      V2.NKWallet.Join.RealArithInstanceNK.realArithNK e₀ (Wire.statement pay) (honestCoeffWitness valid)
        (V2.NKWallet.Join.Helper3NK.rustActOfNK (Wire.statement pay).statement (honestCoeffWitness valid))⟩ := by
    unfold honestReq; rfl
  rw [hreq] at hlj ⊢
  exact decision15_arithmetic_exact_nk D₀ pay hfp valid u htrans hpub_ex hcols lo hi allocP H s j hlj

private theorem vec_deref_bytes_eq_nk (v : alloc.vec.Vec U8) :
    V2.Refine.bytes (alloc.vec.Vec.deref v).val = V2.ProverRefine2.bytes v.val := by
  simp [alloc.vec.Vec.deref, V2.Refine.bytes, V2.ProverRefine2.bytes, V2.Refine.byte, V2.ProverRefine2.byte]

private theorem live12_unique_winner_nk (W : Online.Coins) (L : Online.Log) (i j : Fin 8)
    (hi : live12 e₀ W L i)
    (hvi : verdict12 e₀ L i = .inr (some (challenges (replies L i))))
    (hj : live12 e₀ W L j)
    (hvj : verdict12 e₀ L j = .inr (some (challenges (replies L j)))) :
    i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hleft := (hj.2 i hlt).2
    rw [hvi] at hleft
    simp at hleft
  · exact heq
  · have hleft := (hi.2 j hgt).2
    rw [hvj] at hleft
    simp at hleft

/-- **End-to-end V2-PIN-8 prover-to-verifier acceptance (`honest_prover_driver_verified_nk`)**:
Whenever `V2.Coupling.NK.driver H u.pub u.trace s` publishes (`isFailure = false`), neither
`SeedRejectedNK` nor `HonestCollisionNK` occurs, and `V2.Refine.SHA (V2.Coupling.block ∘ H)`
holds, the driver emits `(out, ranks, k)` and `AspisV2Pin8...verify_unobserved_with_slices`
(using `AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32`) returns `Result.ok (.Ok ())`. -/
theorem honest_prover_driver_verified_nk
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (u : V2.Coupling.NK.InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (V2.Coupling.NK.Fifteen.Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocationsNK lo hi)
    (allocV : VerifierAllocations)
    (drop : V2.Refine.Rev.DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (inputs : InputBytesMatch pub_v o (Exchange.Strict.Run.publicBytes pay.data pay.envelope))
    (hvalid_v : StatementValid pub_v)
    (hstmt_v : StatementMatch pub_v pay.data.toStatement)
    (H : MultiRho3.Hash)
    (hSHA : V2.Refine.SHA (V2.Coupling.block ∘ H))
    (s : Digest)
    (hf : V2.Retry5.NK.isFailure (V2.Coupling.NK.driver H u.pub u.trace s) = false)
    (hs : ¬ SeedRejectedNK pay valid H s)
    (hnc : ¬ HonestCollisionNK pay valid H s) :
    ∃ out ranks k,
      V2.Coupling.NK.driver H u.pub u.trace s = .ok (.Ok (out, ranks, k)) ∧
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32
        pub_v o (alloc.vec.Vec.deref out) () = Result.ok (.Ok ()) := by
  have hbranches : V2.Coupling.NK.Fifteen.branches H u.pub u.trace s lo hi e₀ layoutNK
      (honestReq pay valid) :=
    V2.Coupling.NK.Fifteen.decision H u.pub u.trace s lo hi e₀ layoutNK (honestReq pay valid)
      fun j hlj => honest_arith_nk pay hfp valid u htrans hpub_ex hcols lo hi allocP H s j hlj
  have hat0 := (V2.Coupling.NK.Fifteen.attempt H u.pub u.trace s lo hi e₀ layoutNK
      (honestReq pay valid)).mp hbranches
  have hat : AtLive12 e₀ (honestW pay valid H s) (honestL pay valid H s)
      (V2.Coupling.NK.trial H u.pub u.trace s lo hi) := by
    rw [honestL_eq_nk, honestW_eq_nk]; exact hat0
  have hmatch := V2.Coupling.NK.R3.Stop12.stopped e₀ (honestW pay valid H s) (honestL pay valid H s)
    (V2.Coupling.NK.trial H u.pub u.trace s lo hi) hat (V2.Coupling.NK.driver H u.pub u.trace s)
    (V2.Coupling.NK.running H u.pub u.trace s lo hi allocP.shared_lo_1024 allocP.shared_lo_256)
  unfold finish12 at hmatch
  by_cases hwin : ∃ j, live12 e₀ (honestW pay valid H s) (honestL pay valid H s) j ∧
      verdict12 e₀ (honestL pay valid H s) j =
        .inr (some (challenges (replies (honestL pay valid H s) j)))
  · rw [dif_pos hwin] at hmatch
    let i := hwin.choose
    obtain ⟨hl, hv⟩ := hwin.choose_spec
    obtain ⟨_, q, hq⟩ := verdict_inr_some_parts (honestL pay valid H s) i hv
    unfold Online.conclude at hmatch
    rw [hq] at hmatch
    simp only [Wire.serialise, V2.Coupling.NK.Matches] at hmatch
    obtain ⟨out, ranks, hdrv, hbytes⟩ := hmatch
    have hinj := honest_inj_of_release_nk pay valid H s i hl hv
      (release_noncollision_nk pay valid H s hwin hnc)
    have ⟨hord, hunq⟩ := honestTrace_ordered_uncontested pay valid H s i hl hv hinj
    have hwire := honest_wireAcceptance pay valid H s i hl hv hinj
    have hbytes' : V2.Refine.bytes (alloc.vec.Vec.deref out).val = Wire.encode (honestL pay valid H s) i := by
      rw [vec_deref_bytes_eq_nk, hbytes]
      exact encode_release_eq (honestL pay valid H s) i q hq
    have hwire' : WireAcceptanceNK
        (honestRecorded pay valid H s i hl hv hinj)
        (honest_success pay valid H s i hl hv hinj)
        (honestLeaves (honestL pay valid H s) i)
        pay.data pay.envelope
        (V2.Refine.bytes (alloc.vec.Vec.deref out).val)
        (Online.body (honestReq pay valid) (honestW pay valid H s) (honestL pay valid H s) i 49 80)
        (Online.stops e₀ (replies (honestL pay valid H s) i)) := by
      rw [hbytes']; exact hwire
    have hver := verifier_ok_of_wire_nk (s := ()) hSHA
      (honestTrace_traceSound H (honestL pay valid H s) i)
      inputs hvalid_v hstmt_v allocV drop chunks slices widen factor hord hunq hwire'
    exact ⟨out, ranks, V2.Coupling.NK.idx i, hdrv, hver⟩
  · exfalso
    by_cases h2 : ∃ j, live12 e₀ (honestW pay valid H s) (honestL pay valid H s) j ∧
        verdict12 e₀ (honestL pay valid H s) j = .inr none
    · rw [dif_neg hwin, if_pos h2] at hmatch
      simp only [Wire.serialise, V2.Coupling.NK.Matches] at hmatch
      rw [hmatch] at hf; simp [V2.Retry5.NK.isFailure] at hf
    · by_cases hok : ∀ j : Fin 8, (honestW pay valid H s).ok j = true
      · rw [dif_neg hwin, if_neg h2, if_pos hok] at hmatch
        simp only [Wire.serialise, V2.Coupling.NK.Matches] at hmatch
        rw [hmatch] at hf; simp [V2.Retry5.NK.isFailure] at hf
      · apply hs
        unfold SeedRejectedNK finish12
        rw [dif_neg hwin, if_neg h2, if_neg hok]
        rfl

/-- Concrete specialisation of `honest_prover_driver_verified_nk` directly to
`AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_master_seed` (`4c82b27d`) and
`AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices` (`a99cc563`). -/
theorem honest_prover_driver_verified_native_nk
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (u : V2.Coupling.NK.InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (V2.Coupling.NK.Fifteen.Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocationsNK lo hi)
    (allocV : VerifierAllocations)
    (drop : V2.Refine.Rev.DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (inputs : InputBytesMatch pub_v o (Exchange.Strict.Run.publicBytes pay.data pay.envelope))
    (hvalid_v : StatementValid pub_v)
    (hstmt_v : StatementMatch pub_v pay.data.toStatement)
    (H : MultiRho3.Hash)
    (hSHA : V2.Refine.SHA (V2.Coupling.block ∘ H))
    (hh : V2.ProverRefine2.NK.HostOracle (V2.Coupling.NK.block ∘ H))
    (hfast : V2.ProverRefine2.NK.FastOracle (V2.Coupling.NK.block ∘ H))
    (s : Digest)
    (hf : V2.Retry5.NK.isFailure
      (AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_master_seed u.pub u.trace .S2 (V2.Coupling.NK.block s)) = false)
    (hs : ¬ SeedRejectedNK pay valid H s)
    (hnc : ¬ HonestCollisionNK pay valid H s) :
    ∃ out ranks k,
      AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_master_seed u.pub u.trace .S2 (V2.Coupling.NK.block s) =
        .ok (.Ok (out, ranks, k)) ∧
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32
        pub_v o (alloc.vec.Vec.deref out) () = Result.ok (.Ok ()) := by
  have hspec := V2.Coupling.NK.specialise H u.pub u.trace s hh hfast
  rw [← hspec] at hf ⊢
  exact honest_prover_driver_verified_nk pay hfp valid u htrans hpub_ex hcols lo hi
    allocP allocV drop chunks slices widen factor pub_v o inputs hvalid_v hstmt_v H hSHA s hf hs hnc

/-- **Oracle-parameterised V2-PIN-8 prover-to-verifier acceptance (`honest_prover_driver_verified_oracle_nk`)**:
for ANY oracle `H : MultiRho3.Hash` (with NO `SHA` premise and zero `solana_hash` axioms),
whenever `V2.Coupling.NK.driver H u.pub u.trace s` publishes (`isFailure = false`), neither
`SeedRejectedNK` nor `HonestCollisionNK` occurs, the driver emits `(out, ranks, k)` and
`AspisV2Pin8...verify_unobserved_with_slices` backed by
`OracleRevNK.pureDispatchNK (OracleRevNK.answer (V2.Coupling.block ∘ H))` returns
`Result.ok (.Ok ())`. -/
theorem honest_prover_driver_verified_oracle_nk
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (u : V2.Coupling.NK.InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (V2.Coupling.NK.Fifteen.Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocationsNK lo hi)
    (allocV : VerifierAllocations)
    (drop : V2.Refine.Rev.DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (inputs : InputBytesMatch pub_v o (Exchange.Strict.Run.publicBytes pay.data pay.envelope))
    (hvalid_v : StatementValid pub_v)
    (hstmt_v : StatementMatch pub_v pay.data.toStatement)
    (H : MultiRho3.Hash)
    (s : Digest)
    (hf : V2.Retry5.NK.isFailure (V2.Coupling.NK.driver H u.pub u.trace s) = false)
    (hs : ¬ SeedRejectedNK pay valid H s)
    (hnc : ¬ HonestCollisionNK pay valid H s) :
    ∃ out ranks k,
      V2.Coupling.NK.driver H u.pub u.trace s = .ok (.Ok (out, ranks, k)) ∧
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        (V2.Complete9.OracleRevNK.pureDispatchNK (V2.Complete9.OracleRevNK.answer (V2.Coupling.block ∘ H)))
        pub_v o (alloc.vec.Vec.deref out) () = Result.ok (.Ok ()) := by
  have hbranches : V2.Coupling.NK.Fifteen.branches H u.pub u.trace s lo hi e₀ layoutNK
      (honestReq pay valid) :=
    V2.Coupling.NK.Fifteen.decision H u.pub u.trace s lo hi e₀ layoutNK (honestReq pay valid)
      fun j hlj => honest_arith_nk pay hfp valid u htrans hpub_ex hcols lo hi allocP H s j hlj
  have hat0 := (V2.Coupling.NK.Fifteen.attempt H u.pub u.trace s lo hi e₀ layoutNK
      (honestReq pay valid)).mp hbranches
  have hat : AtLive12 e₀ (honestW pay valid H s) (honestL pay valid H s)
      (V2.Coupling.NK.trial H u.pub u.trace s lo hi) := by
    rw [honestL_eq_nk, honestW_eq_nk]; exact hat0
  have hmatch := V2.Coupling.NK.R3.Stop12.stopped e₀ (honestW pay valid H s) (honestL pay valid H s)
    (V2.Coupling.NK.trial H u.pub u.trace s lo hi) hat (V2.Coupling.NK.driver H u.pub u.trace s)
    (V2.Coupling.NK.running H u.pub u.trace s lo hi allocP.shared_lo_1024 allocP.shared_lo_256)
  unfold finish12 at hmatch
  by_cases hwin : ∃ j, live12 e₀ (honestW pay valid H s) (honestL pay valid H s) j ∧
      verdict12 e₀ (honestL pay valid H s) j =
        .inr (some (challenges (replies (honestL pay valid H s) j)))
  · rw [dif_pos hwin] at hmatch
    let i := hwin.choose
    obtain ⟨hl, hv⟩ := hwin.choose_spec
    obtain ⟨_, q, hq⟩ := verdict_inr_some_parts (honestL pay valid H s) i hv
    unfold Online.conclude at hmatch
    rw [hq] at hmatch
    simp only [Wire.serialise, V2.Coupling.NK.Matches] at hmatch
    obtain ⟨out, ranks, hdrv, hbytes⟩ := hmatch
    have hinj := honest_inj_of_release_nk pay valid H s i hl hv
      (release_noncollision_nk pay valid H s hwin hnc)
    have ⟨hord, hunq⟩ := honestTrace_ordered_uncontested pay valid H s i hl hv hinj
    have hwire := honest_wireAcceptance pay valid H s i hl hv hinj
    have hbytes' : V2.Refine.bytes (alloc.vec.Vec.deref out).val = Wire.encode (honestL pay valid H s) i := by
      rw [vec_deref_bytes_eq_nk, hbytes]
      exact encode_release_eq (honestL pay valid H s) i q hq
    have hwire' : WireAcceptanceNK
        (honestRecorded pay valid H s i hl hv hinj)
        (honest_success pay valid H s i hl hv hinj)
        (honestLeaves (honestL pay valid H s) i)
        pay.data pay.envelope
        (V2.Refine.bytes (alloc.vec.Vec.deref out).val)
        (Online.body (honestReq pay valid) (honestW pay valid H s) (honestL pay valid H s) i 49 80)
        (Online.stops e₀ (replies (honestL pay valid H s) i)) := by
      rw [hbytes']; exact hwire
    have hver := V2.Complete9.OracleRevNK.verifier_ok_of_wire_nk_oracle (s := ())
      (honestTrace_traceSound H (honestL pay valid H s) i)
      inputs hvalid_v hstmt_v allocV drop chunks slices widen factor hord hunq hwire'
    exact ⟨out, ranks, V2.Coupling.NK.idx i, hdrv, hver⟩
  · exfalso
    by_cases h2 : ∃ j, live12 e₀ (honestW pay valid H s) (honestL pay valid H s) j ∧
        verdict12 e₀ (honestL pay valid H s) j = .inr none
    · rw [dif_neg hwin, if_pos h2] at hmatch
      simp only [Wire.serialise, V2.Coupling.NK.Matches] at hmatch
      rw [hmatch] at hf; simp [V2.Retry5.NK.isFailure] at hf
    · by_cases hok : ∀ j : Fin 8, (honestW pay valid H s).ok j = true
      · rw [dif_neg hwin, if_neg h2, if_pos hok] at hmatch
        simp only [Wire.serialise, V2.Coupling.NK.Matches] at hmatch
        rw [hmatch] at hf; simp [V2.Retry5.NK.isFailure] at hf
      · apply hs
        unfold SeedRejectedNK finish12
        rw [dif_neg hwin, if_neg h2, if_neg hok]
        rfl

#print axioms honest_prover_driver_verified_nk
#print axioms honest_prover_driver_verified_native_nk
#print axioms honest_prover_driver_verified_oracle_nk

end V2.Complete9.HonestNK
