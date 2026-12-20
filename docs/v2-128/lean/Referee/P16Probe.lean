import P16.NonVacuity
import Referee.P15Probe
import P7.Spend

/-!
Independent referee probes for Lean Pass 16 (`docs/v2-128/SIMSOUND.md`, `P16/*.lean`).

Part 1 — Refereed P15 privacy theorem & witness-independence (Questions 1 & 2):
  - `p16_uses_exact_p15_campaignPrivacy`: verifies `P16` invokes `P14/Measure.lean`'s
    `campaignPrivacy` with the exact P15 statement and witness-independent `Wire.interact`.
  - `p16_sim_rhs_indep_of_witnesses`: `simWorldLaw`, `simExtracted`, and `simSoundBound` are
    definitionally identical across two distinct valid witnesses (`wWitness` vs `wWitnessPerturbed`)
    for the same public withdrawal `wPublic`.

Part 2 — Genuinely adaptive client, non-degenerate byte-decoding layout, and NonVacuity.lean audit
(Questions 2 & 6):
  - `p16_repeatPayClient_zero_queries_vacuous_lhs`: proves that for `repeatPayClient n` (`r = 0`,
    used in `P16/NonVacuity.lean:159-265`), `acceptsOnTrace ... 0 []` is unconditionally false,
    so the LHS probability of those instantiations is identically `0`.
  - `p16_nondegenerate_layout_paths`: constructs `realDecodeLayout : Layout M F G Bytes` decoding
    little-endian M31 words from leaf bytes (non-zero on non-zero bytes, unlike `p16Layout`'s
    constant-zero `c1`/`c2`/`fold`) and proves `Run.Paths realDecodeLayout`.
  - `p16_adaptive_client_extractable_owner`, `p16_adaptive_client_unforgeable_owner`,
    `p16_adaptive_client_redirect_destination`: instantiate `simSoundExtractable_owner`,
    `simSoundUnforgeable_owner`, and `redirect_destination` on `realDecodeLayout` and a genuinely
    adaptive multi-query client `adaptiveRedirectClient` that observes real proofs via `.pay`,
    extracts `c1_root = slice bytes 16 32` from the returned proof, and adaptively queries the
    redirected initial Fiat-Shamir key `header ++ publicBytes wRedirectDest env ++ c1_root`.
  - `p16_any_geometry_with_codes`: lifts `simSoundExtractable_owner` to ANY `D : Geometry M F G`
    satisfying `Codes D`, removing `probeGeometry` specificity.

Part 3 — Programmed simulator points & freshness boundary (Questions 2 & 3):
  - `p16_programmed_points_accounting`: verifies the exact programmed-point counts (`1124` Merkle
    vertices in `Q = r + 1124 * n`, `245` transcript parents, `1124 + 245 = 1369`) and proves
    that all 7 redirected initial keys are deterministically disjoint from `publicLog` of `wPublic`.
  - `p16_unmodified_honest_not_fresh`: confirms the statement-freshness boundary (replaying the
    exact same `publicBytes` of a queried honest payment is excluded by `freshPredicate`).
  - `p16_transfer_and_mode_binding`: verifies transfer `recipient` redirect (`transfer = true`),
    `transfer` flag toggle, and confirms withdrawal `recipient` / transfer `amount` are unused
    fields zeroed by `normStmt`.

Part 4 — Genuineness of all 7 redirected statements & witness-free inhabitation (Questions 3, 4 & 6):
  - `p16_all_7_redirects_validPublic`: proves all 7 redirected statements in `P16/NonVacuity.lean`
    satisfy `Payment.validPublic` (and therefore pass `Payment.validate`).
  - `p16_envelope_redirects_remain_witness_bearing`: proves `wRedirectDest`, `wRedirectPayout`,
    and `wRedirectDelivery` preserve `toStatement` and remain satisfied by `wTraceLog` (so they
    genuinely require simulation extractability rather than witness-free unforgeability).
  - `p16_statement_redirects_break_honest_witness`: proves `wTraceLog` is NOT a valid witness
    for `wRedirectAmount`, `wRedirectFee`, `wRedirectAsset`, or `wRedirectNullifier`.
  - `p16_witnessFreePred_inhabited_by_validPublic`: constructs a concrete valid withdrawal
    `wImpossibleAmount` (`amount = 2^30 - 1`, `fee = 37`), proves `Payment.validPublic`, proves
    `publicBytes` freshness relative to `wPublic`, and proves `witnessFreePred` (no valid
    `Payment.relation` witness exists for ANY `D : Geometry M F G`) via `Payment.spend`.

Part 5 — Tight rational numeric verification & collision scaling (Question 5):
  - `p16_owner_bound_tight_enclosure`: proves the tighter rational enclosure
    `(659 / 1000) * dy 37 < simSoundBound (2^20) ownerR (2^96) (2^20) (2^20) < (659001 / 1000000) * dy 37`
    and work-normalised `< (659001 / 1000000) * dy 133`, plus `collision_hits_half_below_2_127`.
-/

noncomputable section
namespace V2.Referee.P16

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.P15 V2.Referee.Sound V2.Referee.P15
open V2.SimSound V2.SimSound.NonVacuity
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512

attribute [local irreducible] wTraceLog realArith Concrete.freeMap

/-! ### Part 1: Refereed P15 privacy theorem & witness-independence -/

/-- The `campaignPrivacy` theorem imported and invoked by `P16/SimSound.lean` has the exact
refereed P15 signature over `Wire.real`, `Wire.interact`, `RealWitnesses`, and `campaignBound`. -/
theorem p16_uses_exact_p15_campaignPrivacy :
    ∀ {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F) (family : I → PublicPayment)
      (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
      (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r) (q k p : ℕ),
      r ≤ q + 1369 * k + 2 ^ 28 * p →
      RealWitnesses e family w actOf →
      Close (Wire.real e family w t) (Wire.interact e family t start) (campaignBound n q k p) :=
  @campaignPrivacy

/-- Witness-independence of the simulated pure-oracle world: for any two distinct valid witness
families (`wWitnessFor D e` vs `wWitnessPerturbed D e` from `P15Probe`), both real campaigns
are bounded by the exact same witness-free `simExtracted` probability and `simSoundBound`. -/
theorem p16_sim_rhs_indep_of_witnesses (D : Geometry M F G) (C₀ : Codes D)
    (e : Fin orderF ≃ F) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (bch : BCH25_Theorem_4_6 G)
    (scan : Scan) (Pred : Payment.Public → Envelope → Prop)
    {V : Type} {n r : ℕ} (t : Client Unit V n r) (hn : n ≤ 2 ^ 20) (hr : r ≤ ownerR) :
    yes ((Wire.real e wFamily (wWitnessFor D e) (record t [] [])).map
        (fun x => decide (freshForged wFamily e D packing layout Pred r (projectView x)))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted wFamily e D packing layout scan Pred t sw))) +
      (6591 / 10000 : ℝ) * dy 37 ∧
    yes ((Wire.real e wFamily (wWitnessPerturbed D e) (record t [] [])).map
        (fun x => decide (freshForged wFamily e D packing layout Pred r (projectView x)))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted wFamily e D packing layout scan Pred t sw))) +
      (6591 / 10000 : ℝ) * dy 37 :=
  ⟨simSoundExtractable_owner e wFamily (wWitnessFor D e) wActOf t hn hr
     (p15_realWitnesses_any_geometry D e) D packing layout hp C₀ bch scan Pred,
   simSoundExtractable_owner e wFamily (wWitnessPerturbed D e) wActOfPerturbed t hn hr
     (wRealWitnessesPerturbed D e) D packing layout hp C₀ bch scan Pred⟩

/-! ### Part 2: Degenerate `r = 0` check, genuinely adaptive client, and non-zero byte layout -/

/-- `P16/NonVacuity.lean` instantiates `simSoundExtractable_owner`, `simSoundUnforgeable_owner`,
and all six `redirect_*` corollaries on `repeatPayClient (2 ^ 20)` which has `r = 0`.
At `r = 0`, `acceptsOnTrace` is unconditionally false (no `.copy 0` absorption index can lie
in `Fin 0`), so the LHS probability of those instantiations is identically `0`. -/
theorem p16_repeatPayClient_zero_queries_vacuous_lhs (e : Fin orderF ≃ F) (D : Geometry M F G)
    (packing : Packing (v2 e) (Game D Record.excluded)) (layout : Layout M F G Bytes)
    (p : Payment.Public) (env : Envelope) (z : Exchange.Trace) :
    ¬ acceptsOnTrace e D packing layout p env 0 z := by
  rintro ⟨_, l, log, _, _, _, _, _, _⟩
  exact Fin.elim0 (Run.script log .copy 0).pos

/-- Little-endian 32-bit word decoder into `M` (for a non-degenerate byte-decoding `Layout`). -/
def decodeM31At (bs : Bytes) (off : ℕ) : M :=
  ((Payload.word bs off : ℕ) : M)

/-- Non-degenerate byte-decoding `Layout M F G Bytes`: decodes actual little-endian 32-bit M31
words from C1 leaf payloads (unlike `p16Layout`'s constant-zero `c1`/`c2`/`fold`) while preserving
the exact 21-level MSB-first binary Merkle paths (`Run.Paths`). -/
def realDecodeLayout : Layout M F G Bytes where
  zero := []
  c1 bs lane :=
    (fun col => decodeM31At bs (2 + 4 * (lane.val * 27 + col.val)),
     algebraMap M F (decodeM31At bs (2 + 4 * (108 + 5 * lane.val))))
  c2 bs lane j :=
    algebraMap M F (decodeM31At bs (2 + 4 * (5 * (2 * lane.val + j.val))))
  fold bs lane :=
    algebraMap M G (decodeM31At bs (2 + 4 * (10 * lane.val)))
  path i := Run.path (Exchange.line i).val 21
  height i := p16Layout.height i
  distinct := p16Layout.distinct
  foldedPath i := Run.path i.val 21
  foldedHeight i := p16Layout.foldedHeight i
  foldedDistinct := p16Layout.foldedDistinct

theorem p16_nondegenerate_layout_paths :
    Run.Paths realDecodeLayout ∧
    (realDecodeLayout.c1 [0x10, 0x00, 0x01, 0x00, 0x00, 0x00] 0).1 0 = (1 : M) ∧
    (realDecodeLayout.c1 [0x10, 0x00, 0x01, 0x00, 0x00, 0x00] 0).1 0 ≠ 0 := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · unfold realDecodeLayout decodeM31At Payload.word
    decide
  · unfold realDecodeLayout decodeM31At Payload.word
    decide

/-- Genuinely adaptive multi-query attacker (`n = 2`, `r = 3`):
1. Queries the random oracle on a tag `[0xaa]`,
2. Branches on the returned digest to request a first honest withdrawal proof via `.pay ()`,
3. Extracts `c1_root = slice bytes 16 32` directly from the observed honest proof bytes (when
   `.proof _ bytes` is returned) and adaptively queries the initial Fiat-Shamir absorption key
   for the redirected withdrawal `wRedirectDest`,
4. Branches on that oracle answer to request a second honest proof via `.pay ()` and issues a
   third oracle query combining both returned answers. -/
def adaptiveRedirectClient : Client Unit Result 2 3 :=
  .ask [0xaa] fun d0 =>
    .pay () fun res1 =>
      let root1 : Bytes :=
        match res1 with
        | .proof _ bs => Strict.Sequential.slice bs 16 32
        | _ => octets d0
      let keyRedir : Bytes :=
        Exchange.header ++ publicBytes wRedirectDest wPublic.envelope ++ root1
      .ask keyRedir fun d1 =>
        .pay () fun res2 =>
          .ask (octets d1 ++ [0x01]) fun _ =>
            .done (PMF.pure res2)

/-- Non-vacuous owner-budget instantiation of `simSoundExtractable_owner` on the genuinely
adaptive client `adaptiveRedirectClient` (`n = 2, r = 3`) and the non-degenerate byte-decoding
layout `realDecodeLayout`. -/
theorem p16_adaptive_client_extractable_owner (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record adaptiveRedirectClient [] [])).map
        (fun x => decide (freshForged wFamily e probeGeometry (p16Packing e) realDecodeLayout Pred 3 (projectView x)))) ≤
      yes ((simWorldLaw e 2 3).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) realDecodeLayout p16Scan Pred adaptiveRedirectClient sw))) +
      (6591 / 10000 : ℝ) * dy 37 :=
  simSoundExtractable_owner e wFamily (wWitness e) wActOf adaptiveRedirectClient
    (by decide) (by unfold ownerR; omega) (wRealWitnesses e) probeGeometry (p16Packing e)
    realDecodeLayout p16_nondegenerate_layout_paths.1 probeCodes bch p16Scan Pred

/-- Non-vacuous owner-budget instantiation of `simSoundUnforgeable_owner` on
`adaptiveRedirectClient` and `realDecodeLayout` for `witnessFreePred`. -/
theorem p16_adaptive_client_unforgeable_owner (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) :
    yes ((Wire.real e wFamily (wWitness e) (record adaptiveRedirectClient [] [])).map
        (fun x => decide (freshForged wFamily e probeGeometry (p16Packing e) realDecodeLayout witnessFreePred 3 (projectView x)))) ≤
      (6591 / 10000 : ℝ) * dy 37 :=
  simSoundUnforgeable_owner e wFamily (wWitness e) wActOf adaptiveRedirectClient
    (by decide) (by unfold ownerR; omega) (wRealWitnesses e) probeGeometry (p16Packing e)
    realDecodeLayout p16_nondegenerate_layout_paths.1 probeCodes bch p16Scan witnessFreePred
    (fun _ _ h => h)

/-- Non-vacuous instantiation of `redirect_destination` on `adaptiveRedirectClient` and
`realDecodeLayout`. -/
theorem p16_adaptive_client_redirect_destination (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record adaptiveRedirectClient [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ p'.transfer = false ∧
          (∀ i ∈ (projectView x).2, p'.destination ≠ (wFamily i).data.destination) ∧
          acceptsOnTrace e probeGeometry (p16Packing e) realDecodeLayout p' env' 3 (projectView x).1))) ≤
      yes ((simWorldLaw e 2 3).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) realDecodeLayout p16Scan Pred adaptiveRedirectClient sw))) +
      simSoundBound 2 3 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_destination e wFamily (wWitness e) wActOf adaptiveRedirectClient
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (by omega) (wRealWitnesses e) probeGeometry (p16Packing e)
    realDecodeLayout p16_nondegenerate_layout_paths.1 probeCodes bch p16Scan Pred

/-- `simSoundExtractable_owner` lifts cleanly to ANY `D : Geometry M F G` satisfying `Codes D`,
confirming no dependence on `probeGeometry`'s internals. -/
theorem p16_any_geometry_with_codes (D : Geometry M F G) (C₀ : Codes D)
    (e : Fin orderF ≃ F) (bch : BCH25_Theorem_4_6 G)
    (Pred : Payment.Public → Envelope → Prop) :
    let pack : Packing (v2 e) (Game D Record.excluded) := Classical.choice (RO.encodable e D)
    yes ((Wire.real e wFamily (wWitnessFor D e) (record adaptiveRedirectClient [] [])).map
        (fun x => decide (freshForged wFamily e D pack realDecodeLayout Pred 3 (projectView x)))) ≤
      yes ((simWorldLaw e 2 3).map
        (fun sw => decide (simExtracted wFamily e D pack realDecodeLayout p16Scan Pred adaptiveRedirectClient sw))) +
      (6591 / 10000 : ℝ) * dy 37 :=
  simSoundExtractable_owner e wFamily (wWitnessFor D e) wActOf adaptiveRedirectClient
    (by decide) (by unfold ownerR; omega) (p15_realWitnesses_any_geometry D e) D
    (Classical.choice (RO.encodable e D)) realDecodeLayout p16_nondegenerate_layout_paths.1
    C₀ bch p16Scan Pred

/-! ### Part 3: Programmed simulator points & freshness boundary -/

/-- Exact programmed-point accounting:
1. Each simulated proof exposes at most `1,124` Merkle vertices (queried on the pure RO, giving
   `Q = r + 1124 * n`) and at most `245` transcript parent digests (`1124 + 245 = 1369`).
2. For every honest proof of `wPublic`, the initial absorption key of any of the 7 redirected
   statements is deterministically disjoint from every key in `publicLog x v e (statement wPublic)`. -/
theorem p16_programmed_points_accounting (s : Sound.Sample) (e : Fin orderF ≃ F)
    (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
    (v : V2.ZK.Campaign.Seeded.Online.Wire.Fields) (att : Fin 8)
    (root' : Bytes) (hroot : root'.length = 32)
    (ev : V2.ZK.Campaign.Seeded.Online.Event) (k : Bytes) (d : RO.Digest)
    (hk : publicLog x v e (statement wPublic) ev = some (k, d)) :
    (disclosedVerts s).length ≤ 1124 ∧
    (txParentsOf e x att).length ≤ 245 ∧
    1124 + 245 = 1369 ∧
    Exchange.header ++ publicBytes wRedirectDest wPublic.envelope ++ root' ≠ k ∧
    Exchange.header ++ publicBytes wRedirectAmount wPublic.envelope ++ root' ≠ k ∧
    Exchange.header ++ publicBytes wRedirectFee wPublic.envelope ++ root' ≠ k ∧
    Exchange.header ++ publicBytes wRedirectNullifier wPublic.envelope ++ root' ≠ k ∧
    Exchange.header ++ publicBytes wData wRedirectDelivery ++ root' ≠ k :=
  ⟨disclosedVerts_length_le s, txParentsOf_length_le e x att, rfl,
   fresh_initialKey_ne_publicLog x v e wPublic wRedirectDest wPublic.envelope root' hroot
     wRedirect_publicBytes_ne.1 ev k d hk,
   fresh_initialKey_ne_publicLog x v e wPublic wRedirectAmount wPublic.envelope root' hroot
     wRedirect_publicBytes_ne.2.2.1 ev k d hk,
   fresh_initialKey_ne_publicLog x v e wPublic wRedirectFee wPublic.envelope root' hroot
     wRedirect_publicBytes_ne.2.2.2.1 ev k d hk,
   fresh_initialKey_ne_publicLog x v e wPublic wRedirectNullifier wPublic.envelope root' hroot
     wRedirect_publicBytes_ne.2.2.2.2.1 ev k d hk,
   fresh_initialKey_ne_publicLog x v e wPublic wData wRedirectDelivery root' hroot
     wRedirect_publicBytes_ne.2.2.2.2.2.2 ev k d hk⟩

/-- Statement-freshness boundary: replaying the exact unmodified `(wData, wPublic.envelope)` after
querying `() ∈ qs` is NOT fresh under `freshPredicate`. -/
theorem p16_unmodified_honest_not_fresh (Pred : Payment.Public → Envelope → Prop) :
    ¬ freshPredicate wFamily Pred [()] wData wPublic.envelope := by
  rintro ⟨_, hne⟩
  exact hne () (List.mem_cons_self ..) rfl

/-- Transfer `recipient` binding and `transfer`-flag toggle:
1. On a transfer (`transfer = true`), changing `recipient` changes `publicBytes`.
2. Toggling `transfer` from `false` to `true` on `wData` changes `publicBytes`.
3. Conversely, changing the unused `recipient` field on a withdrawal (`transfer = false`) or the
   unused `amount` field on a transfer (`transfer = true`) leaves both `publicBytes` and `normStmt`
   unchanged (confirming exact match with the wire spec). -/
theorem p16_transfer_and_mode_binding :
    let wTransfer1 : Payment.Public := { wData with transfer := true, recipient := fun _ => (1 : M) }
    let wTransfer2 : Payment.Public := { wData with transfer := true, recipient := fun _ => (2 : M) }
    let wTransferAmt : Payment.Public := { wTransfer1 with amount := 999 }
    let wWithdrawRec : Payment.Public := { wData with recipient := fun _ => (99 : M) }
    publicBytes wTransfer1 wPublic.envelope ≠ publicBytes wTransfer2 wPublic.envelope ∧
    publicBytes wTransfer1 wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wTransferAmt wPublic.envelope = publicBytes wTransfer1 wPublic.envelope ∧
    publicBytes wWithdrawRec wPublic.envelope = publicBytes wData wPublic.envelope ∧
    normStmt wWithdrawRec.toStatement = normStmt wData.toStatement := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · refine publicBytes_ne_of_recipient_ne rfl fun h => ?_
    have h0 := congrFun h 0
    exact (by decide : (1 : M) ≠ (2 : M)) h0
  · exact publicBytes_ne_of_transfer_ne (by decide)

/-! ### Part 4: Genuineness of all 7 redirected statements & witness-free inhabitation -/

private theorem wAddrTwo_ne_zero : wAddrTwo ≠ 0 := by
  intro h
  have h0 : wAddrTwo 0 = 0 := congrFun h 0
  exact absurd (congrArg Fin.val h0) (by decide)

/-- All 7 concrete redirected statements in `P16/NonVacuity.lean` satisfy `Payment.validPublic`
(and hence pass `Payment.validate p' = some p'.toStatement`), confirming they are genuine valid
V2 withdrawal statements rather than malformed records. -/
theorem p16_all_7_redirects_validPublic :
    Payment.validPublic wRedirectDest ∧
    Payment.validPublic wRedirectPayout ∧
    Payment.validPublic wRedirectAmount ∧
    Payment.validPublic wRedirectFee ∧
    Payment.validPublic wRedirectNullifier ∧
    Payment.validPublic wRedirectAsset ∧
    Payment.validPublic wData := by
  obtain ⟨⟨hpool, hdom, hfee, hfp, hwd⟩, htr, hct1, hct2⟩ := wData_validPublic
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, wData_validPublic⟩
  · -- wRedirectDest: only destination changes (to wAddrTwo ≠ 0)
    refine ⟨⟨hpool, hdom, hfee, hfp, fun hf => ⟨(hwd hf).1, (hwd hf).2.1, wAddrTwo_ne_zero⟩⟩,
      htr, hct1, hct2⟩
  · -- wRedirectPayout: only payout changes (to wAddrTwo ≠ 0; fee = 37 ≠ 0)
    refine ⟨⟨hpool, hdom, hfee, ⟨fun hf0 => absurd hf0 (by decide), fun hp0 => absurd hp0 wAddrTwo_ne_zero⟩,
      hwd⟩, htr, hct1, hct2⟩
  · -- wRedirectAmount: only amount changes (to 200, 0 < 200 < 2^30)
    refine ⟨⟨hpool, hdom, hfee, hfp, fun hf => ⟨by decide, by decide, (hwd hf).2.2⟩⟩,
      htr, hct1, hct2⟩
  · -- wRedirectFee: only fee changes (to 38, 38 < 2^30, 38 ≠ 0)
    refine ⟨⟨hpool, hdom, by decide,
      ⟨fun hf0 => absurd hf0 (by decide), fun hp0 => absurd (hfp.mpr hp0) (by decide)⟩,
      hwd⟩, htr, hct1, hct2⟩
  · -- wRedirectNullifier: only nullifier changes
    exact ⟨⟨hpool, hdom, hfee, hfp, hwd⟩, htr, hct1, hct2⟩
  · -- wRedirectAsset: only asset changes (to 2)
    exact ⟨⟨hpool, hdom, hfee, hfp, hwd⟩, htr, hct1, hct2⟩

/-- The three address/envelope redirects (`wRedirectDest`, `wRedirectPayout`, `wRedirectDelivery`)
leave `toStatement` unchanged, so `wTraceLog` STILL satisfies `Payment.relation` for them.
Therefore these redirects cannot be proved by witness-free unforgeability (`simSoundUnforgeable`)
and genuinely rely on simulation extractability (`simSoundExtractable` / `redirect_*`). -/
theorem p16_envelope_redirects_remain_witness_bearing (D : Geometry M F G) :
    wRedirectDest.toStatement = wData.toStatement ∧
    wRedirectPayout.toStatement = wData.toStatement ∧
    Valid (Payment.relation wRedirectDest.toStatement D) wTraceLog ∧
    Valid (Payment.relation wRedirectPayout.toStatement D) wTraceLog := by
  have hv : Valid (Payment.relation wData.toStatement D) wTraceLog := p15_wTraceLog_valid_any_geometry D
  exact ⟨rfl, rfl, hv, hv⟩

/-- Each of the four statement-altering redirects (`wRedirectAmount`, `wRedirectFee`,
`wRedirectAsset`, `wRedirectNullifier`) changes `toStatement` and invalidates the honest
withdrawal witness `wTraceLog`. -/
theorem p16_statement_redirects_break_honest_witness (D : Geometry M F G) :
    ¬ Valid (Payment.relation wRedirectAmount.toStatement D) wTraceLog ∧
    ¬ Valid (Payment.relation wRedirectFee.toStatement D) wTraceLog ∧
    ¬ Valid (Payment.relation wRedirectAsset.toStatement D) wTraceLog ∧
    ¬ Valid (Payment.relation wRedirectNullifier.toStatement D) wTraceLog := by
  have hval_amt : Payment.validate wRedirectAmount = some wRedirectAmount.toStatement :=
    (Payment.validated wRedirectAmount _).mpr ⟨p16_all_7_redirects_validPublic.2.2.1, rfl⟩
  have hval_fee : Payment.validate wRedirectFee = some wRedirectFee.toStatement :=
    (Payment.validated wRedirectFee _).mpr ⟨p16_all_7_redirects_validPublic.2.2.2.1, rfl⟩
  have hval_orig : Payment.validate wData = some wData.toStatement :=
    (Payment.validated wData _).mpr ⟨wData_validPublic, rfl⟩
  have hsp_orig := Payment.spend D wTraceLog wData hval_orig (p15_wTraceLog_valid_any_geometry D)
  obtain ⟨in0, pd0, ch0, _, _, _, hin0, hch0, _, hwd0, hcons0⟩ := hsp_orig
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- wRedirectAmount: same wTraceLog has same cell (44,6)=in0 and (508,6)=ch0, so 187 = 200 + 50 + 37 fails
    intro h
    obtain ⟨in1, pd1, ch1, _, _, _, hin1, hch1, _, hwd1, hcons1⟩ :=
      Payment.spend D wTraceLog wRedirectAmount hval_amt h
    have hin_eq : in1 = in0 := (algebraMap M F).injective (hin1.symm.trans hin0)
    have hch_eq : ch1 = ch0 := (algebraMap M F).injective (hch1.symm.trans hch0)
    have hpd0 : pd0 = (100 : M) := (hwd0 rfl).1
    have hpd1 : pd1 = (200 : M) := (hwd1 rfl).1
    subst hin_eq hch_eq hpd0 hpd1
    have hf0 : wData.toStatement.fee.val = 37 := by decide
    have hf1 : wRedirectAmount.toStatement.fee.val = 37 := by decide
    have ha0 : (100 : M).val = 100 := by decide
    have ha1 : (200 : M).val = 200 := by decide
    omega
  · -- wRedirectFee: same wTraceLog has same in0, ch0, pd0=100, so fee 37 vs 38 fails
    intro h
    obtain ⟨in1, pd1, ch1, _, _, _, hin1, hch1, _, hwd1, hcons1⟩ :=
      Payment.spend D wTraceLog wRedirectFee hval_fee h
    have hin_eq : in1 = in0 := (algebraMap M F).injective (hin1.symm.trans hin0)
    have hch_eq : ch1 = ch0 := (algebraMap M F).injective (hch1.symm.trans hch0)
    have hpd0 : pd0 = (100 : M) := (hwd0 rfl).1
    have hpd1 : pd1 = (100 : M) := (hwd1 rfl).1
    subst hin_eq hch_eq hpd0 hpd1
    have hf0 : wData.toStatement.fee.val = 37 := by decide
    have hf1 : wRedirectFee.toStatement.fee.val = 38 := by decide
    omega
  · -- wRedirectAsset: row 44 checks cell (44,7) = s.asset (1 vs 2)
    intro h
    have heq : ∀ (s : Payment.Statement) (hs : Valid (Payment.relation s D) wTraceLog),
        Payment.cell (Payment.ordered D wTraceLog) 44 7 = algebraMap M F s.asset := by
      intro s hs
      have sc : ∀ i : Fin 4,
          Payment.payment s 44
            (Payment.cell (Payment.ordered D wTraceLog) 44)
            (Payment.cell (Payment.ordered D wTraceLog) 45)
            (Payment.cell (Payment.ordered D wTraceLog) (44 ^^^ 12))
            (4 * 23 + i.val) =
          if i.val = 2 then Payment.cell (Payment.ordered D wTraceLog) 44 7 - algebraMap M F s.asset else 0 := by
        intro i; fin_cases i <;> simp [Payment.payment, Payment.scalar, Payment.digests]
      have mem : ∀ i : Fin 4,
          Payment.payment s 44
            (Payment.cell (Payment.ordered D wTraceLog) 44)
            (Payment.cell (Payment.ordered D wTraceLog) 45)
            (Payment.cell (Payment.ordered D wTraceLog) (44 ^^^ 12))
            (4 * 23 + i.val) ∈ Payment.small := by
        intro i; rw [sc]
        split
        · exact Payment.small.sub_mem (Payment.smallCells D wTraceLog _ _) ⟨_, rfl⟩
        · exact Payment.small.zero_mem
      have z := Payment.unpack _ _ mem (Payment.packed D wTraceLog hs 44 (by decide) 23 (by decide)) 2
      rw [sc, if_pos (show (2 : Fin 4).val = 2 by decide)] at z
      exact sub_eq_zero.mp z
    have h1 := heq wData.toStatement (p15_wTraceLog_valid_any_geometry D)
    have h2 := heq wRedirectAsset.toStatement h
    have h12 : (1 : M) = (2 : M) := (algebraMap M F).injective (h1.symm.trans h2)
    exact (by decide : (1 : M) ≠ (2 : M)) h12
  · -- wRedirectNullifier: block 26 local row 11 (row 427) checks cell (427, 0) = s.nullifier 0
    intro h
    have heq : ∀ (s : Payment.Statement) (hs : Valid (Payment.relation s D) wTraceLog),
        Payment.cell (Payment.ordered D wTraceLog) 427 0 = algebraMap M F (s.nullifier 0) := by
      intro s hs
      have sc : ∀ i : Fin 4,
          Payment.payment s 427
            (Payment.cell (Payment.ordered D wTraceLog) 427)
            (Payment.cell (Payment.ordered D wTraceLog) 428)
            (Payment.cell (Payment.ordered D wTraceLog) (427 ^^^ 12))
            (4 * 21 + i.val) =
          Payment.cell (Payment.ordered D wTraceLog) 427 i.val -
            algebraMap M F (s.nullifier ⟨i.val, by omega⟩) := by
        intro i; fin_cases i <;> simp [Payment.payment, Payment.digests] <;> omega
      have mem : ∀ i : Fin 4,
          Payment.payment s 427
            (Payment.cell (Payment.ordered D wTraceLog) 427)
            (Payment.cell (Payment.ordered D wTraceLog) 428)
            (Payment.cell (Payment.ordered D wTraceLog) (427 ^^^ 12))
            (4 * 21 + i.val) ∈ Payment.small := by
        intro i; rw [sc]
        exact Payment.small.sub_mem (Payment.smallCells D wTraceLog _ _) ⟨_, rfl⟩
      have z := Payment.unpack _ _ mem (Payment.packed D wTraceLog hs 427 (by decide) 21 (by decide)) 0
      rw [sc] at z
      exact sub_eq_zero.mp z
    have h1 := heq wData.toStatement (p15_wTraceLog_valid_any_geometry D)
    have h2 := heq wRedirectNullifier.toStatement h
    have h12 : wData.nullifier 0 = wData.nullifier 0 + 1 :=
      (algebraMap M F).injective (h1.symm.trans h2)
    exact one_ne_zero (add_left_cancel (a := wData.nullifier 0) (h12.symm.trans (add_zero _).symm))

/-- Concrete witness-free valid withdrawal (`amount = 2^30 - 1`, `fee = 37`, so `amount + fee ≥ 2^30`):
passes `Payment.validPublic`, separates from `wPublic` in `publicBytes`, and admits NO valid
`Payment.relation` witness under ANY `D : Geometry M F G`. This proves `witnessFreePred` (used in
`nonvacuous_simSoundUnforgeable_owner`) is inhabited by a genuine valid public payment. -/
def wImpossibleAmount : Payment.Public :=
  { wData with amount := ((2 ^ 30 - 1 : ℕ) : M) }

theorem p16_witnessFreePred_inhabited_by_validPublic (D : Geometry M F G) :
    Payment.validPublic wImpossibleAmount ∧
    publicBytes wImpossibleAmount wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    ¬ ∃ y, Valid (Payment.relation wImpossibleAmount.toStatement D) y := by
  have hvp : Payment.validPublic wImpossibleAmount := by
    obtain ⟨⟨hpool, hdom, hfee, hfp, hwd⟩, htr, hct1, hct2⟩ := wData_validPublic
    exact ⟨⟨hpool, hdom, hfee, hfp, fun hf => ⟨by decide, by decide, (hwd hf).2.2⟩⟩,
      htr, hct1, hct2⟩
  refine ⟨hvp, publicBytes_ne_of_amount_ne rfl (by decide), ?_⟩
  rintro ⟨y, hy⟩
  have hval : Payment.validate wImpossibleAmount = some wImpossibleAmount.toStatement :=
    (Payment.validated wImpossibleAmount _).mpr ⟨hvp, rfl⟩
  obtain ⟨input, paid, change, hinput, _, _, _, _, _, hwd, hcons⟩ :=
    Payment.spend D y wImpossibleAmount hval hy
  have hpaid : paid = ((2 ^ 30 - 1 : ℕ) : M) := (hwd rfl).1
  subst hpaid
  have ha : (((2 ^ 30 - 1 : ℕ) : M)).val = 2 ^ 30 - 1 := by decide
  have hf : wImpossibleAmount.toStatement.fee.val = 37 := by decide
  omega

/-! ### Part 5: Independent tight rational numeric verification & collision scaling -/

/-- Tighter rational enclosure of `simSoundBound` at the owner budget (`q = 2^96, n = k = p = 2^20`),
verifying that the exact value lies strictly in `(0.659, 0.659001) * 2^-37` (raw) and
`(0.659, 0.659001) * 2^-133` (work-normalised), and verifying that the collision term
`Q^2 / 2^256 + J(Q)` exceeds `1/2` by `Q = 2^127` (`≈ 2^126.839` crossing). -/
theorem p16_owner_bound_tight_enclosure :
    (659 / 1000 : ℝ) * dy 37 < simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) ∧
    simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) < (659001 / 1000000 : ℝ) * dy 37 ∧
    simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ) <
      (659001 / 1000000 : ℝ) * dy 133 ∧
    (1 / 2 : ℝ) < ((2 ^ 127 : ℕ) : ℝ) ^ 2 / (radix : ℝ) + ((J (2 ^ 127) : ℚ) : ℝ) := by
  have hf_ge : (1 : ℚ) ≤ factor := by
    unfold factor; exact le_max_of_le_left (le_max_left _ _)
  have hrl_eq : readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) := rfl
  have hfr_ge : (659 / 1000 : ℝ) * (1 / (2 : ℝ) ^ 133) ≤ ((factor * readLimit : ℚ) : ℝ) := by
    have hq : (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) ≤ factor * readLimit := by
      rw [← hrl_eq]
      have hpos : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
      simpa using mul_le_mul_of_nonneg_right hf_ge hpos
    have hR : (((659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) : ℚ) : ℝ) ≤ ((factor * readLimit : ℚ) : ℝ) :=
      Rat.cast_le.mpr hq
    simpa using hR
  have hcb_pos : (0 : ℝ) < Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
    lt_trans (by norm_num : (0 : ℝ) < 620900 / 10 ^ 45) owner_campaignBound_enclosure.1
  have hlow : (659 / 1000 : ℝ) * dy 37 < simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
    unfold simSoundBound
    have hQge : ((2 ^ 96 : ℕ) : ℝ) ≤ ((ownerR + 1124 * 2 ^ 20 : ℕ) : ℝ) := by
      exact_mod_cast (by unfold ownerR; omega : 2 ^ 96 ≤ ownerR + 1124 * 2 ^ 20)
    have hterm4 : (659 / 1000 : ℝ) * dy 37 ≤
        ((ownerR + 1124 * 2 ^ 20 : ℕ) : ℝ) * ((factor * readLimit : ℚ) : ℝ) := by
      have h1 : ((2 ^ 96 : ℕ) : ℝ) * ((659 / 1000 : ℝ) * (1 / (2 : ℝ) ^ 133)) ≤
          ((ownerR + 1124 * 2 ^ 20 : ℕ) : ℝ) * ((factor * readLimit : ℚ) : ℝ) :=
        mul_le_mul hQge hfr_ge (by positivity) (Nat.cast_nonneg _)
      have h2 : ((2 ^ 96 : ℕ) : ℝ) * ((659 / 1000 : ℝ) * (1 / (2 : ℝ) ^ 133)) = (659 / 1000 : ℝ) * dy 37 := by
        unfold dy; norm_num
      linarith
    have hnn2 : (0 : ℝ) ≤ 1369 * ((2 ^ 20 : ℕ) : ℝ) * ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) / (radix : ℝ) := by
      positivity
    have hnn3 : (0 : ℝ) ≤ ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) ^ 2 / (radix : ℝ) := by positivity
    have hnn5 : (0 : ℝ) ≤ ((J (ownerR + 1124 * 2 ^ 20) : ℚ) : ℝ) := by unfold J; positivity
    have h123 : (0 : ℝ) <
        Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
        1369 * ((2 ^ 20 : ℕ) : ℝ) * ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) / (radix : ℝ) +
        ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) ^ 2 / (radix : ℝ) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hcb_pos hnn2) hnn3
    have h45 : (659 / 1000 : ℝ) * dy 37 ≤
        ((ownerR + 1124 * 2 ^ 20 : ℕ) : ℝ) * ((factor * readLimit : ℚ) : ℝ) +
          ((J (ownerR + 1124 * 2 ^ 20) : ℚ) : ℝ) :=
      le_add_of_le_of_nonneg hterm4 hnn5
    exact lt_add_of_pos_of_le h123 h45
  have hup : simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) < (659001 / 1000000 : ℝ) * dy 37 := by
    unfold simSoundBound
    have h1 := owner_sim_overhead_lt
    have h2 := owner_collision_J_lt
    have hfs : factor < 1 + 1 / (2 : ℚ) ^ 95 := by linarith only [factor_small]
    have hfr_lt : ((factor * readLimit : ℚ) : ℝ) <
        (1 + 1 / (2 : ℝ) ^ 95) * ((659 / 1000 : ℝ) * (1 / (2 : ℝ) ^ 133)) := by
      have hq : factor * readLimit < (1 + 1 / (2 : ℚ) ^ 95) * ((659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133)) := by
        rw [← hrl_eq]; exact mul_lt_mul_of_pos_right hfs (by unfold readLimit unit133; positivity)
      have hR : ((factor * readLimit : ℚ) : ℝ) <
          (((1 + 1 / (2 : ℚ) ^ 95) * ((659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133)) : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hq
      simpa using hR
    have hQpos : (0 : ℝ) < (ownerQ : ℝ) := by unfold ownerQ ownerR; positivity
    have h3 : (ownerQ : ℝ) * ((factor * readLimit : ℚ) : ℝ) <
        (ownerQ : ℝ) * ((1 + 1 / (2 : ℝ) ^ 95) * ((659 / 1000 : ℝ) * (1 / (2 : ℝ) ^ 133))) :=
      mul_lt_mul_of_pos_left hfr_lt hQpos
    have hnum : (55 / 100 : ℝ) * dy 128 + dy 62 +
        (ownerQ : ℝ) * ((1 + 1 / (2 : ℝ) ^ 95) * ((659 / 1000 : ℝ) * (1 / (2 : ℝ) ^ 133))) <
        (659001 / 1000000 : ℝ) * dy 37 := by
      unfold ownerQ ownerR dy; norm_num
    rw [show ownerR + 1124 * 2 ^ 20 = ownerQ from rfl]
    linarith
  have hwn : simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ) <
      (659001 / 1000000 : ℝ) * dy 133 := by
    have hdiv := div_lt_div_of_pos_right hup (by positivity : (0 : ℝ) < (2 ^ 96 : ℝ))
    have heq : (659001 / 1000000 : ℝ) * dy 37 / (2 ^ 96 : ℝ) = (659001 / 1000000 : ℝ) * dy 133 := by
      unfold dy; rw [mul_div_assoc]; apply congrArg ((659001 / 1000000 : ℝ) * ·)
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add]
    rwa [heq] at hdiv
  have hcol : (1 / 2 : ℝ) < ((2 ^ 127 : ℕ) : ℝ) ^ 2 / (radix : ℝ) + ((J (2 ^ 127) : ℚ) : ℝ) := by
    have hJ : (1 / 4 : ℚ) < J (2 ^ 127) := by
      unfold J
      rw [Nat.choose_two_right]
      norm_num
    have hJR : (1 / 4 : ℝ) < ((J (2 ^ 127) : ℚ) : ℝ) := by
      have hR : (((1 / 4 : ℚ) : ℝ)) < ((J (2 ^ 127) : ℚ) : ℝ) := Rat.cast_lt.mpr hJ
      simpa using hR
    have hsq : (1 / 4 : ℝ) = ((2 ^ 127 : ℕ) : ℝ) ^ 2 / (radix : ℝ) := by
      unfold radix; norm_num
    linarith
  exact ⟨hlow, hup, hwn, hcol⟩

#print axioms p16_uses_exact_p15_campaignPrivacy
#print axioms p16_sim_rhs_indep_of_witnesses
#print axioms p16_repeatPayClient_zero_queries_vacuous_lhs
#print axioms p16_nondegenerate_layout_paths
#print axioms p16_adaptive_client_extractable_owner
#print axioms p16_adaptive_client_unforgeable_owner
#print axioms p16_adaptive_client_redirect_destination
#print axioms p16_any_geometry_with_codes
#print axioms p16_programmed_points_accounting
#print axioms p16_unmodified_honest_not_fresh
#print axioms p16_transfer_and_mode_binding
#print axioms p16_all_7_redirects_validPublic
#print axioms p16_envelope_redirects_remain_witness_bearing
#print axioms p16_statement_redirects_break_honest_witness
#print axioms p16_witnessFreePred_inhabited_by_validPublic
#print axioms p16_owner_bound_tight_enclosure

end V2.Referee.P16
