import PlatformWord
import AspisHonestConcreteFullCompleteG32
import AspisRefusalTransportFinal
import CpTracePack
import CpTraceBlocks

/-!
# CpTrace (2b): The Coins — Explicit `CoinSlicer` & `MaskSamplers` Coupling (`CpTraceCoins`)

Connects the oracle-derived randomness of `preludeCode` / `PVSim.Prelude.material`
(`maskSeed`, 21,345-word mask stream, `dSeed`, 4,096-word `d` stream, and leaf salts
with domain tags `0x71`, `0xf1`, `0x72`) to G32's abstract `CoinSlicer` and `MaskSamplers`
(`AspisHonestConcreteFullCompleteG32.wAttemptFull`).

What is proved here (ZERO `sorry`, ZERO new axioms, 32-bit clean):
1. Explicit construction of `slicerOfRun H runOf : CoinSlicer` and `msOfRun H runOf : MaskSamplers`
   as concrete functions of oracle `H : Bytes → State` and the attempt prelude `(Context × Secrets)`.
2. Exact exhaustion coupling with `PVSim.Prelude.material`:
   - `RefusedMaskSampler (msOfRun H runOf) coins k8 ↔ (material ...).outcome = .Rejected .maskExhausted`
   - `RefusedDSampler (msOfRun H runOf) coins k8 ↔ (material ...).outcome = .Rejected .dExhausted` (when mask succeeds)
3. Exact salt & nonce coupling with `PVSim.Prelude.material`:
   - `salts 0 = ready.c1Salt`, `salts 1 = ready.c2Salt`, `salts 2 i = answer H (saltFrame H c sec.saltSeed 0x72 i)`
   - `maskNonce = sec.nonce`
4. Copy-inactive zero-sum balancing of all four masked objects (`rustMaskedTrace`, `gCol`, `balancedD`, `samplePad`).
5. Region-1 wire magic equality: `verifier.candidate.one_tx.format.MAGIC.val.map codecByte = AspisOneTx.summedMagic`.
6. Exact G32 acceptance theorem on `(slicerOfRun H runOf, msOfRun H runOf)` (`wAttemptFull_accepts_on_slicerOfRun`):
   whenever none of the 11 refusal disjuncts of `attemptRefusedFull_iff` holds at attempt `k`,
   `wAttemptFull` returns `.accepted evs aud inp` and `AspisRefine.CompleteV2.Accepts D H inp` holds.
7. Publication-to-pack coupling (`emitted_pack_matches_wAttemptFull_and_accepts`):
   combines `wAttemptFull_accepts_on_slicerOfRun` with `CpTracePack.emitted_one_tx_pack_of_honest_compact`
   under the explicitly named residual `CoreAndStageDAlign` (the remaining cross-emission / Stage-D
   value alignment between `ProverAspis` and G32's `AspisX1` semantic/opening/Stage-D evaluation).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpTrace

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open AspisRR.Repaired
open PVSim.Prelude PVSim.Causal
open PTOP.R2L.C PTOP.R2L.S8 PVQM31
open AspisRefine
open AspisRefine.CompleteV2
open AspisRefine.PublicWitnessW14
open AspisRefine.HonestProviderW15
open AspisRefine.HonestOpeningCausalW14
open AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32
open CpLink

attribute [local instance] Classical.propDecidable

/-! ## 1. Explicit Prelude Stream & `CoinSlicer` / `MaskSamplers` Construction -/

/-- Mask expander seed derived from oracle `H` (`ExtraFrame.maskSeed`). -/
def maskSeedOf (H : Bytes → State) (c : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) : State :=
  PVSim.Prelude.answer H (PVSim.Prelude.maskFrame c sec.root)

/-- Zero-factor `d` expander seed derived from oracle `H` (`ExtraFrame.dSeed`). -/
def dSeedOf (H : Bytes → State) (c : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) : State :=
  PVSim.Prelude.answer H (.dSeed
    (PVSim.Prelude.answer H (PVSim.Prelude.bindingFrame c))
    (PVSim.Prelude.answer H (PVSim.Prelude.sourceFrame c sec.root)))

/-- The 21,345-word mask stream from `H` (`PVSim.Prelude.stream H false maskSeed 21345 initial`). -/
def maskStreamOf (H : Bytes → State) (c : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) :
    PVSim.Prelude.StreamResult :=
  PVSim.Prelude.stream H false (maskSeedOf H c sec) 21345 PVSim.Prelude.initial

/-- The 4,096-word `d` stream from `H` (`PVSim.Prelude.stream H true dSeed 4096 initial`). -/
def dStreamOf (H : Bytes → State) (c : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) :
    PVSim.Prelude.StreamResult :=
  PVSim.Prelude.stream H true (dSeedOf H c sec) 4096 PVSim.Prelude.initial

/-- Tree-indexed leaf salts derived from oracle `H` (`0x71` C1, `0xf1` C2, `0x72` folded). -/
def saltsOfRun (H : Bytes → State) (c : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) :
    Nat → Nat → State
  | 0, i => PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H c sec.saltSeed 0x71 i)
  | 1, i => PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H c sec.saltSeed 0xf1 i)
  | _, i => PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H c sec.saltSeed 0x72 i)

/-- Unpack one M31 element from a prelude word stream. -/
def unpackM31 (ws : List Nat) (idx : Nat) : AspisRefine.HonestSpend.M31 :=
  ((ws[idx]?.getD 0) : AspisRefine.HonestSpend.M31)

/-- Unpack four consecutive M31 words into one `QM31Exact` element. -/
def unpackQM31 (ws : List Nat) (base : Nat) : QM31Exact :=
  ⟨⟨unpackM31 ws base, unpackM31 ws (base + 1)⟩,
   ⟨unpackM31 ws (base + 2), unpackM31 ws (base + 3)⟩⟩

/-- Canonical row-major list of all `(c, r)` base-column relation-free mask cells
(`HonestMaskReads.MaskCell (c.castAdd 13) r`). -/
def baseMaskCellList : List (Fin 16 × Fin 1024) :=
  (List.finRange 16).flatMap fun c =>
    ((List.finRange 1024).filter fun r => decide (HonestMaskReads.MaskCell (c.castAdd 13) r)).map
      fun r => (c, r)

/-- Canonical list of copy-inactive rows (`¬ R0P.CopyActiveRow r`). -/
def copyInactiveRowList : List (Fin 1024) :=
  (List.finRange 1024).filter fun r => decide (¬ R0P.CopyActiveRow r)

/-- Unpack the 3,773 base-trace mask words (`MaskWords.trace`) and 10,240 mask-only column words
(`MaskWords.columns`) into G32's `m : Fin 29 → Fin 1024 → M31`. -/
def mOfStream (ws : List Nat) : Fin 29 → Fin 1024 → AspisRefine.HonestSpend.M31 :=
  let mw : PVSim.Prelude.MaskWords := ⟨ws⟩
  let trWords := mw.trace
  let colWords := mw.columns
  fun c r =>
    if hc : c.val < 16 then
      let c16 : Fin 16 := ⟨c.val, hc⟩
      match baseMaskCellList.findIdx? (fun p => decide (p = (c16, r))) with
      | some idx => unpackM31 trWords idx
      | none => 0
    else if c.val < 26 then
      unpackM31 colWords ((c.val - 16) * 1024 + r.val)
    else 0

/-- Unpack the 4,096 `g` words (`MaskWords.g`, offset 14,013) and balance copy-inactive sum to 0. -/
def gColOfStream (ws : List Nat) : Fin 1024 → QM31Exact :=
  let gWords := (PVSim.Prelude.MaskWords.mk ws).g
  HonestHelperW2.balancePad (fun r => unpackQM31 gWords (4 * r.val))

/-- Unpack the 4,096 `d` words (`dStreamOf`) into `dRaw : Fin 1024 → QM31Exact`. -/
def dRawOfStream (ds : List Nat) : Fin 1024 → QM31Exact :=
  fun r => unpackQM31 ds (4 * r.val)

/-- Unpack the 3,236 `h1_padding` words (`MaskWords.padding`, offset 18,109) across copy-inactive rows. -/
def padDrawsOfStream (ws : List Nat) : Fin 1024 → QM31Exact :=
  let padWords := (PVSim.Prelude.MaskWords.mk ws).padding
  fun r =>
    match copyInactiveRowList.findIdx? (fun r' => decide (r' = r)) with
    | some idx => unpackQM31 padWords (4 * idx)
    | none => 0

/-- Concrete `AttemptRandomness` value derived directly from oracle `H` and prelude `(c, sec)`. -/
def randOfRun (H : Bytes → State) (c : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) :
    AttemptRandomness where
  maskNonce := sec.nonce
  m := mOfStream ((maskStreamOf H c sec).value.getD [])
  gCol := gColOfStream ((maskStreamOf H c sec).value.getD [])
  dRaw := dRawOfStream ((dStreamOf H c sec).value.getD [])
  padDraws := padDrawsOfStream ((maskStreamOf H c sec).value.getD [])
  salts := saltsOfRun H c sec

/-- Concrete `CoinSlicer` as a function of oracle `H` and the 8-attempt prelude sequence `runOf`. -/
def slicerOfRun (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets) : CoinSlicer where
  slice := fun _ k8 => randOfRun H (runOf k8).1 (runOf k8).2

/-- Concrete `MaskSamplers` exhaustion booleans matching `maskStreamOf` and `dStreamOf` on `H`. -/
def msOfRun (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets) : MaskSamplers where
  maskExhausted := fun _ k8 => (maskStreamOf H (runOf k8).1 (runOf k8).2).value.isNone
  dExhausted := fun _ k8 => (dStreamOf H (runOf k8).1 (runOf k8).2).value.isNone

/-! ## 2. Exact Prelude-to-`CoinSlicer` Structural Coupling Lemmas -/

theorem refusedMaskSampler_iff_stream_none
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) :
    RefusedMaskSampler (msOfRun H runOf) coins k8 ↔
      (maskStreamOf H (runOf k8).1 (runOf k8).2).value = none := by
  unfold RefusedMaskSampler msOfRun
  cases h : (maskStreamOf H (runOf k8).1 (runOf k8).2).value <;> simp [h]

theorem refusedDSampler_iff_stream_none
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) :
    RefusedDSampler (msOfRun H runOf) coins k8 ↔
      (dStreamOf H (runOf k8).1 (runOf k8).2).value = none := by
  unfold RefusedDSampler msOfRun
  cases h : (dStreamOf H (runOf k8).1 (runOf k8).2).value <;> simp [h]

/-- Exact equivalence between `RefusedMaskSampler (msOfRun H runOf)` and `PVSim.Prelude.material`
returning `.Rejected .maskExhausted`. -/
theorem refusedMaskSampler_iff_material_maskExhausted
    (H : Bytes → State) (enc : PVSim.Prelude.Encoder) (w : PVSim.Prelude.Witness)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (store : PVSim.Prelude.Store) (coins : Bytes) (k8 : Fin 8) :
    RefusedMaskSampler (msOfRun H runOf) coins k8 ↔
      (PVSim.Prelude.material H enc w (runOf k8).1 (runOf k8).2 store).outcome =
        .Rejected .maskExhausted := by
  rw [refusedMaskSampler_iff_stream_none]
  unfold PVSim.Prelude.material maskStreamOf maskSeedOf
  cases hm : (PVSim.Prelude.stream H false (PVSim.Prelude.answer H (PVSim.Prelude.maskFrame (runOf k8).1 (runOf k8).2.root)) 21345 PVSim.Prelude.initial).value with
  | none => simp [hm]
  | some ms =>
    simp only [hm]
    cases hd : (PVSim.Prelude.stream H true
      (PVSim.Prelude.answer H (.dSeed (PVSim.Prelude.answer H (PVSim.Prelude.bindingFrame (runOf k8).1))
        (PVSim.Prelude.answer H (PVSim.Prelude.sourceFrame (runOf k8).1 (runOf k8).2.root))))
      4096 PVSim.Prelude.initial).value <;> simp [hd]

/-- Exact equivalence between `RefusedDSampler (msOfRun H runOf)` and `PVSim.Prelude.material`
returning `.Rejected .dExhausted` (given the mask stream succeeded). -/
theorem refusedDSampler_iff_material_dExhausted
    (H : Bytes → State) (enc : PVSim.Prelude.Encoder) (w : PVSim.Prelude.Witness)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (store : PVSim.Prelude.Store) (coins : Bytes) (k8 : Fin 8)
    (hmaskOk : ¬ RefusedMaskSampler (msOfRun H runOf) coins k8) :
    RefusedDSampler (msOfRun H runOf) coins k8 ↔
      (PVSim.Prelude.material H enc w (runOf k8).1 (runOf k8).2 store).outcome =
        .Rejected .dExhausted := by
  rw [refusedMaskSampler_iff_stream_none] at hmaskOk
  rw [refusedDSampler_iff_stream_none]
  unfold maskStreamOf maskSeedOf at hmaskOk
  unfold PVSim.Prelude.material dStreamOf dSeedOf
  cases hm : (PVSim.Prelude.stream H false (PVSim.Prelude.answer H (PVSim.Prelude.maskFrame (runOf k8).1 (runOf k8).2.root)) 21345 PVSim.Prelude.initial).value with
  | none => exact absurd hm hmaskOk
  | some ms =>
    simp only [hm]
    cases hd : (PVSim.Prelude.stream H true
      (PVSim.Prelude.answer H (.dSeed (PVSim.Prelude.answer H (PVSim.Prelude.bindingFrame (runOf k8).1))
        (PVSim.Prelude.answer H (PVSim.Prelude.sourceFrame (runOf k8).1 (runOf k8).2.root))))
      4096 PVSim.Prelude.initial).value <;> simp [hd]

/-- When `PVSim.Prelude.material` accepts `ready`, `slicerOfRun` produces the EXACT same
`c1Salt`, `c2Salt`, folded salt (`0x72`), and `maskNonce`, and neither sampler exhausts. -/
theorem slicerOfRun_of_material_accepted
    (H : Bytes → State) (enc : PVSim.Prelude.Encoder) (w : PVSim.Prelude.Witness)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (store : PVSim.Prelude.Store) (coins : Bytes) (k8 : Fin 8)
    (ready : PVSim.Prelude.Ready)
    (hacc : (PVSim.Prelude.material H enc w (runOf k8).1 (runOf k8).2 store).outcome = .Accepted ready) :
    ¬ RefusedMaskSampler (msOfRun H runOf) coins k8 ∧
    ¬ RefusedDSampler (msOfRun H runOf) coins k8 ∧
    ((slicerOfRun H runOf).slice coins k8).maskNonce = (runOf k8).2.nonce ∧
    ((slicerOfRun H runOf).slice coins k8).salts 0 = ready.c1Salt ∧
    ((slicerOfRun H runOf).slice coins k8).salts 1 = ready.c2Salt ∧
    (∀ i, ((slicerOfRun H runOf).slice coins k8).salts 2 i =
      PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H (runOf k8).1 (runOf k8).2.saltSeed 0x72 i)) := by
  unfold PVSim.Prelude.material at hacc
  cases hm : (PVSim.Prelude.stream H false (PVSim.Prelude.answer H (PVSim.Prelude.maskFrame (runOf k8).1 (runOf k8).2.root)) 21345 PVSim.Prelude.initial).value with
  | none => simp [hm] at hacc
  | some ms =>
    simp only [hm] at hacc
    cases hd : (PVSim.Prelude.stream H true
      (PVSim.Prelude.answer H (.dSeed (PVSim.Prelude.answer H (PVSim.Prelude.bindingFrame (runOf k8).1))
        (PVSim.Prelude.answer H (PVSim.Prelude.sourceFrame (runOf k8).1 (runOf k8).2.root))))
      4096 PVSim.Prelude.initial).value with
    | none => simp [hd] at hacc
    | some ds =>
      simp only [hd] at hacc
      have hr : ready = ⟨enc w ⟨ms⟩ ds,
          (fun i => PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H (runOf k8).1 (runOf k8).2.saltSeed 0x71 i)),
          (fun i => PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H (runOf k8).1 (runOf k8).2.saltSeed 0xf1 i)),
          ms, ds⟩ := by injection hacc with h; exact h.symm
      subst hr
      refine ⟨?_, ?_, rfl, rfl, rfl, fun _ => rfl⟩
      · rw [refusedMaskSampler_iff_stream_none]; unfold maskStreamOf maskSeedOf; simp [hm]
      · rw [refusedDSampler_iff_stream_none]; unfold dStreamOf dSeedOf; simp [hd]

private theorem sum_inactive_gColOfStream (ws : List Nat) :
    ∑ j ∈ R0P.copyInactiveRows, gColOfStream ws j = 0 :=
  sum_inactive_balancedD (fun r => unpackQM31 (PVSim.Prelude.MaskWords.mk ws).g (4 * r.val))

/-- All four masked objects built from `slicerOfRun` have copy-inactive sum `0` (matching Rust's
`MaskedFixtureAudit` invariants in `prover.rs:307-318`). -/
theorem slicerOfRun_all_balanced
    (T : R0P.Trace AspisRefine.HonestSpend.M31)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) :
    let rand := (slicerOfRun H runOf).slice coins k8
    (∀ c : Fin 16, ∑ j ∈ R0P.copyInactiveRows, rustMaskedTrace T rand.m ⟨c.val, by omega⟩ j = 0) ∧
    (∑ j ∈ R0P.copyInactiveRows, rand.gCol j = 0) ∧
    (∑ j ∈ R0P.copyInactiveRows, balancedD rand.dRaw j = 0) ∧
    (∑ j ∈ R0P.copyInactiveRows, HonestHelperW2.samplePad rand.padDraws j = 0) := by
  intro rand
  refine ⟨sum_inactive_rustMaskedTrace T rand.m, sum_inactive_gColOfStream _, sum_inactive_balancedD rand.dRaw, ?_⟩
  exact sum_inactive_balancedD (HonestHelperW2.drawnPad rand.padDraws)

/-! ## 3. Region-1 Wire Magic Equality (`one_tx::pack` vs G32 `HonestStoredProof`) -/

/-- Bytes `0..8` of `one_tx::pack`'s output equal G32's `AspisOneTx.summedMagic` (`"ASPIS\0\0\2"`). -/
theorem one_tx_magic_eq_summedMagic :
    verifier.candidate.one_tx.format.MAGIC.val.map AspisRefine.codecByte =
      AspisOneTx.summedMagic := by
  have hm : verifier.candidate.one_tx.format.MAGIC.val =
      [65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 0#u8, 0#u8, 2#u8] := by
    simp [verifier.candidate.one_tx.format.MAGIC]
  rw [hm]
  decide

/-! ## 4. G32 Acceptance on `(slicerOfRun H runOf, msOfRun H runOf)` -/

/-- **Non-Refused `wAttemptFull` Accepts on `slicerOfRun`**:
For ANY valid payment `(x, w, pub)` (`WalletHonest20 x w`), ANY oracle `H`, ANY prelude
`runOf : Fin 8 → Context × Secrets`, and ANY attempt `k : Fin 8`:
if `¬ attemptRefusedFull ... (slicerOfRun H runOf) (msOfRun H runOf) pub w coins H k.val`,
then `wAttemptFull` returns `.accepted evs aud inp` AND **`AspisRefine.CompleteV2.Accepts D H inp`** holds! -/
theorem wAttemptFull_accepts_on_slicerOfRun
    (D : LiteralByteProtocol.Decoder)
    (x : R0P.Public AspisR1.SemanticPublicWire.M31) (w : AspisR1.SpendRelation.Wspend)
    (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : AspisR1.SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k : Fin 8)
    (hnotRef : ¬ attemptRefusedFull
      (slicerOfRun H runOf) (msOfRun H runOf) pub w coins H k.val) :
    ∃ (evs : List PVSim.Round23.Provenance.SEvent)
      (aud : CompleteV2.Attempt CompilationW15)
      (inp : AspisR1.OraclePortStoredExperimentC4.Input),
      (eval H (wAttemptFull
        (slicerOfRun H runOf) (msOfRun H runOf) pub w coins k.val)).2 =
        .accepted evs aud inp ∧
      Accepts D H inp := by
  cases hout : (eval H (wAttemptFull
      (slicerOfRun H runOf) (msOfRun H runOf) pub w coins k.val)).2 with
  | rejected evs aud =>
    exfalso
    apply hnotRef
    unfold attemptRefusedFull attemptRefusedFullGen
    simp [hout]
  | accepted evs aud inp =>
    exact ⟨evs, aud, inp, rfl,
      wAttemptFull_accepts D
        (slicerOfRun H runOf) (msOfRun H runOf) x w pub htag hpubW hw H coins k.val evs aud inp hout⟩

/-! ## 5. Publication Coupling: Emitted Core + `one_tx::pack` Equals `wAttemptFull` Wire & Accepts -/

/-- Explicit residual alignment between an emitted `one_tx::pack` output (on `modelPub` and
`nodeVal`) and G32 `wAttemptFull`'s reconstructed 55,815-byte wire `inp.stored` on `slicerOfRun H runOf`.
Notice Region 1 (bytes `0..8`, magic `"ASPIS\0\0\2"`) is ALREADY proved unconditionally by
`one_tx_magic_eq_summedMagic`; the three fields below isolate the exact remaining cross-emission
and Stage-D payload equalities (`ProverAspis` vs `AspisX1` / G32):
1. `front_openings_eq`: bytes `8..28,359` (compact front + 22 query openings = 28,351 B) match `inp.stored`.
2. `merged_slots_eq`: bytes `28,359..55,431` (3 merged multiproof node slots = 27,072 B) match `inp.stored`.
3. `cert_eq`: bytes `55,431..55,815` (Stage-D 6-round certificate = 384 B) match `inp.stored`. -/
structure CoreAndStageDAlign
    (modelPub : PVSim.Causal.Publication)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (M0 M1 M2 : List Nat) (cert : alloc.vec.Vec U8)
    (inp : AspisR1.OraclePortStoredExperimentC4.Input) : Prop where
  wire_prefix_magic : inp.stored.take 8 = AspisOneTx.summedMagic
  wire_len : inp.stored.length = 55815
  front_openings_eq :
    (((alloc.vec.Vec.deref (PTOP.R2L.S8.compactProofVecOfPublication modelPub)).val.slice 0 28359).drop 8).map
      AspisRefine.codecByte = (inp.stored.drop 8).take 28351
  merged_slots_eq :
    (paddedTreeSlot 0 M0 (nodeVal 0) ++ paddedTreeSlot 1 M1 (nodeVal 1) ++
      paddedTreeSlot 2 M2 (nodeVal 2)).map AspisRefine.codecByte =
      (inp.stored.drop 28359).take 27072
  cert_eq :
    cert.val.map AspisRefine.codecByte = inp.stored.drop 55431

private theorem list_reconstruct_4 {α : Type} (L : List α) :
    L = L.take 8 ++ (L.drop 8).take 28351 ++ (L.drop 28359).take 27072 ++ L.drop 55431 := by
  have h1 : L.take 8 ++ L.drop 8 = L := List.take_append_drop 8 L
  have h2 : (L.drop 8).take 28351 ++ (L.drop 8).drop 28351 = L.drop 8 :=
    List.take_append_drop 28351 (L.drop 8)
  have hd1 : (L.drop 8).drop 28351 = L.drop 28359 := by rw [List.drop_drop]
  have h3 : (L.drop 28359).take 27072 ++ (L.drop 28359).drop 27072 = L.drop 28359 :=
    List.take_append_drop 27072 (L.drop 28359)
  have hd2 : (L.drop 28359).drop 27072 = L.drop 55431 := by rw [List.drop_drop]
  rw [hd1] at h2
  rw [hd2] at h3
  rw [List.append_assoc, List.append_assoc, h3, h2, h1]

/-- **Main Piece (2b) Coupling Theorem (`emitted_pack_matches_wAttemptFull_and_accepts`)**:
For any valid payment `(x, w, pub)` (`WalletHonest20 x w`), oracle `H`, prelude `runOf`, and
non-refused attempt `k : Fin 8` of `wAttemptFull` on `(slicerOfRun H runOf, msOfRun H runOf)`,
combined with an honest compact publication `modelPub` and emitted `one_tx::pack` (Piece 2c):
there is an explicit `CoinSlicer` (`slicerOfRun H runOf`, a function of `H` and the run) on which:
1. Emitted `one_tx::pack` returns `ok (.Ok packed)` with `packed.val.length = 55815`;
2. `wAttemptFull` returns `.accepted evs aud inp` with `packed.val.map codecByte = inp.stored`;
3. G32's verifier model accepts `inp` (`AspisRefine.CompleteV2.Accepts D H inp`). -/
theorem emitted_pack_matches_wAttemptFull_and_accepts
    {H_dig : Type} (d : aspis_core.digest.Digest32 H_dig)
    (hDigTotal : ∀ h parts, ∃ out, d.digest h parts = ok out)
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (D : LiteralByteProtocol.Decoder)
    (pubR : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H_dig)
    (x : R0P.Public AspisR1.SemanticPublicWire.M31) (w : AspisR1.SpendRelation.Wspend)
    (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : AspisR1.SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k : Fin 8)
    (hnotRef : ¬ attemptRefusedFull
      (slicerOfRun H runOf) (msOfRun H runOf) pub w coins H k.val)
    (modelPub : PVSim.Causal.Publication)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (hpub : HonestCompactPub modelPub nodeVal)
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f relation : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (query : alloc.vec.Vec aspis_core.field.QM31)
    (hvecs : verifier.candidate.one_tx.final_sumcheck_vectors d pubR
      (alloc.vec.Vec.deref (PTOP.R2L.S8.compactProofVecOfPublication modelPub)) hash =
      ok (.Ok (p, claim, rhs2, f, relation, query)))
    (hq_eq : p.queries.val.map UScalar.val = modelPub.queries)
    (hclaim_c : CanonWide claim) (hrhs2_c : CanonWide rhs2)
    (hq_len : query.val.length = 64)
    (hf_c : AllCanonWide f.val) (hrel_c : AllCanonWide relation.val) (hq_c : AllCanonQM31 query.val)
    (hAlign : ∀ (evs : List PVSim.Round23.Provenance.SEvent)
        (aud : CompleteV2.Attempt CompilationW15) (inp : AspisR1.OraclePortStoredExperimentC4.Input)
        (M0 M1 M2 : List Nat) (cert : alloc.vec.Vec U8),
      (eval H (wAttemptFull
        (slicerOfRun H runOf) (msOfRun H runOf) pub w coins k.val)).2 = .accepted evs aud inp →
      M0.Pairwise (· < ·) → M1.Pairwise (· < ·) → M2.Pairwise (· < ·) →
      (∀ q, q ∈ M0 ↔ ∃ u ∈ p.queries.val, q = u.val) →
      (∀ q, q ∈ M1 ↔ ∃ u ∈ p.queries.val, q = u.val) →
      (∀ q, q ∈ M2 ↔ ∃ u ∈ p.queries.val, q = u.val / 4) →
      cert.val.length = 384 →
      CoreAndStageDAlign modelPub nodeVal M0 M1 M2 cert inp) :
    ∃ (packed : alloc.vec.Vec U8)
      (evs : List PVSim.Round23.Provenance.SEvent)
      (aud : CompleteV2.Attempt CompilationW15)
      (inp : AspisR1.OraclePortStoredExperimentC4.Input),
      verifier.candidate.one_tx.pack d pubR
        (alloc.vec.Vec.deref (PTOP.R2L.S8.compactProofVecOfPublication modelPub)) hash = ok (.Ok packed) ∧
      packed.val.length = 55815 ∧
      (eval H (wAttemptFull
        (slicerOfRun H runOf) (msOfRun H runOf) pub w coins k.val)).2 = .accepted evs aud inp ∧
      packed.val.map AspisRefine.codecByte = inp.stored ∧
      Accepts D H inp := by
  obtain ⟨evs, aud, inp, hacc, hAccepts⟩ :=
    wAttemptFull_accepts_on_slicerOfRun D
      x w pub htag hpubW hw H runOf coins k hnotRef
  obtain ⟨packed, cert, M0, M1, M2, _, _, _, _, _, _, _, hpack_ok, hpack_len, hcert_len,
      hM0_pw, hM1_pw, hM2_pw, hM0_mem, hM1_mem, hM2_mem, hpack_eq, _⟩ :=
    emitted_one_tx_pack_of_honest_compact d hDigTotal hSort hDedup pubR hash
      modelPub nodeVal hpub p claim rhs2 f relation query hvecs hq_eq
      hclaim_c hrhs2_c hq_len hf_c hrel_c hq_c
  have hal := hAlign evs aud inp M0 M1 M2 cert hacc hM0_pw hM1_pw hM2_pw hM0_mem hM1_mem hM2_mem hcert_len
  refine ⟨packed, evs, aud, inp, hpack_ok, hpack_len, hacc, ?_, hAccepts⟩
  rw [hpack_eq]
  simp only [List.map_append, List.append_assoc]
  rw [one_tx_magic_eq_summedMagic, ← hal.wire_prefix_magic]
  have hslots_cat :
      (paddedTreeSlot 0 M0 (nodeVal 0)).map AspisRefine.codecByte ++
      ((paddedTreeSlot 1 M1 (nodeVal 1)).map AspisRefine.codecByte ++
       (paddedTreeSlot 2 M2 (nodeVal 2)).map AspisRefine.codecByte) =
      (inp.stored.drop 28359).take 27072 := by
    have := hal.merged_slots_eq
    simpa only [List.map_append, List.append_assoc] using this
  have hfo := hal.front_openings_eq
  have hc := hal.cert_eq
  rw [hfo, hc]
  have hreg : (paddedTreeSlot 0 M0 (nodeVal 0)).map AspisRefine.codecByte ++
      ((paddedTreeSlot 1 M1 (nodeVal 1)).map AspisRefine.codecByte ++
       ((paddedTreeSlot 2 M2 (nodeVal 2)).map AspisRefine.codecByte ++ inp.stored.drop 55431)) =
      (inp.stored.drop 28359).take 27072 ++ inp.stored.drop 55431 := by
    rw [← List.append_assoc, ← List.append_assoc, ← hslots_cat]
    simp only [List.append_assoc]
  rw [hreg]
  have hrec := list_reconstruct_4 inp.stored
  simpa only [List.append_assoc] using hrec.symm

#print axioms refusedMaskSampler_iff_material_maskExhausted
#print axioms refusedDSampler_iff_material_dExhausted
#print axioms slicerOfRun_of_material_accepted
#print axioms slicerOfRun_all_balanced
#print axioms one_tx_magic_eq_summedMagic
#print axioms wAttemptFull_accepts_on_slicerOfRun
#print axioms emitted_pack_matches_wAttemptFull_and_accepts

end CpTrace
end
