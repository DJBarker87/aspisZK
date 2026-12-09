import PlatformWord
import CpLinkComposedG36
import G37WalletLinkNamed
import AspisHonestNonVacuityW12
import AspisHonestConcreteFullCompleteG32
import AspisSemanticPublic

/-!
# G37b Compiled-Payment Bridge, Withdrawal Caveat Settlement, and Unified 32-Bit Composition (`CpLinkG37bBridge`)

Compiled on the unified 32-bit default root stack (`pv-w32i-default-pin3-20261206` +
`pv-w32d-pin3-20261206` + `codex-g37b-walletlink-named-20261207` + `codex-g37-walletlink-20261207` +
`codex-pv-cptransport-v2-20261206` + `codex-g36..g32` + `codex-fee-w16` + `replay-pin3-20261202`),
importing `CpLinkComposedG36`, `G37WalletLinkNamed`, and `AspisHonestConcreteFullCompleteG32`
together with ZERO duplicate `PlatformWord` object and ZERO 64-bit unfolding.

## What This File Proves

1. **Public Bytes → G32 `AspisRR.Public` (`parsePublic_length_le`, `publicOfBytes_of_parsePublic`)**:
   Whenever `SemanticPublicWire.parsePublic bs = some x`, `bs.length ≤ 1628`, so
   `75 + bs.length ≤ 131072 = AspisR1.SelectedTranscriptParams.L`, and
   `AspisRefine.Semantic.publicOfBytes bs = some pub` with `pub.pubBytes = bs` and `pub.tag = 2`.
   In particular, `out.val.map byteAbs` from `G37WalletLinkNamed` directly builds G32's
   `pub : AspisRR.Public` with `pub.pubBytes = out.val.map byteAbs`, `pub.tag = 2`,
   `parsePublic pub.pubBytes = some (pubOfTransfer / pubOfWithdrawal p compiled)`, and
   `WalletHonest20 (pubOf...) (absWitness...)`.

2. **Withdrawal Caveat Settled — PROVED EQUAL (`honestTrace_withdrawal_indep_recipient`,
   `honestTrace_withdrawal_blocks_27_29`, `emitted_records_withdrawal_recipient_zero`,
   `emitted_rust_writer_chain_withdrawal_zero_kind`)**:
   `G37WalletLinkNamed.absWitnessWithdrawal` sets `recipientOwner := fun _ => 0` and
   `recipientSalt := fun _ => 0`. We prove BOTH:
   - **G32 model trace (`honestTrace`)**: on every withdrawal (`x.variant = .withdrawal`),
     `honestTrace x w hw` is completely **independent** of `w.recipientOwner` and `w.recipientSalt`
     (definitional after projecting all other witness fields), AND on the recipient commitment
     blocks `b ∈ {27, 28, 29}` (rows `432..479`, columns `0..15`), `honestTrace x w hw` equals
     `HonestPoseidonTrace.states (fun _ => 0) (fun _ => 0)` on rows `1..11` and `0` on rows
     `0, 12..15`.
   - **Emitted Rust compiler (`pair_forest_copy_builder`)**: on every withdrawal (`rec = none`),
     `records` sets `rw.recipient_owner = ZERO8`, `rw.recipient_salt = ZERO8` (agreeing with
     `absWitnessWithdrawal`), and `rp.transfer = false`; and for `h ∈ {27, 28, 29}`,
     `zero_kind rp h = ok true` so `rust_writer_chain rw rp h` never reads `rw` at all and writes
     `write_block z z (perm z z)` for `z = Array.repeat 16#usize 0#u32`, matching G32's
     `honestTrace` on blocks `27..29`.

3. **G37b + G32 Completeness Bridge (`g37b_transfer_meets_g32_completeness`,
   `g37b_withdrawal_meets_g32_completeness`)**:
   Directly instantiates G32's `completeness_wallet_full` on the exact compiled payment's
   `public_bytes`, `(pubOfTransfer / pubOfWithdrawal p compiled)`, and
   `(absWitnessTransfer w_rust / absWitnessWithdrawal p w_rust)` with ZERO payment-input gap.

4. **G37b + G36 Unified Emitted-Prover Composition (`emitted_retrying_freshWallet_complete_g36_g37b_transfer`,
   `emitted_retrying_freshWallet_complete_g36_g37b_withdrawal`)**:
   Combines G37b's `WalletHonest20` + G32 `completeness_wallet_full` instantiation with
   `CpLinkComposedG36.emitted_retrying_freshWallet_complete_g36_of_rows` (`≤ 33/10000 < 4/1000`
   over 8 attempts on a fresh wallet, ZERO open algebraic guards, ZERO payment-input gap).

32-bit compliant: no `System.Platform.numBits = 64`, no unfolding of `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open AspisRefine.Semantic AspisRefine.Semantic.BindPublicEmission
open AspisRefine.G37
open AspisRefine.WalletW11 AspisRefine.TransitionW11 AspisRefine.CompleteV2
open AspisRefine.PublicWitnessW14
open AspisRefine.NonVacuityW12
open AspisRefine.HonestProviderW15
open AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Quick PTOP.QuickObligations
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open FieldInstance54

attribute [local instance high] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] R0P.poseidonPermutation R0P.poseidonTransition R0P.nodeCompress

/-! ## 1. `parsePublic` Byte Length Bound & G32 `AspisRR.Public` Construction -/

/-- Any byte sequence accepted by `SemanticPublicWire.parsePublic` has length `1596` or `1600`
(`≤ 1600` bytes, hence fits inside `AspisR1.SelectedTranscriptParams.L = 131072`). -/
theorem parsePublic_length_le (bs : List SemanticPublicWire.Byte)
    (x : R0P.Public SemanticPublicWire.M31)
    (h : SemanticPublicWire.parsePublic bs = some x) :
    bs.length ≤ 1600 := by
  unfold SemanticPublicWire.parsePublic at h
  by_cases hlen : bs.length ≠ 1596 ∧ bs.length ≠ 1600
  · rw [if_pos hlen] at h; cases h
  · omega

/-- Every byte sequence parsed by `SemanticPublicWire.parsePublic` yields a G32 `AspisRR.Public`
via `AspisRefine.Semantic.publicOfBytes` with `pub.pubBytes = bs` and `pub.tag = 2`. -/
theorem publicOfBytes_of_parsePublic (bs : Bytes)
    (x : R0P.Public SemanticPublicWire.M31)
    (h : SemanticPublicWire.parsePublic bs = some x) :
    ∃ pub : AspisRR.Public,
      AspisRefine.Semantic.publicOfBytes bs = some pub ∧
      pub.pubBytes = bs ∧ pub.tag = 2 := by
  have hlen : bs.length ≤ 1600 := parsePublic_length_le bs x h
  have hfit : 79 + bs.length ≤ AspisR1.SelectedTranscriptParams.L := by
    change 79 + bs.length ≤ 131072
    omega
  refine ⟨{ pubBytes := bs, initFits := hfit, tag := 2 }, ?_, rfl, rfl⟩
  simp [AspisRefine.Semantic.publicOfBytes, hfit]

/-! ## 2. Settling the Withdrawal Caveat (PROVED EQUAL on Both G32 and Emitted Rust Sides) -/

private theorem traceG_indep_recipient
    (d : AspisRefine.HonestSpend.Data) (f : AspisRefine.HonestSpend.Fee)
    (v : AspisRefine.HonestSpend.Values f)
    (path : Fin 24 → Bool × R0P.Digest AspisRefine.HonestSpend.M31)
    (pair : AspisPool.V7PairLeafOccupancy.PairLeaf AspisRefine.HonestSpend.M31)
    (index : Nat)
    (frontier nextOther : Fin 20 → R0P.Digest AspisRefine.HonestSpend.M31)
    (delivery : Fin 32 → Fin 256) (anchorSeq : Fin (2 ^ 64))
    (ro1 rs1 ro2 rs2 : R0P.Digest AspisRefine.HonestSpend.M31)
    (val1 : pair.Valid) (sp1 : pair.SelectedSlotIsSpendable (path 0).1)
    (sel1 : pair.selectedCommitment (path 0).1 = AspisRefine.HonestSpend.inputCommitmentF d f v)
    (sib1 : (path 0).2 = if (path 0).1 then pair.firstCommitment else pair.secondCommitment)
    (val2 : pair.Valid) (sp2 : pair.SelectedSlotIsSpendable (path 0).1)
    (sel2 : pair.selectedCommitment (path 0).1 = AspisRefine.HonestSpend.inputCommitmentF d f v)
    (sib2 : (path 0).2 = if (path 0).1 then pair.firstCommitment else pair.secondCommitment) :
    AspisRefine.HonestDigestPlacement.traceG
      ⟨d, f, v, path, pair, index, frontier, nextOther, delivery, anchorSeq, ro1, rs1, val1, sp1, sel1, sib1⟩ =
    AspisRefine.HonestDigestPlacement.traceG
      ⟨d, f, v, path, pair, index, frontier, nextOther, delivery, anchorSeq, ro2, rs2, val2, sp2, sel2, sib2⟩ :=
  rfl

/-- **G32 Withdrawal Trace Independence of `recipientOwner` and `recipientSalt`**:
On any withdrawal (`x.variant = .withdrawal`), G32's `honestTrace x w hw` does NOT depend on
`w.recipientOwner` or `w.recipientSalt` at all: changing those two fields arbitrarily leaves
every cell of `honestTrace` identically equal. -/
theorem honestTrace_withdrawal_indep_recipient
    (x : R0P.Public SemanticPublicWire.M31)
    (w1 w2 : SpendRelation.Wspend)
    (hv : x.variant = .withdrawal)
    (hw1 : AspisRefine.WalletW11.WalletHonest x w1)
    (hw2 : AspisRefine.WalletW11.WalletHonest x w2)
    (hin : w1.inputValue = w2.inputValue)
    (hout : w1.outputValue = w2.outputValue)
    (hchg : w1.changeValue = w2.changeValue)
    (hsk : w1.sk = w2.sk)
    (hsalt : w1.salt = w2.salt)
    (hpath : w1.path = w2.path)
    (hpair : w1.pair = w2.pair)
    (hco : w1.changeOwner = w2.changeOwner)
    (hcs : w1.changeSalt = w2.changeSalt) :
    honestTrace x w1 hw1 = honestTrace x w2 hw2 := by
  rcases w1 with ⟨iv1, ov1, cv1, sk1, sa1, pa1, pr1, ro1, rs1, co1, cs1⟩
  rcases w2 with ⟨iv2, ov2, cv2, sk2, sa2, pa2, pr2, ro2, rs2, co2, cs2⟩
  dsimp only at hin hout hchg hsk hsalt hpath hpair hco hcs
  subst hin hout hchg hsk hsalt hpath hpair hco hcs
  have ht1 : honestTrace x ⟨iv1, ov1, cv1, sk1, sa1, pa1, pr1, ro1, rs1, co1, cs1⟩ hw1 =
      AspisRefine.HonestDigestPlacement.traceG
        (AspisRefine.HonestSpend.ofSpend x ⟨iv1, ov1, cv1, sk1, sa1, pa1, pr1, ro1, rs1, co1, cs1⟩ hw1.1.1.1 hv) := by
    unfold honestTrace
    split
    · rfl
    · rename_i h; rw [hv] at h; cases h
  have ht2 : honestTrace x ⟨iv1, ov1, cv1, sk1, sa1, pa1, pr1, ro2, rs2, co1, cs1⟩ hw2 =
      AspisRefine.HonestDigestPlacement.traceG
        (AspisRefine.HonestSpend.ofSpend x ⟨iv1, ov1, cv1, sk1, sa1, pa1, pr1, ro2, rs2, co1, cs1⟩ hw2.1.1.1 hv) := by
    unfold honestTrace
    split
    · rfl
    · rename_i h; rw [hv] at h; cases h
  rw [ht1, ht2]
  exact traceG_indep_recipient _ _ _ _ _ _ _ _ _ _ ro1 rs1 ro2 rs2 _ _ _ _ _ _ _ _

private theorem membershipSeedG_zero_blocks_27_29
    (g : AspisRefine.HonestSpend.DataG)
    (b : Fin 57) (hb : b.val = 27 ∨ b.val = 28 ∨ b.val = 29)
    (r : Fin 16) (c : Fin 16) :
    AspisRefine.HonestDigestPlacement.membershipSeedG g (c.castAdd 13)
      (R0P.poseidonBlockRow b r) = 0 := by
  have hd : (16 * b.val + r.val) / 16 = b.val := by omega
  have hm : (16 * b.val + r.val) % 16 = r.val := by omega
  have hnotNode : ¬ R0P.ScheduleNode b.val := by
    unfold R0P.ScheduleNode; rcases hb with h | h | h <;> omega
  have hfull : R0P.ScheduleFull R0P.Variant.withdrawal b.val := by
    unfold R0P.ScheduleFull; rcases hb with h | h | h <;> simp [h]
  have htarg : R0P.scheduleTarget (K := AspisRefine.HonestDigestPlacement.K)
      R0P.Variant.withdrawal b.val c = 0 := by
    unfold R0P.scheduleTarget; rcases hb with h | h | h <;> simp [h]
  have habs : R0P.ScheduleAbsorbs R0P.Variant.withdrawal b.val c.val := by
    unfold R0P.ScheduleAbsorbs
    rcases hb with h | h | h
    · split_ifs <;> simp [h]
    · split_ifs <;> simp [h]
    · split_ifs <;> simp [h]
  have hrow_bounds : 432 ≤ 16 * b.val + r.val ∧ 16 * b.val + r.val ≤ 479 := by
    rcases hb with h | h | h <;> omega
  unfold AspisRefine.HonestDigestPlacement.membershipSeedG
  have hv_stmt : (AspisRefine.HonestSpend.statementG g).variant = R0P.Variant.withdrawal := rfl
  unfold AspisRefine.HonestScheduleTrace.seed
  simp only [R0P.poseidonBlockRow, Fin.val_castAdd, c.isLt, ↓reduceDIte, hd, hm, hv_stmt]
  split_ifs with hr0 hr12
  · exact htarg
  · rfl
  · unfold AspisRefine.HonestNodeTrace.seed
    simp only [hd, hnotNode, and_false, ↓reduceDIte]
    unfold AspisRefine.HonestPathTrace.fill
    have hlt57 : ¬ (57 ≤ b.val ∧ b.val < 63) := by omega
    simp only [hd, hlt57, ↓reduceIte]
    unfold AspisRefine.HonestLinkedTrace.innerG AspisRefine.HonestLinkedTrace.putPairG
    have hne1017 : 16 * b.val + r.val ≠ 1017 := by omega
    simp only [hne1017, ↓reduceIte]
    unfold AspisRefine.HonestValueTrace.putValuesOf
    have hne1014 : 16 * b.val + r.val ≠ 1014 := by omega
    have hne1015 : 16 * b.val + r.val ≠ 1015 := by omega
    have hne1018 : 16 * b.val + r.val ≠ 1018 := by omega
    have hne1008 : ¬ (16 * b.val + r.val = 1008 ∨ 16 * b.val + r.val = 1010 ∨ 16 * b.val + r.val = 1012) := by omega
    have hne1009 : ¬ (16 * b.val + r.val = 1009 ∨ 16 * b.val + r.val = 1011 ∨ 16 * b.val + r.val = 1013) := by omega
    have hne1020 : ¬ (16 * b.val + r.val = 1020 ∨ 16 * b.val + r.val = 1022 ∨ 16 * b.val + r.val = 1016) := by omega
    have hneAsset : ¬ (c.val = 1 ∧ (16 * b.val + r.val = 44 ∨ 16 * b.val + r.val = 508)) := by omega
    simp only [hne1014, hne1015, hne1018, hne1008, hne1009, hne1020, false_and, ↓reduceIte]
    split_ifs <;> simp [AspisRefine.HonestAssetTrace.seed, hneAsset]

/-- **G32 Withdrawal Trace on Blocks 27–29**:
On any withdrawal (`x.variant = .withdrawal`), blocks `b ∈ {27, 28, 29}` (rows `432..479`,
columns `0..15`) of `honestTrace x w hw` are the exact zero-input Poseidon2 blocks:
rows `1..11` equal `HonestPoseidonTrace.states (fun _ => 0) (fun _ => 0) r.val c`, and rows
`0, 12, 13, 14, 15` are identically `0`. -/
theorem honestTrace_withdrawal_blocks_27_29
    (x : R0P.Public SemanticPublicWire.M31)
    (w : SpendRelation.Wspend)
    (hv : x.variant = .withdrawal)
    (hw : AspisRefine.WalletW11.WalletHonest x w)
    (b : Fin 57) (hb : b.val = 27 ∨ b.val = 28 ∨ b.val = 29)
    (r : Fin 16) (c : Fin 16) :
    honestTrace x w hw (c.castAdd 13) (R0P.poseidonBlockRow b r) =
      if 1 ≤ r.val ∧ r.val ≤ 11 then
        AspisRefine.HonestPoseidonTrace.states (fun _ => 0) (fun _ => 0) r.val c
      else 0 := by
  have ht : honestTrace x w hw =
      AspisRefine.HonestDigestPlacement.traceG
        (AspisRefine.HonestSpend.ofSpend x w hw.1.1.1 hv) := by
    unfold honestTrace
    split
    · rfl
    · rename_i h; rw [hv] at h; cases h
  rw [ht]
  set g := AspisRefine.HonestSpend.ofSpend x w hw.1.1.1 hv
  have hsrc : AspisRefine.HonestDigestPlacement.sourcesG g b =
      ⟨AspisRefine.HonestDigestPlacement.membershipSeedG g, b⟩ := by
    unfold AspisRefine.HonestDigestPlacement.sourcesG
    rcases hb with h | h | h <;> simp [h]
  have hst := AspisRefine.HonestBlockPlacement.state_read
    (AspisRefine.HonestDigestPlacement.sourcesG g)
    (AspisRefine.HonestLinkedTrace.traceG g) b r
  have hcell : AspisRefine.HonestDigestPlacement.traceG g (c.castAdd 13) (R0P.poseidonBlockRow b r) =
      AspisRefine.HonestPoseidonTrace.fill (AspisRefine.HonestDigestPlacement.membershipSeedG g)
        (c.castAdd 13) (R0P.poseidonBlockRow b r) := by
    have hfun := congrFun hst c
    simpa [AspisRefine.HonestDigestPlacement.traceG, R0P.poseidonState, hsrc] using hfun
  rw [hcell]
  unfold AspisRefine.HonestPoseidonTrace.fill
  have hd : (16 * b.val + r.val) / 16 = b.val := by omega
  have hm : (16 * b.val + r.val) % 16 = r.val := by omega
  simp only [R0P.poseidonBlockRow, Fin.val_castAdd, c.isLt, ↓reduceDIte, hd, hm, b.isLt, true_and]
  split_ifs with hr
  · congr 1
    · funext l; exact membershipSeedG_zero_blocks_27_29 g b hb 0 l
    · funext l; exact membershipSeedG_zero_blocks_27_29 g b hb 12 l
  · exact membershipSeedG_zero_blocks_27_29 g b hb r c

/-- **Emitted Rust Compiler Withdrawal Records**:
When `pair_forest_copy_builder.records` is called on a withdrawal (`rec = none`), it sets
`rw.recipient_owner = ZERO8`, `rw.recipient_salt = ZERO8` (agreeing with
`G37WalletLinkNamed.absWitnessWithdrawal`), and `rp.transfer = false`. -/
theorem emitted_records_withdrawal_recipient_zero
    (input : PoolV1PairForestInputNoteWitnessV1) (out : U32)
    (chg : PoolV1OutputNoteWitnessV1)
    (snapshot : PoolV1PairLiveSnapshotV1) (asset : aspis_core.field.M31)
    (rw : RW) (rp : RP)
    (h : pair_forest_copy_builder.records input out none chg snapshot asset = ok (rw, rp)) :
    rw.recipient_owner = pair_forest_copy_builder.ZERO8 ∧
    rw.recipient_salt = pair_forest_copy_builder.ZERO8 ∧
    rp.transfer = false := by
  unfold pair_forest_copy_builder.records at h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o, ho, h⟩ := I1.bind_returns _ _ _ h
  have ho_none : o = none := by
    simp [core.option.Option.map] at ho
    exact ho.symm
  subst ho_none
  obtain ⟨a5, ha5, h⟩ := I1.bind_returns _ _ _ h
  have ha5_eq : a5 = pair_forest_copy_builder.ZERO8 := by
    simp [Aeneas.Std.lift, core.option.Option.unwrap_or] at ha5
    exact ha5.symm
  subst ha5_eq
  obtain ⟨o1, ho1, h⟩ := I1.bind_returns _ _ _ h
  have ho1_none : o1 = none := by
    simp [core.option.Option.map] at ho1
    exact ho1.symm
  subst ho1_none
  obtain ⟨a6, ha6, h⟩ := I1.bind_returns _ _ _ h
  have ha6_eq : a6 = pair_forest_copy_builder.ZERO8 := by
    simp [Aeneas.Std.lift, core.option.Option.unwrap_or] at ha6
    exact ha6.symm
  subst ha6_eq
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  have hpair := Result.ok_injective h
  have hrw : rw.recipient_owner = pair_forest_copy_builder.ZERO8 ∧
      rw.recipient_salt = pair_forest_copy_builder.ZERO8 := by
    have := congrArg Prod.fst hpair
    cases this
    exact ⟨rfl, rfl⟩
  have hrp : rp.transfer = false := by
    have := congrArg Prod.snd hpair
    cases this
    rfl
  exact ⟨hrw.1, hrw.2, hrp⟩

/-- **Emitted Rust Compiler Withdrawal Blocks 27–29 (`zero_kind`)**:
Whenever `rp.transfer = false` and `h.val ∈ {27, 28, 29}`, `rust_writer_chain rw rp h` takes the
`zero_kind` branch and computes `write_block z z (perm z z)` for `z = Array.repeat 16#usize 0#u32`,
completely independent of `rw` (in particular independent of `rw.recipient_owner` / `rw.recipient_salt`)
and matching `honestTrace_withdrawal_blocks_27_29`. -/
theorem emitted_rust_writer_chain_withdrawal_zero_kind
    (rw : RW) (rp : RP) (htr : rp.transfer = false)
    (h : Usize) (hh : h.val = 27 ∨ h.val = 28 ∨ h.val = 29) :
    pair_forest_copy_builder.rust_writer_chain rw rp h =
      (let z := Array.repeat 16#usize 0#u32
       do
         let a ← pair_forest_copy_builder.perm z z
         aspis_r0_block_writer_copies.write_block z z a) := by
  have hnk : pair_forest_copy_builder.node_kind h = ok false := by
    unfold pair_forest_copy_builder.node_kind
    have h1 : 4#usize ≤ h := by change 4 ≤ h.val; rcases hh with h27 | h28 | h29 <;> omega
    have h2 : ¬ (h ≤ 24#usize) := by change ¬ (h.val ≤ 24); rcases hh with h27 | h28 | h29 <;> omega
    have h3 : ¬ (33#usize ≤ h) := by change ¬ (33 ≤ h.val); rcases hh with h27 | h28 | h29 <;> omega
    simp [h1, h2, h3]
  have hzk : pair_forest_copy_builder.zero_kind rp h = ok true := by
    unfold pair_forest_copy_builder.zero_kind
    have h1 : 27#usize ≤ h := by change 27 ≤ h.val; rcases hh with h27 | h28 | h29 <;> omega
    have h2 : h ≤ 29#usize := by change h.val ≤ 29; rcases hh with h27 | h28 | h29 <;> omega
    simp [htr, h1, h2]
  unfold pair_forest_copy_builder.rust_writer_chain
  rw [hnk, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hzk, bind_ok]
  simp only [↓reduceIte]

/-! ## 3. Direct G37b → G32 `completeness_wallet_full` Bridge (Transfer & Withdrawal) -/

/-- **G37b Transfer → G32 `completeness_wallet_full`**:
For any compiled private transfer satisfying the single unemitted wallet sentinel check
`(p.recipient_commitment[7]!).val ≠ 0`, emitted `public_bytes` succeeds with `out`,
`publicOfBytes (out.val.map byteAbs) = some pub` gives the exact `AspisRR.Public` with
`pub.pubBytes = out.val.map byteAbs` and `pub.tag = 2`, `parsePublic pub.pubBytes = some (pubOfTransfer p compiled)`,
`WalletHonest20 (pubOfTransfer p compiled) (absWitnessTransfer w_rust)` holds, AND G32's
`completeness_wallet_full` accepts every non-refused run on `(pub, absWitnessTransfer w_rust)`. -/
theorem g37b_transfer_meets_g32_completeness
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → AspisRefine.CompleteV2.Attempt CompilationW15)
    (p : PoolV1PrivateTransferPublicV1)
    (w_rust : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w_rust ctx s = ok (.Ok compiled))
    (hwallet : (p.recipient_commitment[7]!).val ≠ 0) :
    ∃ (out : alloc.vec.Vec U8) (pub : AspisRR.Public),
      r0.Public.public_bytes (I3.publicOf32 (.PrivateTransfer p) compiled) = ok (.Ok out) ∧
      AspisRefine.Semantic.publicOfBytes (out.val.map byteAbs) = some pub ∧
      pub.pubBytes = out.val.map byteAbs ∧
      pub.tag = 2 ∧
      SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfTransfer p compiled) ∧
      WalletHonest20 (pubOfTransfer p compiled) (absWitnessTransfer w_rust) ∧
      ∀ (H : Bytes → State) (coins : Bytes),
        let run := (eval H
          (honestEventsFull slicer ms
            pub (absWitnessTransfer w_rust) coins)).2
        ¬ AspisRefine.CompleteV2.Failure refusingW17 (auditW15 decodeAttempt run) run.result →
        ∃ input, AspisRefine.CompleteV2.Prove_h
          (honestEventsFull slicer ms)
          (byteOutputFull slicer) pub (absWitnessTransfer w_rust) coins H = some input ∧
          AspisRefine.CompleteV2.Accepts D H input := by
  obtain ⟨out, hout, hparse, hwh⟩ :=
    compile_transfer_to_walletHonest20 p w_rust ctx s compiled h hwallet
  obtain ⟨pub, hpubOf, hbytes, htag⟩ :=
    publicOfBytes_of_parsePublic (out.val.map byteAbs) (pubOfTransfer p compiled) hparse
  have hparse_pub : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfTransfer p compiled) := by
    rw [hbytes]; exact hparse
  have hg32 := (completeness_wallet_full D slicer ms decodeAttempt).2
    (pubOfTransfer p compiled) (absWitnessTransfer w_rust) pub htag hparse_pub hwh
  exact ⟨out, pub, hout, hpubOf, hbytes, htag, hparse_pub, hwh, hg32⟩

/-- **G37b Withdrawal → G32 `completeness_wallet_full`**:
For any compiled withdrawal satisfying the single unemitted wallet sentinel check
`(p.change_commitment[7]!).val ≠ 0`, emitted `public_bytes` succeeds with `out`,
`publicOfBytes (out.val.map byteAbs) = some pub` gives the exact `AspisRR.Public` with
`pub.pubBytes = out.val.map byteAbs` and `pub.tag = 2`, `parsePublic pub.pubBytes = some (pubOfWithdrawal p compiled)`,
`WalletHonest20 (pubOfWithdrawal p compiled) (absWitnessWithdrawal p w_rust)` holds, AND G32's
`completeness_wallet_full` accepts every non-refused run on `(pub, absWitnessWithdrawal p w_rust)`. -/
theorem g37b_withdrawal_meets_g32_completeness
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → AspisRefine.CompleteV2.Attempt CompilationW15)
    (p : PoolV1WithdrawalPublicV1)
    (w_rust : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w_rust ctx s = ok (.Ok compiled))
    (hwallet : (p.change_commitment[7]!).val ≠ 0) :
    ∃ (out : alloc.vec.Vec U8) (pub : AspisRR.Public),
      r0.Public.public_bytes (I3.publicOf32 (.Withdrawal p) compiled) = ok (.Ok out) ∧
      AspisRefine.Semantic.publicOfBytes (out.val.map byteAbs) = some pub ∧
      pub.pubBytes = out.val.map byteAbs ∧
      pub.tag = 2 ∧
      SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfWithdrawal p compiled) ∧
      WalletHonest20 (pubOfWithdrawal p compiled) (absWitnessWithdrawal p w_rust) ∧
      ∀ (H : Bytes → State) (coins : Bytes),
        let run := (eval H
          (honestEventsFull slicer ms
            pub (absWitnessWithdrawal p w_rust) coins)).2
        ¬ AspisRefine.CompleteV2.Failure refusingW17 (auditW15 decodeAttempt run) run.result →
        ∃ input, AspisRefine.CompleteV2.Prove_h
          (honestEventsFull slicer ms)
          (byteOutputFull slicer) pub (absWitnessWithdrawal p w_rust) coins H = some input ∧
          AspisRefine.CompleteV2.Accepts D H input := by
  obtain ⟨out, hout, hparse, hwh⟩ :=
    compile_withdrawal_to_walletHonest20 p w_rust ctx s compiled h hwallet
  obtain ⟨pub, hpubOf, hbytes, htag⟩ :=
    publicOfBytes_of_parsePublic (out.val.map byteAbs) (pubOfWithdrawal p compiled) hparse
  have hparse_pub : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfWithdrawal p compiled) := by
    rw [hbytes]; exact hparse
  have hg32 := (completeness_wallet_full D slicer ms decodeAttempt).2
    (pubOfWithdrawal p compiled) (absWitnessWithdrawal p w_rust) pub htag hparse_pub hwh
  exact ⟨out, pub, hout, hpubOf, hbytes, htag, hparse_pub, hwh, hg32⟩

/-! ## 4. Unified 32-Bit Composition: G37b + G36 Emitted Prover + G32 Completeness -/

/-- **Unified 32-Bit Completeness Composition (Private Transfer, Fresh Wallet)**:
In one single collision-free 32-bit environment (`pv-w32d` + `pv-w32i-default` + `G32..G37b` +
`cptransport-v2`), for any compiled private transfer (`c.payment = .PrivateTransfer p`) meeting
the single unemitted wallet sentinel check `(p.recipient_commitment[7]!).val ≠ 0`:
1. G37b establishes `public_bytes = ok (.Ok out)`, `publicOfBytes (out.val.map byteAbs) = some pub`,
   `WalletHonest20 (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust)`, and G32's
   `completeness_wallet_full` accepts every non-refused run on `(pub, absWitnessTransfer w_rust)`;
2. G36 + transport + emitted-prover refusal link establish that the first call of a fresh wallet
   fails to publish only on `.exhausted`, with exact exhaustion probability
   `≤ eightAttemptG36Exact (7 * 3552902) ≤ 33/10000 < 4/1000` (ZERO open algebraic guards). -/
theorem emitted_retrying_freshWallet_complete_g36_g37b_transfer
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1PrivateTransferPublicV1)
    (w_rust : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .PrivateTransfer p)
    (hcompile : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (hwallet : (p.recipient_commitment[7]!).val ≠ 0)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (fallback : QM31 × QM31) (pc : PC50)
    (hPrecheck : publicPrecheck21 (attemptInput c pc) = true)
    (hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why)
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → AspisRefine.CompleteV2.Attempt CompilationW15) :
    (∃ (out : alloc.vec.Vec U8) (pub : AspisRR.Public),
      r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out) ∧
      AspisRefine.Semantic.publicOfBytes (out.val.map byteAbs) = some pub ∧
      pub.pubBytes = out.val.map byteAbs ∧
      pub.tag = 2 ∧
      SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfTransfer p c.compiled) ∧
      WalletHonest20 (pubOfTransfer p c.compiled) (absWitnessTransfer w_rust) ∧
      ∀ (H : Bytes → State) (coins : Bytes),
        let run := (eval H
          (honestEventsFull slicer ms
            pub (absWitnessTransfer w_rust) coins)).2
        ¬ AspisRefine.CompleteV2.Failure refusingW17 (auditW15 decodeAttempt run) run.result →
        ∃ input, AspisRefine.CompleteV2.Prove_h
          (honestEventsFull slicer ms)
          (byteOutputFull slicer) pub (absWitnessTransfer w_rust) coins H = some input ∧
          AspisRefine.CompleteV2.Accepts D H input) ∧
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  have returned : I3.CompileReturn32 c.payment c.compiled := by
    rw [hpay]; exact ⟨w_rust, ctx, s, hcompile⟩
  have hg37 := g37b_transfer_meets_g32_completeness
    D slicer ms decodeAttempt
    p w_rust ctx s c.compiled hcompile hwallet
  have hg36 := emitted_retrying_freshWallet_complete_g36_of_rows
    c st platform contents_exact reserve72
    hco htz hrange sortTotal sortAdopted dedupTotal
    dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec wrap32 wrap64 row32 row64
    hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg failure fallback
    pc hPrecheck hNoTerm
  refine ⟨?_, hg36.1, hg36.2.1, hg36.2.2⟩
  rw [hpay]
  exact hg37

/-- **Unified 32-Bit Completeness Composition (Withdrawal, Fresh Wallet)**:
Same unified 32-bit composition for any compiled withdrawal (`c.payment = .Withdrawal p`) meeting
the single unemitted wallet sentinel check `(p.change_commitment[7]!).val ≠ 0`. -/
theorem emitted_retrying_freshWallet_complete_g36_g37b_withdrawal
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (p : PoolV1WithdrawalPublicV1)
    (w_rust : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (hpay : c.payment = .Withdrawal p)
    (hcompile : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
    (hwallet : (p.change_commitment[7]!).val ≠ 0)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (fallback : QM31 × QM31) (pc : PC50)
    (hPrecheck : publicPrecheck21 (attemptInput c pc) = true)
    (hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why)
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → AspisRefine.CompleteV2.Attempt CompilationW15) :
    (∃ (out : alloc.vec.Vec U8) (pub : AspisRR.Public),
      r0.Public.public_bytes (I3.publicOf32 c.payment c.compiled) = ok (.Ok out) ∧
      AspisRefine.Semantic.publicOfBytes (out.val.map byteAbs) = some pub ∧
      pub.pubBytes = out.val.map byteAbs ∧
      pub.tag = 2 ∧
      SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfWithdrawal p c.compiled) ∧
      WalletHonest20 (pubOfWithdrawal p c.compiled) (absWitnessWithdrawal p w_rust) ∧
      ∀ (H : Bytes → State) (coins : Bytes),
        let run := (eval H
          (honestEventsFull slicer ms
            pub (absWitnessWithdrawal p w_rust) coins)).2
        ¬ AspisRefine.CompleteV2.Failure refusingW17 (auditW15 decodeAttempt run) run.result →
        ∃ input, AspisRefine.CompleteV2.Prove_h
          (honestEventsFull slicer ms)
          (byteOutputFull slicer) pub (absWitnessWithdrawal p w_rust) coins H = some input ∧
          AspisRefine.CompleteV2.Accepts D H input) ∧
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  have returned : I3.CompileReturn32 c.payment c.compiled := by
    rw [hpay]; exact ⟨w_rust, ctx, s, hcompile⟩
  have hg37 := g37b_withdrawal_meets_g32_completeness
    D slicer ms decodeAttempt
    p w_rust ctx s c.compiled hcompile hwallet
  have hg36 := emitted_retrying_freshWallet_complete_g36_of_rows
    c st platform contents_exact reserve72
    hco htz hrange sortTotal sortAdopted dedupTotal
    dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec wrap32 wrap64 row32 row64
    hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg failure fallback
    pc hPrecheck hNoTerm
  refine ⟨?_, hg36.1, hg36.2.1, hg36.2.2⟩
  rw [hpay]
  exact hg37

#print axioms parsePublic_length_le
#print axioms publicOfBytes_of_parsePublic
#print axioms honestTrace_withdrawal_indep_recipient
#print axioms honestTrace_withdrawal_blocks_27_29
#print axioms emitted_records_withdrawal_recipient_zero
#print axioms emitted_rust_writer_chain_withdrawal_zero_kind
#print axioms g37b_transfer_meets_g32_completeness
#print axioms g37b_withdrawal_meets_g32_completeness
#print axioms emitted_retrying_freshWallet_complete_g36_g37b_transfer
#print axioms emitted_retrying_freshWallet_complete_g36_g37b_withdrawal

end CpLink
end
