import CompilerRowBindEntry32b
import AspisHonestPublicWitnessW14
import G37PublicWire
import G37CompilerChecks
import G37Append
import G37Sponge

/-! G37 Part 6: Top-level 32-bit unconditional link from the emitted compiler return
`I3.CompileReturn32 payment compiled` and the minimal unemitted wallet boundary `WalletBuilt`
to G32's completeness premise `PublicWitnessW14.WalletHonest20 x w`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AspisRefine.G37
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisV8R15.ExactTowerBase
open AspisR1
open AspisRefine.Semantic AspisRefine.Semantic.BindPublicEmission

/-! ### Wallet-side source-refinement boundary (`aspis-wallet/src/spend.rs`) -/

/-- Source-refinement boundary for the unemitted wallet crate (`aspis-wallet/src/spend.rs`).
Each clause quotes the exact wallet check not enforced by the emitted trace compiler:
- `PrivateTransfer`: `spend.rs:38` `accepted_commitment(recipient_commitment)`
  (`notes.rs:50-52`: `commitment[7] != M31(0)`).
- `Withdrawal`: `spend.rs:65` `accepted_commitment(change_commitment)`
  (`notes.rs:50-52`: `commitment[7] != M31(0)`).
All other clauses of `WalletHonest20` (including `change_commitment[7] != 0` on transfers,
enforced by `two_outputs` at `pair_tree_profile.rs:220-222`, positive values, non-zero
pool/domain/destination, `nextPairIndex < 2^20`, `NonCarry`, and `SpendRelation.Rspend`)
are proved from `I3.CompileReturn32`. -/
def WalletBuilt (payment : I3.Payment32) : Prop :=
  match payment with
  | .PrivateTransfer p => (p.recipient_commitment[7]!).val ≠ 0
  | .Withdrawal p => (p.change_commitment[7]!).val ≠ 0

/-! ### Helper lemmas for canonical M31 values -/

private theorem absM31PA_ne_zero_of_val {x : U32} (hcan : x.val < 2147483647) (hne : x.val ≠ 0) :
    absM31PA x ≠ 0 := by
  intro hz
  unfold absM31PA at hz
  have hdvd : 2147483647 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 2147483647).mp hz
  obtain ⟨k, hk⟩ := hdvd
  cases k with
  | zero => simp at hk; exact hne hk
  | succ k => omega

private theorem canonM31_of_lt (d : Array aspis_core.field.M31 8#usize)
    (h : ∀ k < 8, (d[k]!).val < I2.pM25) :
    ∀ x ∈ d.val, CanonM31 x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have h8 : d.val.length = 8 := by simpa using d.property
  have hdk := h k (by omega)
  simpa [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, CanonM31, I2.pM25, AspisV8R15.ExactTowerBase.P] using hdk

private theorem lt_pM25_of_canonM31 (d : Array aspis_core.field.M31 8#usize)
    (h : ∀ x ∈ d.val, CanonM31 x) (k : Nat) (hk : k < 8) :
    (d[k]!).val < 2147483647 := by
  have h8 : d.val.length = 8 := by simpa using d.property
  have hmem : d[k]! ∈ d.val := by
    simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < d.val.length by omega), Option.getD_some]
    exact List.getElem_mem (by omega)
  exact h _ hmem

private theorem map_err_ok_inv {α ε₁ ε₂ F : Type}
    (inst : core.ops.function.FnOnce F ε₁ ε₂) (f : F) (r : core.result.Result α ε₁) (v : α)
    (h : core.result.Result.map_err inst r f = ok (.Ok v)) : r = .Ok v := by
  unfold core.result.Result.map_err at h
  rcases r with a | e
  · have := core.result.Result.Ok.inj (Result.ok_injective h); subst this; rfl
  · obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h; cases Result.ok_injective h

private theorem array8ToDigest_eq_absDigestPA (a : Array aspis_core.field.M31 8#usize) :
    (fun i : Fin 8 => absM31 (arrayAt a i)) = absDigestPA a := by
  funext i
  have h8 : a.val.length = 8 := by simpa using a.property
  have hi : i.val < a.val.length := by have := i.isLt; omega
  simp [arrayAt, absDigestPA, absM31PA, absM31, Array.getElem!_Nat_eq,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem array20ToFrontier_eq_absDigestPA (f : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (lvl : Fin 20) :
    (fun i : Fin 8 => absM31 (arrayAt (arrayAt f lvl) i)) = absDigestPA (f[lvl.val]!) := by
  have h20 : f.val.length = 20 := by simpa using f.property
  have hl : lvl.val < f.val.length := by have := lvl.isLt; omega
  have hfl : arrayAt f lvl = f[lvl.val]! := by
    simp [arrayAt, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rw [hfl]
  exact array8ToDigest_eq_absDigestPA (f[lvl.val]!)

/-! ### Unfolding `compile_forest_from_copies` for transfers and withdrawals -/

private theorem compile_forest_from_copies_transfer_facts
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (rec : PoolV1OutputNoteWitnessV1) (chg : PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (expected : Array aspis_core.field.M31 8#usize)
    (lane_anchor : Array aspis_core.field.M31 8#usize)
    (snapshot : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (hpub : pub.recipient_commitment = some expected)
    (h : compile_forest_from_copies input out_value (some rec) chg pub lane_anchor snapshot = ok (.Ok c)) :
    ∃ records sel_c op afterstate,
      CopyRecords.new input out_value (some rec) chg snapshot pub.asset = ok records ∧
      PoolV1PairLeafWitnessV1.selected_commitment input.pair.pair_leaf input.pair.selected_second = ok sel_c ∧
      input_leaf_r records.w records.p = ok sel_c ∧
      note_digest_r records.w records.p 26#usize = ok pub.nullifier ∧
      recip_dr records.w records.p = ok expected ∧
      change_dr records.w records.p = ok pub.change_commitment ∧
      (pub.change_commitment[7]!).val ≠ 0 ∧
      out_pair_r records.w records.p = ok op ∧
      late_append records snapshot op = ok (.Ok afterstate) ∧
      tree_cur_r records.w records.p 24#usize = ok pub.anchor ∧
      c.public_statement = { live_snapshot := snapshot, candidate_afterstate := afterstate } := by
  unfold compile_forest_from_copies at h
  obtain ⟨records, hrec_new, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sel_c, hsel, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b; swap; · cases Result.ok_injective h
  have hsel_eq : sel_c = a1 := array8_shared_ne_false_eq sel_c a1 hb
  unfold CopyRecords.input_leaf at ha1
  obtain ⟨il, hil, ha1d⟩ := I1.bind_returns _ _ _ ha1
  have hil_eq : il = sel_c := by rw [hsel_eq, ← I2.digest_eq27 il a1 ha1d]
  rw [hil_eq] at hil
  obtain ⟨a2, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
  obtain ⟨b1, _, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
  obtain ⟨a3, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2, _, h⟩ := I1.bind_returns _ _ _ h; cases b2; swap; · cases Result.ok_injective h
  obtain ⟨nul, hnul, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3, hb3, h⟩ := I1.bind_returns _ _ _ h; cases b3; swap; · cases Result.ok_injective h
  have hnul_eq : nul = pub.nullifier := array8_ne_false_eq nul pub.nullifier hb3
  unfold CopyRecords.nullifier at hnul
  obtain ⟨nul_r, hnul_r, hnul_d⟩ := I1.bind_returns _ _ _ hnul
  have hnul_r_eq : nul_r = pub.nullifier := by rw [← hnul_eq, ← I2.digest_eq27 nul_r nul hnul_d]
  rw [hnul_r_eq] at hnul_r
  obtain ⟨a4, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4, _, h⟩ := I1.bind_returns _ _ _ h; cases b4; swap; · cases Result.ok_injective h
  obtain ⟨chg_c, hchg_c, h⟩ := I1.bind_returns _ _ _ h
  unfold CopyRecords.change at hchg_c
  obtain ⟨chg_r, hchg_r, hchg_d⟩ := I1.bind_returns _ _ _ hchg_c
  have hchg_d_eq : chg_c = chg_r := I2.digest_eq27 chg_r chg_c hchg_d
  rw [hpub] at h
  obtain ⟨rec_c, hrec_c, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b5, hb5, h⟩ := I1.bind_returns _ _ _ h; cases b5; swap; · cases Result.ok_injective h
  have hrec_eq : rec_c = expected := array8_ne_false_eq rec_c expected hb5
  unfold CopyRecords.recipient at hrec_c
  obtain ⟨rec_r, hrec_r, hrec_d⟩ := I1.bind_returns _ _ _ hrec_c
  have hrec_r_eq : rec_r = expected := by rw [← hrec_eq, ← I2.digest_eq27 rec_r rec_c hrec_d]
  rw [hrec_r_eq] at hrec_r
  obtain ⟨b6, hb6, h⟩ := I1.bind_returns _ _ _ h; cases b6; swap; · cases Result.ok_injective h
  have hchg_eq : chg_c = pub.change_commitment := array8_ne_false_eq chg_c pub.change_commitment hb6
  have hchg_r_eq : chg_r = pub.change_commitment := by rw [← hchg_d_eq, hchg_eq]
  rw [hchg_r_eq] at hchg_r
  obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with v2 | e2
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
  have hr2_ok : r2 = .Ok v2 := map_err_ok_inv _ _ r2 v2 hr3
  rw [hr2_ok] at hr2
  have hchg7 : (pub.change_commitment[7]!).val ≠ 0 := by
    have htwo := I2.two_outputs_facts27 platformWord_holds rec_c chg_c v2 hr2
    rw [hchg_eq] at htwo
    exact htwo.2
  obtain ⟨op, hop, h⟩ := I1.bind_returns _ _ _ h
  unfold CopyRecords.output_pair at hop
  obtain ⟨op_r, hop_r, hop_d⟩ := I1.bind_returns _ _ _ hop
  have hop_eq : op = op_r := I2.digest_eq27 op_r op hop_d
  rw [← hop_eq] at hop_r
  obtain ⟨r4, hr4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf2, hcf2, h⟩ := I1.bind_returns _ _ _ h
  rcases r4 with afterstate | e4
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
  obtain ⟨noncanon, _, h⟩ := I1.bind_returns _ _ _ h; cases noncanon; swap; · cases Result.ok_injective h
  obtain ⟨anc, hanc, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b7, hb7, h⟩ := I1.bind_returns _ _ _ h; cases b7; swap; · cases Result.ok_injective h
  have hanc_eq : anc = pub.anchor := array8_ne_false_eq anc pub.anchor hb7
  unfold CopyRecords.path_digest at hanc
  obtain ⟨anc_r, hanc_r, hanc_d⟩ := I1.bind_returns _ _ _ hanc
  have hanc_r_eq : anc_r = pub.anchor := by rw [← hanc_eq, ← I2.digest_eq27 anc_r anc hanc_d]
  rw [hanc_r_eq] at hanc_r
  obtain ⟨o, _, h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none => cases Result.ok_injective h
  | some banks =>
    obtain ⟨r5, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf3, hcf3, h⟩ := I1.bind_returns _ _ _ h
    rcases r5 with ⟨⟩ | e5
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    have hc_eq := core.result.Result.Ok.inj (Result.ok_injective h)
    have hps : c.public_statement = { live_snapshot := snapshot, candidate_afterstate := afterstate } := by
      rw [← hc_eq]
    exact ⟨records, sel_c, op, afterstate, hrec_new, hsel, hil, hnul_r, hrec_r, hchg_r, hchg7,
      hop_r, hr4, hanc_r, hps⟩

private theorem compile_forest_from_copies_withdrawal_facts
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (chg : PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (lane_anchor : Array aspis_core.field.M31 8#usize)
    (snapshot : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (hpub : pub.recipient_commitment = none)
    (h : compile_forest_from_copies input out_value none chg pub lane_anchor snapshot = ok (.Ok c)) :
    ∃ records sel_c op afterstate,
      CopyRecords.new input out_value none chg snapshot pub.asset = ok records ∧
      PoolV1PairLeafWitnessV1.selected_commitment input.pair.pair_leaf input.pair.selected_second = ok sel_c ∧
      input_leaf_r records.w records.p = ok sel_c ∧
      note_digest_r records.w records.p 26#usize = ok pub.nullifier ∧
      change_dr records.w records.p = ok pub.change_commitment ∧
      out_pair_r records.w records.p = ok op ∧
      late_append records snapshot op = ok (.Ok afterstate) ∧
      tree_cur_r records.w records.p 24#usize = ok pub.anchor ∧
      c.public_statement = { live_snapshot := snapshot, candidate_afterstate := afterstate } := by
  unfold compile_forest_from_copies at h
  obtain ⟨records, hrec_new, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sel_c, hsel, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b; swap; · cases Result.ok_injective h
  have hsel_eq : sel_c = a1 := array8_shared_ne_false_eq sel_c a1 hb
  unfold CopyRecords.input_leaf at ha1
  obtain ⟨il, hil, ha1d⟩ := I1.bind_returns _ _ _ ha1
  have hil_eq : il = sel_c := by rw [hsel_eq, ← I2.digest_eq27 il a1 ha1d]
  rw [hil_eq] at hil
  obtain ⟨a2, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
  obtain ⟨b1, _, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
  obtain ⟨a3, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2, _, h⟩ := I1.bind_returns _ _ _ h; cases b2; swap; · cases Result.ok_injective h
  obtain ⟨nul, hnul, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3, hb3, h⟩ := I1.bind_returns _ _ _ h; cases b3; swap; · cases Result.ok_injective h
  have hnul_eq : nul = pub.nullifier := array8_ne_false_eq nul pub.nullifier hb3
  unfold CopyRecords.nullifier at hnul
  obtain ⟨nul_r, hnul_r, hnul_d⟩ := I1.bind_returns _ _ _ hnul
  have hnul_r_eq : nul_r = pub.nullifier := by rw [← hnul_eq, ← I2.digest_eq27 nul_r nul hnul_d]
  rw [hnul_r_eq] at hnul_r
  obtain ⟨a4, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4, _, h⟩ := I1.bind_returns _ _ _ h; cases b4; swap; · cases Result.ok_injective h
  obtain ⟨chg_c, hchg_c, h⟩ := I1.bind_returns _ _ _ h
  unfold CopyRecords.change at hchg_c
  obtain ⟨chg_r, hchg_r, hchg_d⟩ := I1.bind_returns _ _ _ hchg_c
  have hchg_d_eq : chg_c = chg_r := I2.digest_eq27 chg_r chg_c hchg_d
  rw [hpub] at h
  obtain ⟨b5, hb5, h⟩ := I1.bind_returns _ _ _ h; cases b5; swap; · cases Result.ok_injective h
  have hchg_eq : chg_c = pub.change_commitment := array8_ne_false_eq chg_c pub.change_commitment hb5
  have hchg_r_eq : chg_r = pub.change_commitment := by rw [← hchg_d_eq, hchg_eq]
  rw [hchg_r_eq] at hchg_r
  obtain ⟨r2, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with v2 | e2
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
  obtain ⟨op, hop, h⟩ := I1.bind_returns _ _ _ h
  unfold CopyRecords.output_pair at hop
  obtain ⟨op_r, hop_r, hop_d⟩ := I1.bind_returns _ _ _ hop
  have hop_eq : op = op_r := I2.digest_eq27 op_r op hop_d
  rw [← hop_eq] at hop_r
  obtain ⟨r4, hr4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf2, hcf2, h⟩ := I1.bind_returns _ _ _ h
  rcases r4 with afterstate | e4
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
  obtain ⟨noncanon, _, h⟩ := I1.bind_returns _ _ _ h; cases noncanon; swap; · cases Result.ok_injective h
  obtain ⟨anc, hanc, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b6, hb6, h⟩ := I1.bind_returns _ _ _ h; cases b6; swap; · cases Result.ok_injective h
  have hanc_eq : anc = pub.anchor := array8_ne_false_eq anc pub.anchor hb6
  unfold CopyRecords.path_digest at hanc
  obtain ⟨anc_r, hanc_r, hanc_d⟩ := I1.bind_returns _ _ _ hanc
  have hanc_r_eq : anc_r = pub.anchor := by rw [← hanc_eq, ← I2.digest_eq27 anc_r anc hanc_d]
  rw [hanc_r_eq] at hanc_r
  obtain ⟨o, _, h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none => cases Result.ok_injective h
  | some banks =>
    obtain ⟨r5, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf3, hcf3, h⟩ := I1.bind_returns _ _ _ h
    rcases r5 with ⟨⟩ | e5
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    have hc_eq := core.result.Result.Ok.inj (Result.ok_injective h)
    have hps : c.public_statement = { live_snapshot := snapshot, candidate_afterstate := afterstate } := by
      rw [← hc_eq]
    exact ⟨records, sel_c, op, afterstate, hrec_new, hsel, hil, hnul_r, hchg_r,
      hop_r, hr4, hanc_r, hps⟩

/-! ### Top-level G37 theorem (32-bit unconditional) -/

/-- G37: From a successful emitted compilation `I3.CompileReturn32 payment compiled` and the
unemitted wallet sentinel boundary `WalletBuilt payment` (the four pinned Aeneas stdlib
contracts `StdOptionEqU32`, `StdFeeAndThenTransfer22`, `StdFeeAndThenWithdrawal22`,
`StdArrayMapIdentityM31` are no longer premises: the pin-step emission no longer calls those
library functions on this path), `public_bytes` succeeds and parses to `(x, w)` satisfying G32's
completeness premise `PublicWitnessW14.WalletHonest20 x w`. 32-bit unconditional. -/
theorem compileReturn32_to_walletHonest20
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (hwallet : WalletBuilt payment) :
    ∃ out x w,
      r0.Public.public_bytes (I3.publicOf32 payment compiled) = ok (.Ok out) ∧
      SemanticPublicWire.parsePublic (out.val.map byteAbs) = some x ∧
      PublicWitnessW14.WalletHonest20 x w := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w_rust, ctx, s, hcompile⟩ := hcomp
    obtain ⟨hin0, hinlt, hrec0, hreclt, hchglt, hflt, hfee, hcons,
      hpool, hdom, hnul_can, hasset_can, hrec_can, hchg_can,
      hspend, hfw_can, lane_anchor, hcf⟩ :=
      compile_transfer_checks p w_rust ctx s compiled hcompile
    obtain ⟨records, sel_c, op, afterstate, hrec_new, hsel, hil, hnul_r, hrec_r, hchg_r, hchg7,
      hop_r, hlate, hanc_r, hps⟩ :=
      compile_forest_from_copies_transfer_facts w_rust.input w_rust.recipient.value
        w_rust.recipient w_rust.change _ p.recipient_commitment lane_anchor s compiled rfl hcf
    unfold CopyRecords.new at hrec_new
    obtain ⟨⟨rw_rec, rp_rec⟩, hrecs, hrec_mk⟩ := I1.bind_returns _ _ _ hrec_new
    have hrec_eq : ({ w := rw_rec, p := rp_rec } : CopyRecords) = records := Result.ok_injective hrec_mk
    subst hrec_eq
    obtain ⟨hwin, hwout, hwchg, hwsk, hwsalt, hwchgo, hwchgs, hwrec,
      hptr, hpass, hpnpi, hwb0, hws0, hwsibs⟩ :=
      records_facts w_rust.input w_rust.recipient.value (some w_rust.recipient) w_rust.change s p.asset_id
        rw_rec rp_rec hrecs
    obtain ⟨hwreco, hwrecs⟩ := hwrec w_rust.recipient rfl
    obtain ⟨hfc_can, hsc_can, hmb_can, hsr_can, hfr_can⟩ :=
      forest_witness_canonical_facts w_rust.input (some w_rust.recipient) w_rust.change s p.asset_id hfw_can
    have hsib7 : ∀ j < 24, ((rw_rec.sibs[j]!)[7]!).val < I2.pM25 := by
      intro j hj
      obtain ⟨h0, h20, h23⟩ := hwsibs j hj
      by_cases hj0 : j = 0
      · rw [h0 hj0]
        cases w_rust.input.pair.selected_second
        · exact hsc_can 7 (by omega)
        · exact hfc_can 7 (by omega)
      · by_cases hj20 : j ≤ 20
        · rw [h20 (by omega) hj20]; exact hmb_can (j - 1) (by omega) 7 (by omega)
        · rw [h23 (by omega) hj]; exact hsr_can (j - 21) (by omega) 7 (by omega)
    have ⟨hil_can, hil_abs⟩ := note_digest_r_input_abs rw_rec rp_rec sel_c hil
    have ⟨hanc_can, hanc_abs⟩ := tree_cur_r_abs rw_rec rp_rec sel_c hil (hil_can 7 (by omega)) hsib7
      24 24#usize rfl (by omega) p.anchor_root hanc_r
    have ⟨hop_can, hop_abs⟩ := out_pair_r_transfer_abs rw_rec rp_rec p.recipient_commitment
      p.change_commitment op hptr hrec_r hchg_r hop_r
    obtain ⟨hidx_lt, htrans_can, hlate_pub⟩ := late_append_facts { w := rw_rec, p := rp_rec } s op afterstate hfr_can hop_can hlate
    have hanc_canon : ∀ x ∈ p.anchor_root.val, CanonM31 x := canonM31_of_lt p.anchor_root hanc_can
    have hall_canon : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
        p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((((hx | hx) | rfl) | hx) | hx)
      · exact hanc_canon x hx
      · exact hnul_can x hx
      · exact hasset_can
      · exact hrec_can x hx
      · exact hchg_can x hx
    rw [← hps] at htrans_can
    obtain ⟨out, hout, hparse⟩ := public_bytes_transfer_parsePublic p compiled.public_statement
      hall_canon htrans_can hflt hfee
    let x := SemanticPublicWire.toPublic (transferWire (trTransferPublic p) (trLatePublic compiled.public_statement))
    let w : SpendRelation.Wspend := {
      inputValue := ⟨w_rust.input.pair.value.val, hinlt⟩
      outputValue := ⟨w_rust.recipient.value.val, hreclt⟩
      changeValue := ⟨w_rust.change.value.val, hchglt⟩
      sk := absDigestPA w_rust.input.pair.nullifier_key
      salt := absDigestPA w_rust.input.pair.salt
      path := pathOfRW rw_rec
      pair := absPairLeaf w_rust.input.pair.pair_leaf
      recipientOwner := absDigestPA w_rust.recipient.owner_key
      recipientSalt := absDigestPA w_rust.recipient.salt
      changeOwner := absDigestPA w_rust.change.owner_key
      changeSalt := absDigestPA w_rust.change.salt
    }
    -- Project fields of x
    have hx_var : x.variant = .privateTransfer := rfl
    have hx_anc : x.anchor = absDigestPA p.anchor_root :=
      array8ToDigest_eq_absDigestPA p.anchor_root
    have hx_nul : x.nullifier = absDigestPA p.nullifier :=
      array8ToDigest_eq_absDigestPA p.nullifier
    have hx_asset : x.assetId = absM31PA p.asset_id := rfl
    have hx_rec : x.recipient = some (absDigestPA p.recipient_commitment) :=
      congrArg some (array8ToDigest_eq_absDigestPA p.recipient_commitment)
    have hx_chg : x.change = absDigestPA p.change_commitment :=
      array8ToDigest_eq_absDigestPA p.change_commitment
    have hx_npi : x.nextPairIndex = s.next_pair_index.val := by
      simp [x, hps, SemanticPublicWire.toPublic, transferWire, trLatePublic, trLiveSnapshot, absIndex]
    have hx_sfr : ∀ lvl : Fin 20, x.snapshotFrontier lvl = absDigestPA (s.frontier[lvl.val]!) := by
      intro lvl
      have : x.snapshotFrontier lvl = fun i : Fin 8 => absM31 (arrayAt (arrayAt s.frontier lvl) i) := by
        simp [x, hps, SemanticPublicWire.toPublic, transferWire, trLatePublic, trLiveSnapshot, absFrontier]; rfl
      rw [this]; exact array20ToFrontier_eq_absDigestPA s.frontier lvl
    have hx_nr : x.nextRoot = absDigestPA afterstate.next_root := by
      have : x.nextRoot = fun i : Fin 8 => absM31 (arrayAt afterstate.next_root i) := by
        simp [x, hps, SemanticPublicWire.toPublic, transferWire, trLatePublic, trAfterstate]; rfl
      rw [this]; exact array8ToDigest_eq_absDigestPA afterstate.next_root
    have hx_nfr : ∀ lvl : Fin 20, x.nextFrontier lvl = absDigestPA (afterstate.next_frontier[lvl.val]!) := by
      intro lvl
      have : x.nextFrontier lvl = fun i : Fin 8 => absM31 (arrayAt (arrayAt afterstate.next_frontier lvl) i) := by
        simp [x, hps, SemanticPublicWire.toPublic, transferWire, trLatePublic, trAfterstate, absFrontier]; rfl
      rw [this]; exact array20ToFrontier_eq_absDigestPA afterstate.next_frontier lvl
    have ⟨hnoncarry, hnr_eq, hnf_eq⟩ := hlate_pub x hx_npi hx_sfr hx_nr hx_nfr
    have hpath0_bit : (w.path 0).1 = w_rust.input.pair.selected_second := by
      show (rw_rec.bits[0]! != 0#u32) = w_rust.input.pair.selected_second
      rw [hwb0]; cases w_rust.input.pair.selected_second <;> rfl
    have hpath0_sib : (w.path 0).2 = if (w.path 0).1 then w.pair.firstCommitment else w.pair.secondCommitment := by
      rw [hpath0_bit]
      show absDigestPA (rw_rec.sibs[0]!) = _
      rw [hws0]; cases w_rust.input.pair.selected_second <;> rfl
    have hsel_abs : w.pair.selectedCommitment (w.path 0).1 = absDigestPA sel_c := by
      rw [hpath0_bit]
      unfold PoolV1PairLeafWitnessV1.selected_commitment at hsel
      cases hss : w_rust.input.pair.selected_second
      · rw [hss, if_neg (by decide)] at hsel
        have := Result.ok_injective hsel; subst this; rfl
      · rw [hss, if_pos rfl] at hsel
        have := Result.ok_injective hsel; subst this; rfl
    have ⟨hp_valid, hp_spend⟩ := require_selected_spendable_facts _ _ hspend
    have hinput_comm : absDigestPA sel_c =
        R0P.noteCommitment (R0P.ownerKey w.sk) (w.inputValue.val : M31Exact) x.assetId w.salt := by
      rw [hil_abs, hwsk, hwin, hpass, hwsalt]; rfl
    have hrspend : SpendRelation.Rspend x w := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact transfer_canonical (trTransferPublic p) (trLatePublic compiled.public_statement) hflt hfee
      · refine ⟨hp_valid, by rw [hpath0_bit]; exact hp_spend, by rw [hsel_abs, hinput_comm],
          hpath0_sib, ?_, ?_⟩
        · rw [hx_nul, (note_digest_r_nullifier_abs rw_rec rp_rec p.nullifier hnul_r).2, hwsk, hwsalt]
        · rw [hx_anc, hanc_abs, hinput_comm]; rfl
      · exact hcons
      · rw [hx_chg, (change_dr_abs rw_rec rp_rec p.change_commitment hchg_r).2,
          hwchgo, hwchg, hpass, hwchgs]; rfl
      · show x.recipient = some (SpendRelation.recipientCommitment x w)
        rw [hx_rec, (recip_dr_abs rw_rec rp_rec p.recipient_commitment hrec_r).2,
          hwreco, hwout, hpass, hwrecs]; rfl
      · refine ⟨absDigestPA op, ?_, hnr_eq, hnf_eq⟩
        show x.recipient.map (fun r => R0P.nodeCompress r x.change) = some (absDigestPA op)
        rw [hx_rec, hx_chg, Option.map_some, hop_abs]
    refine ⟨out, x, w, hout, hparse, ?_, by rw [hx_npi]; exact hidx_lt⟩
    refine ⟨⟨⟨hrspend, hin0, fun _ => hrec0, ?_, ?_, hpool, hdom, fun d hd => by simp [x, SemanticPublicWire.toPublic, transferWire] at hd⟩,
      by rw [hx_npi]; omega⟩, hnoncarry⟩
    · intro r hr
      rw [hx_rec] at hr
      have hr' : r = absDigestPA p.recipient_commitment := (Option.some.inj hr).symm
      subst hr'
      exact absM31PA_ne_zero_of_val (lt_pM25_of_canonM31 p.recipient_commitment hrec_can 7 (by omega)) hwallet
    · rw [hx_chg]
      exact absM31PA_ne_zero_of_val (lt_pM25_of_canonM31 p.change_commitment hchg_can 7 (by omega)) hchg7
  | Withdrawal p =>
    obtain ⟨w_rust, ctx, s, hcompile⟩ := hcomp
    obtain ⟨hin0, hinlt, hamt0, hamtlt, hchglt, hflt, hfee, hcons,
      hpool, hdom, hdest, hnul_can, hasset_can, hchg_can,
      hspend, hfw_can, lane_anchor, hcf⟩ :=
      compile_withdrawal_checks p w_rust ctx s compiled hcompile
    obtain ⟨records, sel_c, op, afterstate, hrec_new, hsel, hil, hnul_r, hchg_r,
      hop_r, hlate, hanc_r, hps⟩ :=
      compile_forest_from_copies_withdrawal_facts w_rust.input p.amount
        w_rust.change _ lane_anchor s compiled rfl hcf
    unfold CopyRecords.new at hrec_new
    obtain ⟨⟨rw_rec, rp_rec⟩, hrecs, hrec_mk⟩ := I1.bind_returns _ _ _ hrec_new
    have hrec_eq : ({ w := rw_rec, p := rp_rec } : CopyRecords) = records := Result.ok_injective hrec_mk
    subst hrec_eq
    obtain ⟨hwin, hwout, hwchg, hwsk, hwsalt, hwchgo, hwchgs, _,
      hptr, hpass, hpnpi, hwb0, hws0, hwsibs⟩ :=
      records_facts w_rust.input p.amount none w_rust.change s p.asset_id rw_rec rp_rec hrecs
    obtain ⟨hfc_can, hsc_can, hmb_can, hsr_can, hfr_can⟩ :=
      forest_witness_canonical_facts w_rust.input none w_rust.change s p.asset_id hfw_can
    have hsib7 : ∀ j < 24, ((rw_rec.sibs[j]!)[7]!).val < I2.pM25 := by
      intro j hj
      obtain ⟨h0, h20, h23⟩ := hwsibs j hj
      by_cases hj0 : j = 0
      · rw [h0 hj0]
        cases w_rust.input.pair.selected_second
        · exact hsc_can 7 (by omega)
        · exact hfc_can 7 (by omega)
      · by_cases hj20 : j ≤ 20
        · rw [h20 (by omega) hj20]; exact hmb_can (j - 1) (by omega) 7 (by omega)
        · rw [h23 (by omega) hj]; exact hsr_can (j - 21) (by omega) 7 (by omega)
    have ⟨hil_can, hil_abs⟩ := note_digest_r_input_abs rw_rec rp_rec sel_c hil
    have ⟨hanc_can, hanc_abs⟩ := tree_cur_r_abs rw_rec rp_rec sel_c hil (hil_can 7 (by omega)) hsib7
      24 24#usize rfl (by omega) p.anchor_root hanc_r
    have ⟨hop_can, hop_abs⟩ := out_pair_r_withdrawal_abs rw_rec rp_rec p.change_commitment op hptr hchg_r hop_r
    obtain ⟨hidx_lt, htrans_can, hlate_pub⟩ := late_append_facts { w := rw_rec, p := rp_rec } s op afterstate hfr_can hop_can hlate
    have hanc_canon : ∀ x ∈ p.anchor_root.val, CanonM31 x := canonM31_of_lt p.anchor_root hanc_can
    have hamt_canon : CanonM31 p.amount := by
      show p.amount.val < AspisV8R15.ExactTowerBase.P
      change p.amount.val < 2147483647; omega
    have hall_canon : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
        p.change_commitment.val ++ [p.amount], CanonM31 x := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((((hx | hx) | rfl) | hx) | rfl)
      · exact hanc_canon x hx
      · exact hnul_can x hx
      · exact hasset_can
      · exact hchg_can x hx
      · exact hamt_canon
    have hamt_ne : absM31 p.amount ≠ 0 :=
      absM31PA_ne_zero_of_val (by omega) (by omega)
    rw [← hps] at htrans_can
    obtain ⟨out, hout, hparse⟩ := public_bytes_withdrawal_parsePublic p compiled.public_statement
      hall_canon htrans_can hamt_ne hflt hfee
    let x := SemanticPublicWire.toPublic (withdrawalWire (trWithdrawalPublic p) (trLatePublic compiled.public_statement))
    let w : SpendRelation.Wspend := {
      inputValue := ⟨w_rust.input.pair.value.val, hinlt⟩
      outputValue := ⟨p.amount.val, hamtlt⟩
      changeValue := ⟨w_rust.change.value.val, hchglt⟩
      sk := absDigestPA w_rust.input.pair.nullifier_key
      salt := absDigestPA w_rust.input.pair.salt
      path := pathOfRW rw_rec
      pair := absPairLeaf w_rust.input.pair.pair_leaf
      recipientOwner := fun _ => 0
      recipientSalt := fun _ => 0
      changeOwner := absDigestPA w_rust.change.owner_key
      changeSalt := absDigestPA w_rust.change.salt
    }
    have hx_anc : x.anchor = absDigestPA p.anchor_root :=
      array8ToDigest_eq_absDigestPA p.anchor_root
    have hx_nul : x.nullifier = absDigestPA p.nullifier :=
      array8ToDigest_eq_absDigestPA p.nullifier
    have hx_chg : x.change = absDigestPA p.change_commitment :=
      array8ToDigest_eq_absDigestPA p.change_commitment
    have hx_npi : x.nextPairIndex = s.next_pair_index.val := by
      simp [x, hps, SemanticPublicWire.toPublic, withdrawalWire, trLatePublic, trLiveSnapshot, absIndex]
    have hx_sfr : ∀ lvl : Fin 20, x.snapshotFrontier lvl = absDigestPA (s.frontier[lvl.val]!) := by
      intro lvl
      have : x.snapshotFrontier lvl = fun i : Fin 8 => absM31 (arrayAt (arrayAt s.frontier lvl) i) := by
        simp [x, hps, SemanticPublicWire.toPublic, withdrawalWire, trLatePublic, trLiveSnapshot, absFrontier]; rfl
      rw [this]; exact array20ToFrontier_eq_absDigestPA s.frontier lvl
    have hx_nr : x.nextRoot = absDigestPA afterstate.next_root := by
      have : x.nextRoot = fun i : Fin 8 => absM31 (arrayAt afterstate.next_root i) := by
        simp [x, hps, SemanticPublicWire.toPublic, withdrawalWire, trLatePublic, trAfterstate]; rfl
      rw [this]; exact array8ToDigest_eq_absDigestPA afterstate.next_root
    have hx_nfr : ∀ lvl : Fin 20, x.nextFrontier lvl = absDigestPA (afterstate.next_frontier[lvl.val]!) := by
      intro lvl
      have : x.nextFrontier lvl = fun i : Fin 8 => absM31 (arrayAt (arrayAt afterstate.next_frontier lvl) i) := by
        simp [x, hps, SemanticPublicWire.toPublic, withdrawalWire, trLatePublic, trAfterstate, absFrontier]; rfl
      rw [this]; exact array20ToFrontier_eq_absDigestPA afterstate.next_frontier lvl
    have ⟨hnoncarry, hnr_eq, hnf_eq⟩ := hlate_pub x hx_npi hx_sfr hx_nr hx_nfr
    have hpath0_bit : (w.path 0).1 = w_rust.input.pair.selected_second := by
      show (rw_rec.bits[0]! != 0#u32) = w_rust.input.pair.selected_second
      rw [hwb0]; cases w_rust.input.pair.selected_second <;> rfl
    have hpath0_sib : (w.path 0).2 = if (w.path 0).1 then w.pair.firstCommitment else w.pair.secondCommitment := by
      rw [hpath0_bit]
      show absDigestPA (rw_rec.sibs[0]!) = _
      rw [hws0]; cases w_rust.input.pair.selected_second <;> rfl
    have hsel_abs : w.pair.selectedCommitment (w.path 0).1 = absDigestPA sel_c := by
      rw [hpath0_bit]
      unfold PoolV1PairLeafWitnessV1.selected_commitment at hsel
      cases hss : w_rust.input.pair.selected_second
      · rw [hss, if_neg (by decide)] at hsel
        have := Result.ok_injective hsel; subst this; rfl
      · rw [hss, if_pos rfl] at hsel
        have := Result.ok_injective hsel; subst this; rfl
    have ⟨hp_valid, hp_spend⟩ := require_selected_spendable_facts _ _ hspend
    have hinput_comm : absDigestPA sel_c =
        R0P.noteCommitment (R0P.ownerKey w.sk) (w.inputValue.val : M31Exact) x.assetId w.salt := by
      rw [hil_abs, hwsk, hwin, hpass, hwsalt]; rfl
    have hrspend : SpendRelation.Rspend x w := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact withdrawal_canonical (trWithdrawalPublic p) (trLatePublic compiled.public_statement) hamt_ne hflt hfee
      · refine ⟨hp_valid, by rw [hpath0_bit]; exact hp_spend, by rw [hsel_abs, hinput_comm],
          hpath0_sib, ?_, ?_⟩
        · rw [hx_nul, (note_digest_r_nullifier_abs rw_rec rp_rec p.nullifier hnul_r).2, hwsk, hwsalt]
        · rw [hx_anc, hanc_abs, hinput_comm]; rfl
      · exact hcons
      · rw [hx_chg, (change_dr_abs rw_rec rp_rec p.change_commitment hchg_r).2,
          hwchgo, hwchg, hpass, hwchgs]; rfl
      · rfl
      · refine ⟨absDigestPA op, ?_, hnr_eq, hnf_eq⟩
        show some (R0P.nodeCompress x.change (fun _ => 0)) = some (absDigestPA op)
        rw [hx_chg, hop_abs]
    refine ⟨out, x, w, hout, hparse, ?_, by rw [hx_npi]; exact hidx_lt⟩
    refine ⟨⟨⟨hrspend, hin0, fun hv => by simp [x, SemanticPublicWire.toPublic, withdrawalWire] at hv,
      fun r hr => by simp [x, SemanticPublicWire.toPublic, withdrawalWire] at hr, ?_, hpool, hdom, ?_⟩,
      by rw [hx_npi]; omega⟩, hnoncarry⟩
    · rw [hx_chg]
      exact absM31PA_ne_zero_of_val (lt_pM25_of_canonM31 p.change_commitment hchg_can 7 (by omega)) hwallet
    · intro d hd
      have hd' : d = p.destination_token_account.val.map byteAbs := (Option.some.inj hd).symm
      subst hd'; exact hdest

#print axioms compileReturn32_to_walletHonest20

end AspisRefine.G37
