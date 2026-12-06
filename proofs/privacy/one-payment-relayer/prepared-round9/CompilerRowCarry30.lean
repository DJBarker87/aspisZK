import CompilerRowCarryChain30
import CompilerRowTerminal28
import CompilerRowPoseidonStmtEmpty29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

open Classical in
/-- The writer's append chain as a function of the level (the value of `app_cur_r` where it returns). -/
def cuW30 (w : RW) (p : RP) (k : Nat) : Array aspis_core.field.M31 8#usize :=
  if h : ∃ x, app_cur_r w p (I3.digestShiftWord k) = ok x then Classical.choose h
  else Array.repeat 8#usize aspis_core.field.M31.ZERO

theorem cuW30_eq (w : RW) (p : RP) (k : Nat) x (hx : app_cur_r w p (I3.digestShiftWord k) = ok x) :
    cuW30 w p k = x := by
  have h : ∃ x, app_cur_r w p (I3.digestShiftWord k) = ok x := ⟨x, hx⟩
  unfold cuW30
  rw [dif_pos h]
  exact Result.ok_injective ((Classical.choose_spec h).symm.trans hx)

theorem app_cur_zero30 (w : RW) (p : RP) : app_cur_r w p (I3.digestShiftWord 0) = out_pair_r w p := by
  show app_cur_r w p 0#u32 = _
  rw [app_cur_r]
  simp

theorem shift_val30 (l : Nat) (hl : l ≤ 20) : (I3.digestShiftWord l).val = l := I3.digest_shift_word l hl

/-- The writer's carry chain, read against the statement-side parent hash: for every level below 20 whose bit of the
next pair index is set, `cuW30 (l + 1)` is the statement's parent of the snapshot's frontier word and `cuW30 l`. -/
theorem chain_step30 (platform : I1.PlatformWord64) w p (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (hN : p.next_pair_index = snapshot.next_pair_index)
    (hF : ∀ j, j < 20 → p.frontier[j]! = snapshot.frontier[j]!)
    (hex : ∀ k, k ≤ 20 → ∃ x, app_cur_r w p (I3.digestShiftWord k) = ok x) :
    ∀ l, l < 20 → I2.bit30 snapshot.next_pair_index.val l = 1 →
      format.pool_v1_tree_parent (snapshot.frontier[l]!) (cuW30 w p l) = ok (cuW30 w p (l + 1)) := by
  intro l hl hbit
  obtain ⟨xl, hxl⟩ := hex l (by omega)
  obtain ⟨xn, hxn⟩ := hex (l + 1) (by omega)
  have hset : ¬ (U64.wrapping_shr p.next_pair_index (I3.digestShiftWord l) &&& 1#u64 = 0#u64) := by
    rw [hN]
    intro e0
    have := congrArg UScalar.val e0
    rw [u64_bit_val30 _ _ (by rw [shift_val30 l (by omega)]; omega), shift_val30 l (by omega), hbit] at this
    exact absurd this (by decide)
  have step := app_cur_step30 platform w p l hl hset xl xn hxl hxn
  rw [hF l hl] at step
  have hR7 : (xl[7]!).val < pM25 := app_cur_canon30 platform w p _ xl hxl 7 (by decide)
  obtain ⟨D, hD, _⟩ := tree_parent_ok29 platform (snapshot.frontier[l]!) xl hR7
  have agree := writer_stmt_agree29 platform (snapshot.frontier[l]!) xl xn D hR7 step hD
  rw [cuW30_eq w p l xl hxl, cuW30_eq w p (l + 1) xn hxn, hD, agree]

end I2

namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1 pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- The carry binding, proved: the statement-side tree's `next_frontier[carry]` is the digest the writer computed at
level `carry` (block `33 + carry`, row 11).  Premises: the adopted rows `StdRangeInclusiveContains` and
`StdArrayMapIdentityM31`, platform; no `PairEmptyRootsLiteral28`. -/
theorem carry_agreement30 (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (platform : I1.PlatformWord64) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (sp : DigestPublic) (htr : sp.transition = c.public_statement) : CarryAgreement28 c sp := by
  obtain ⟨records, op, val, hr, hop, hla, hcand, hsnap⟩ := I2.compile_late30 input out rec chg pub anchor snapshot c h
  obtain ⟨stored, hstored, hs⟩ := I2.compile_storage input out rec chg pub anchor snapshot c h
  have same : stored = records := Result.ok_injective (hstored.symm.trans hr)
  subst same
  have hs' := hs
  obtain ⟨_, _, _, ⟨pt, _, _, _, _, hpt, _⟩, _⟩ := hs'
  obtain ⟨hN, hF, empty, hemp, hE⟩ := I2.records_new_walk28 _ _ _ _ _ _ _ hr
  obtain ⟨ar, har, hnr⟩ := I2.late_append_root27 _ _ _ _ hla
  unfold CopyRecords.append_root at har
  obtain ⟨cur20, h20, _⟩ := I1.bind_returns _ _ _ har
  have hex := I2.app_cur_exists30 platform stored.w stored.p cur20 h20
  unfold CopyRecords.output_pair at hop
  obtain ⟨a, ha, hop⟩ := I1.bind_returns _ _ _ hop
  have hopa : op = a := (I2.digest_eq27 mapRow a op hop)
  have hz0 : app_cur_r stored.w stored.p (I3.digestShiftWord 0) = ok a := by
    rw [I2.app_cur_zero30]; exact ha
  have hleaf : op = I2.cuW30 stored.w stored.p 0 := by
    rw [I2.cuW30_eq _ _ 0 a hz0, hopa]
  have hstep := I2.chain_step30 platform stored.w stored.p snapshot hN hF hex
  obtain ⟨empty', hemp', key⟩ := I2.late_append30 platform _ _ _ _ hla
  obtain ⟨t, hst, hfront⟩ := key (I2.cuW30 stored.w stored.p) hstep hleaf
  intro k hk hk20
  have hlive : sp.transition.live_snapshot = snapshot := by rw [htr]; exact hsnap
  have hcandsp : sp.transition.candidate_afterstate = val := by rw [htr]; exact hcand
  rw [hlive] at hk
  obtain ⟨t', hbac, hst'⟩ := I2.bounded_append_carry_ok30 platform snapshot.next_pair_index
  have hdw := digest_carry_word_eq _ _ hbac
  rw [hdw] at hk
  have hkt : t = k := by
    have := I2.stop_unique30 hst' hst
    omega
  subst hkt
  obtain ⟨xk, hxk⟩ := hex t (by omega)
  have hcell := I2.append_cell30 std platform c stored.w stored.p pt hs hpt t (by omega) xk hxk
  rw [hcandsp, hfront hk20, I2.cuW30_eq _ _ t xk hxk]
  have hrow : (33 + t) * 16 + 11 = 16 * (33 + t) + 11 := by omega
  rw [hrow]
  exact bankDigest_of_words27 c _ xk hcell

#print axioms carry_agreement30
end I3
