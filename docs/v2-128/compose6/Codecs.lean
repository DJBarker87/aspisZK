import compose5.Registry
import compose6.PMaster
import compose6.PCheckpoint
import compose6.PRequest
import compose6.PTree0
import compose6.PTree1
import compose6.PRegistry
import compose6.PEntry
import compose6.LaneEncode
import compose6.VMaster
import compose6.VCheckpoint
import compose6.VRequest
import compose6.VTree0
import compose6.VTree1
import compose6.VRegistry
import compose6.VEntry

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std
open V2.Compose
open V2.Funds10.Sample V2.Refine.Iff.Fixture

private theorem arr_eq_of_val {T : Type} {n : Usize} {a b : Array T n} (h : a.val = b.val) : a = b :=
  (Array.eq_iff a b).mpr h

private theorem m_eq : data0 = Codec.m :=
  arr_eq_of_val (by simp only [data0, Array.from_val]; rfl)
private theorem ck_eq : data1 = Codec.ck :=
  arr_eq_of_val (by simp only [data1, Array.from_val]; rfl)
private theorem ln_eq : data2 = Codec.ln :=
  arr_eq_of_val (by simp only [data2, Array.from_val, List.append_assoc]; rfl)
private theorem reg_eq : data7 = Codec.reg :=
  arr_eq_of_val (by simp only [data7, Array.from_val]; rfl)
private theorem ent_eq : data8 = Codec.ent :=
  arr_eq_of_val (by simp only [data8, Array.from_val]; rfl)
private theorem ix_eq : request = Codec.ix := arr_eq_of_val rfl
private theorem ret_eq : response = Codec.ret := arr_eq_of_val rfl
private theorem pay_eq : payBytes = Codec.pay :=
  arr_eq_of_val (by simp only [payBytes, Array.from_val]; rfl)
private theorem after_eq : candidate = Codec.after :=
  arr_eq_of_val (by simp only [candidate, Array.from_val]; rfl)
private theorem newLane_eq : laneImage = Codec.newLane :=
  arr_eq_of_val (by simp only [laneImage, Array.from_val]; rfl)

private theorem frontier_eq {a b : Array (Array U32 10#usize) 20#usize}
    (h : ∀ i : Fin 20, a.val[i.val]'(by rw [a.property]; exact i.isLt) =
      b.val[i.val]'(by rw [b.property]; exact i.isLt)) : a = b := by
  apply arr_eq_of_val
  refine List.ext_getElem (by rw [a.property, b.property]) fun i h1 h2 => ?_
  exact h ⟨i, by rw [a.property] at h1; exact h1⟩

private theorem pMaster_eq : Codec.P.master = master := rfl
private theorem pCheckpoint_eq : Codec.P.checkpoint = checkpoint := rfl
private theorem pPayment_eq : Codec.P.payment = terminal.payment := rfl
private theorem pTerminal_eq : Codec.P.terminal = terminal := rfl

attribute [local semireducible] AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24

private theorem pFrontier0_eq :
    Codec.P.frontier0 = fixturePub.transition.live_snapshot.frontier := by
  apply frontier_eq
  intro i; fin_cases i <;> exact arr_eq_of_val rfl

private theorem pRoot0_eq :
    Codec.d3 = fixturePub.transition.live_snapshot.current_root :=
  arr_eq_of_val rfl

private theorem pFrontier1_eq :
    Codec.P.frontier1 = fixturePub.transition.candidate_afterstate.next_frontier := by
  apply frontier_eq
  intro i; fin_cases i <;> exact arr_eq_of_val rfl

private theorem pRoot1_eq : Codec.d24 = Pool.next_root :=
  arr_eq_of_val rfl

private theorem pRoot1V_eq :
    Codec.d24 = fixturePub.transition.candidate_afterstate.next_root :=
  arr_eq_of_val rfl

private theorem vFrontier0_eq :
    Codec.V.frontier0 = fixturePub.transition.live_snapshot.frontier :=
  pFrontier0_eq

private theorem vFrontier1_eq :
    Codec.V.frontier1 = fixturePub.transition.candidate_afterstate.next_frontier :=
  pFrontier1_eq

private theorem pLane0_eq : Codec.P.lane0 = lane := by
  unfold Codec.P.lane0 lane Codec.P.tree0
  dsimp only
  rw [pRoot0_eq, pFrontier0_eq]
  rfl

private theorem pLane1_eq : Codec.P.lane1 = updated := by
  unfold Codec.P.lane1 updated Codec.P.tree1 answer
  dsimp only
  rw [pRoot1_eq, pFrontier1_eq]
  rfl

private theorem pAnswer_eq :
    (⟨Codec.binding, Codec.P.candidate⟩ :
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24) = answer := by
  have hb : Codec.binding = Capture.binding :=
    arr_eq_of_val (by simp only [Capture.binding, Array.from_val]; rfl)
  unfold Codec.P.candidate Codec.P.tree1 answer
  dsimp only
  rw [hb, pRoot1_eq, pFrontier1_eq]

private theorem vMaster_eq : Codec.V.master = vMaster := rfl
private theorem vCheckpoint_eq : Codec.V.checkpoint = vCheckpoint := rfl
private theorem vTerminal_eq : Codec.V.terminal = req := rfl

private theorem vLane0_eq : Codec.V.lane0 = liveLane := by
  unfold Codec.V.lane0 liveLane Codec.V.tree0
  dsimp only
  rw [pRoot0_eq, vFrontier0_eq]
  rfl

private theorem vCandidate_eq : Codec.V.candidate = fixturePub.transition.candidate_afterstate := by
  unfold Codec.V.candidate Codec.V.tree1
  dsimp only
  rw [pRoot1V_eq, vFrontier1_eq]
  rfl

/-- All seven Pool-side codec equations proved directly from `AspisV2Pool/Funs.lean`
(`5b6689ea`) on the recorded PIN-5 withdrawal bytes. -/
theorem decodesProved : Decodes where
  zero := by
    change AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
      data0.to_slice = .ok (.Ok master)
    rw [m_eq, ← pMaster_eq]
    exact Codec.P.readMaster
  one := by
    change AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode
      data1.to_slice = .ok (.Ok checkpoint)
    rw [ck_eq, ← pCheckpoint_eq]
    exact Codec.P.checkpointOK
  two := by
    change AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode
      data2.to_slice = .ok (.Ok lane)
    rw [ln_eq, ← pLane0_eq]
    exact Codec.P.readLane
  requestOk := by
    rw [ix_eq, ← pTerminal_eq]
    exact Codec.P.readRequest
  returned := by
    rw [ret_eq, ← pAnswer_eq]
    exact Codec.P.readReturn
  pay := by
    rw [← pPayment_eq, pay_eq]
    exact Codec.P.writePayment
  next := by
    rw [← pLane1_eq, newLane_eq]
    exact Codec.P.writeLane

/-- All five Verifier-side codec equations proved directly from `AspisV2/Funs.lean`
(`323ccaad`) on the recorded PIN-5 withdrawal bytes. -/
theorem vRequestProved :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode request.to_slice =
      .ok (.Ok req) := by
  rw [ix_eq, ← vTerminal_eq]
  exact Codec.V.readRequest

theorem vMasterProved :
    AspisV2.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
      data0.to_slice = .ok (.Ok vMaster) := by
  rw [m_eq, ← vMaster_eq]
  exact Codec.V.readMaster

theorem vCheckpointProved :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode
      data1.to_slice = .ok (.Ok vCheckpoint) := by
  rw [ck_eq, ← vCheckpoint_eq]
  exact Codec.V.checkpointOK

theorem vLaneProved :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode
      data2.to_slice = .ok (.Ok liveLane) := by
  rw [ln_eq, ← vLane0_eq]
  exact Codec.V.readLane

theorem vAfterProved :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode
      candidate.to_slice = .ok (.Ok fixturePub.transition.candidate_afterstate) := by
  rw [after_eq, ← vCandidate_eq]
  exact Codec.V.readAfter

/-- Both registry and entry decoders on the real PIN-5 ELF-digest images (Pool and Verifier). -/
theorem pRegistryProved :
    AspisV2Pool.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2
      (contents 7) = .ok (.Ok Codec.P.registryRow) := by
  change AspisV2Pool.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2
    data7.to_slice = .ok (.Ok Codec.P.registryRow)
  rw [reg_eq]
  exact Codec.P.readRegistry

theorem pEntryProved :
    AspisV2Pool.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2
      (contents 8) = .ok (.Ok Codec.P.entryRow) := by
  change AspisV2Pool.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2
    data8.to_slice = .ok (.Ok Codec.P.entryRow)
  rw [ent_eq]
  exact Codec.P.readEntry

theorem vRegistryProved :
    AspisV2.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2
      data7.to_slice = .ok (.Ok Codec.V.registryRow) := by
  rw [reg_eq]
  exact Codec.V.readRegistry

theorem vEntryProved :
    AspisV2.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2
      data8.to_slice = .ok (.Ok Codec.V.entryRow) := by
  rw [ent_eq]
  exact Codec.V.readEntry

#print axioms decodesProved
#print axioms vRequestProved
#print axioms vMasterProved
#print axioms vCheckpointProved
#print axioms vLaneProved
#print axioms vAfterProved
#print axioms pRegistryProved
#print axioms pEntryProved
#print axioms vRegistryProved
#print axioms vEntryProved
end V2.Compose.Step3.Capture
