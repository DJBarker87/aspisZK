import R2LS8PublishCompact
import R2LS8PayloadsProof

/-!
# Stage 8 Final Assembly Helpers (`R2LS8FinalHelpers`)

Small pure value helpers used by `R2LS8FinalNonDeg`:
- `privateSalts_len_ge_and_at`: extracts `2 ^ 16 ≤ salts.val.length` and `∀ v < 2 ^ 16, salts.val[v]! = sourceState (d.salt v)` from `PrivateSaltsMatchesModel salts d`.
- `commitmentValuesMatch_transport`: transports `CommitmentValuesMatch c es1 t lanes` to `es2` when `leafData8` and `nodeData8` agree on tree `t`.
- `encodeE23_len_eq`, `bytes_state_len_eq`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Facts PTOP.R2L.Stages PTOP.R2L.S57

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Inhabited (Array U8 32#usize) := ⟨Array.repeat 32#usize 0#u8⟩

theorem encodeE23_len_eq {m : Nat} (f : Fin m → E5) :
    (PTOP.ComposeArithmetic23P.encodeE23 f).1.length = 32 * m := by
  have h := (PTOP.ComposeArithmetic23P.encodeE23 f).2
  simpa [Nat.mul_comm] using h

theorem bytes_state_len_eq (s : State) : (bytes s).length = 32 := by
  rw [← sourceState_bytes s, List.length_map]
  exact (sourceState s).property

theorem privateSalts_len_ge_and_at (platform : I1.PlatformWord64)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (h : PrivateSaltsMatchesModel salts d) :
    2 ^ 16 ≤ salts.val.length ∧
    ∀ v, v < 2 ^ 16 → salts.val[v]! = sourceState (d.salt v) := by
  have hlen : 2 ^ 16 ≤ salts.val.length := by
    set u := Usize.ofNatCore 65535 (lt_usize_pow_pub platform _ (by omega))
    have hu : u.val = 65535 := Usize.ofNatCore_val_eq _
    have hlast := h u (by rw [hu]; omega)
    by_contra hlt
    have hnone : salts.val[65535]? = none := List.getElem?_eq_none (by omega)
    unfold host_commitment.PrivateSalts.get alloc.vec.Vec.index at hlast
    dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref] at hlast
    unfold core.slice.index.Usize.index Slice.index_usize at hlast
    have hget : salts.slice[u]? = none := by
      change salts.val[u.val]? = none
      rw [hu]; exact hnone
    rw [hget] at hlast
    simp at hlast
  refine ⟨hlen, fun v hv => ?_⟩
  set vu := Usize.ofNatCore v (lt_usize_pow_pub platform _ (by omega))
  have hvu : vu.val = v := Usize.ofNatCore_val_eq _
  have h1 := h vu (by rw [hvu]; omega)
  have h2 : host_commitment.PrivateSalts.get salts vu = ok salts.val[v]! := by
    unfold host_commitment.PrivateSalts.get
    rw [vec_index_usize_pub salts vu (by omega), hvu]
  rw [hvu] at h1
  exact Result.ok_injective (h2.symm.trans h1)

theorem commitmentValuesMatch_transport (c : host_commitment.Commitment)
    (es1 es2 : List SEvent) (t : Tree) (lanes : List Usize)
    (hcv : CommitmentValuesMatch c es1 t lanes)
    (hleaf : ∀ idx, leafData8 es2 t idx = leafData8 es1 t idx)
    (hnode : ∀ d p, nodeData8 es2 t d p = nodeData8 es1 t d p) :
    CommitmentValuesMatch c es2 t lanes :=
  { hcv with
    fibre_payload_eq := fun v hv => by rw [hleaf v]; exact hcv.fibre_payload_eq v hv
    salts_eq := by
      obtain ⟨salts, hs_eq, hs_len, hs_at⟩ := hcv.salts_eq
      exact ⟨salts, hs_eq, hs_len, fun v hv => by rw [hleaf v]; exact hs_at v hv⟩
    tree_node_eq := fun d hd p hp => by rw [hnode d p]; exact hcv.tree_node_eq d hd p hp }

#print axioms privateSalts_len_ge_and_at
#print axioms commitmentValuesMatch_transport

end PTOP.R2L.S8
end
