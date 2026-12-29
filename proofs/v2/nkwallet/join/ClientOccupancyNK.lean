import nkwallet.join.ClientCommonNK
import ClientOccupancy

noncomputable section
namespace V2.ClientProof.Construction.NK
open Aeneas Aeneas.Std AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)
open V2.ClientProof.NK V2.ClientProof.Construction
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

structure OccupancyNK (t : CTrace) (x : InputNK) : Prop where
  flag : read t.state 0 1017 = some x.pair_leaf.second_occupied
  selected : read t.state 1 1017 = some (if x.selected_second then 1#u32 else 0#u32)

theorem markNK (x : InputNK) (w : CTrace) (g : Good w) (bit : x.pair_leaf.second_occupied.val < P24) :
    ∃ u, write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      Good u ∧ OccupancyNK u x := by
  have sz : w.state.val.length = 24 := w.state.property
  have i : 0 < w.state.val.length := by omega
  have j : 1 < w.state.val.length := by omega
  have a := (g.1 _ (List.getElem_mem i)).1
  have b := (g.1 _ (List.getElem_mem j)).1
  obtain ⟨u, h, gu⟩ := occupied w _ x.selected_second g bit
  obtain ⟨v, e, _, u', v', ev, eu', ev'⟩ := V2.ClientProof.occupancy w x.pair_leaf.second_occupied x.selected_second _ _
    (List.getElem?_eq_getElem i) (List.getElem?_eq_getElem j) a b
  have eq := Result.ok_injective (e.symm.trans h)
  subst v
  refine ⟨u, h, gu, ?_, ?_⟩ <;>
    simp [read, ev, eu', ev', a, b]

theorem finalRowsNK (s : Snapshot) (hs : Live s) (x : InputNK) (t : CTrace) (d : Words)
    (g : Good t) (cd : DigestCanonical d) (o : OccupancyNK t x) :
    ∃ after u, build_late_append_24 t s d = .ok (.Ok after, u) ∧ Good u ∧ OccupancyNK u x := by
  obtain ⟨after, u, run, ⟨state, frame⟩, aux⟩ := Framed.late (before := t) s hs t d
    ⟨⟨g.1, fun _ _ _ => rfl⟩, g.2⟩ cd
  exact ⟨after, u, run, ⟨state, aux⟩, (frame 0 1017 (by decide)).trans o.flag,
    (frame 1 1017 (by decide)).trans o.selected⟩

#print axioms markNK
#print axioms finalRowsNK
end V2.ClientProof.Construction.NK
