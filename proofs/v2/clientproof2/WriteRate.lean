import WriteBlock
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.poseidon24
open V2.Funds.BoundedCollision
open Perm (StateCanonical state24OfArray digest24OfArray DigestCanonical digestOfState24)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open V2.ClientProof.Interval (inc number)

def paddedRate (s : Slice U32) (off n : Nat) (a : Rate) :=
  ∀ j : Nat, j < 14 → wordAt a.val j = if j < n then wordAt s.val (off+j) else 0

theorem fill (s : Slice U32) (off stop : Usize) (clean : Clean s.val)
    (a : off.val ≤ stop.val) (b : stop.val ≤ s.val.length)
    (c : stop.val ≤ 24) (d : stop.val ≤ off.val + 14) :
    ∃ rate, write_sponge_state_24_loop0_loop0 s off stop
      (Array.repeat 14#usize aspis_core.field.M31.ZERO) 0#usize = .ok rate ∧
      Clean rate.val ∧ paddedRate s off.val (stop.val-off.val) rate := by
  let inv := fun n (p : Rate × Usize) => off.val + p.2.val + n = stop.val ∧
    Clean p.1.val ∧ paddedRate s off.val p.2.val p.1
  unfold write_sponge_state_24_loop0_loop0
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ (stop.val-off.val) _ ?_
  · rintro n ⟨u,i⟩ ⟨e,cu,eu⟩
    dsimp only at e cu eu
    have hadd := smallAdd (a := off) (b := i) (by omega)
    have lt : Usize.wrapping_add off i < stop := by change _ < stop.val; omega
    have ii : off.val+i.val < s.val.length := by omega
    let x := s.val[off.val+i.val]
    have read : Slice.index_usize s (Usize.wrapping_add off i) = .ok x := by
      unfold Slice.index_usize
      simp [hadd,ii,x]
    have hi : i.val < u.val.length := by rw [u.property]; change i.val < 14; omega
    have upd : ∃ t, Array.update u i x = .ok t ∧ t.val = u.val.set i.val x := by
      simp [Array.update,List.getElem?_eq_getElem hi,Array.from_val]
    obtain ⟨t,ht,et⟩ := upd
    have next := number i 14#usize (by change i.val < 14; omega)
    refine ⟨(t,inc i),?_,by dsimp only; omega,?_,?_⟩
    · simp only [write_sponge_state_24_loop0_loop0.body,lift,bind_ok,lt,ite_true,read,ht,inc]
    · dsimp only
      rw [et]
      intro y hy
      rcases List.mem_or_eq_of_mem_set hy with h|h
      · exact cu _ h
      rw [h]; exact clean x (List.getElem_mem ii)
    dsimp only
    rw [next]
    intro j hj
    have mem : j < u.val.length := by rw [u.property]; exact hj
    specialize eu j hj
    unfold wordAt at eu ⊢
    rw [et,List.getElem?_eq_getElem (by rw [List.length_set]; exact mem),List.getElem_set]
    rw [List.getElem?_eq_getElem mem] at eu
    by_cases eq : j = i.val
    · simp only [eq,ite_true,Nat.lt_succ_self,List.getElem?_eq_getElem ii,x]
    simp only [Ne.symm eq,ite_false,show j < i.val+1 ↔ j < i.val by omega]
    exact eu
  · rintro ⟨u,i⟩ ⟨e,cu,eu⟩
    dsimp only at e eu
    have hadd := smallAdd (a := off) (b := i) (by omega)
    have lt : ¬Usize.wrapping_add off i < stop := Nat.not_lt.mpr (by omega)
    exact ⟨u,by simp only [write_sponge_state_24_loop0_loop0.body,lift,bind_ok,lt,ite_false],
      cu,by rw [show stop.val-off.val = i.val by omega]; exact eu⟩
  refine ⟨by dsimp only; change off.val+0+(stop.val-off.val) = stop.val; omega,
    by simp [Clean,Array.repeat,Array.from_val,aspis_core.field.M31.ZERO,P24],?_⟩
  intro j hj
  simp only [wordAt,Array.repeat,Array.from_val,aspis_core.field.M31.ZERO,UScalar.ofNatCore_val_eq,
    List.getElem?_eq_getElem (by simpa using hj : j < (List.replicate 14 (0#u32)).length),List.getElem_replicate,
    Option.getD_some,Nat.cast_zero,Nat.not_lt_zero,ite_false]
end V2.ClientProof.Matrix
