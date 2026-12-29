import nkwallet.join.Prefix15NK
import nkwallet.join.Bytes15NK

noncomputable section
namespace V2.Coupling.NK.Fifteen
open Aeneas Aeneas.Std AspisV2Prover alloc.vec f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange ProverRefine2 ProverRefine4.NK Thirteen Fourteen
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option autoImplicit false

private theorem extended (a : Vec U8) (s : Slice U8) (b : Vec U8)
    (run : Vec.extend_from_slice core.clone.CloneU8 a s = .ok b) :
    b.val.length = a.val.length + s.val.length := by
  unfold Vec.extend_from_slice at run
  split at run
  · obtain ⟨v,_,e⟩ := V2.Prover8.Term.NK.bind_result run
    rw [← Result.ok_injective e,Vec.from_val,List.length_append,v.property]
  · simp at run

private theorem resized (a : Vec U8) (n : Usize) (b : Vec U8)
    (run : Vec.resize core.clone.CloneU8 a n 0#u8 = .ok b) :
    b.val.length = n.val := by
  obtain ⟨v,h,e⟩ := spec_elim_hr (Vec.resize_spec core.clone.CloneU8 a n 0#u8 rfl)
  rw [run] at h
  cases Result.ok_injective h
  simp [e]

-- A wrap would leave fewer bytes than the width of this single slot.
theorem previous {a x b : Vec U8} {k : Usize} (small : k.val ≤ 1024)
    (run : AspisV2ProverPin8.f5w24_prover.append_paths.append_slot a x k = .ok (.Ok (),b))
    (wide : 32 * k.val ≤ b.val.length) :
    x.val.length ≤ 32 * k.val ∧ b.val.length = a.val.length + 32 * k.val := by
  let w := Usize.wrapping_mul k 32#usize
  have width : w.val = 32*k.val := by
    rw [usize_mul_wrap_eq k 32#usize (by change k.val * 32 ≤ _; omega)]
    exact Nat.mul_comm _ _
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.append_slot at run
  rw [bind_lift] at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run
  rename_i lt
  change ¬ x.val.length > w.val at lt
  refine ⟨by omega,?_⟩
  obtain ⟨p,h,t⟩ := V2.Prover8.Term.NK.bind_result run
  have size := extended _ _ _ h
  rw [vec_deref_val_w] at size
  rw [bind_lift,bind_lift] at t
  obtain ⟨v,hv,last⟩ := V2.Prover8.Term.NK.bind_result t
  cases Result.ok_injective last
  have out := resized _ _ _ hv
  let m := UScalar.size .Usize
  have old : a.val.length < m := by
    unfold m
    rw [UScalar.size_def]
    exact (Vec.len a).hBounds
  have sub : (Usize.wrapping_sub w (Vec.len x)).val = w.val - x.val.length := by
    rw [Usize.wrapping_sub_val_eq]
    have bound : w.val < m := by unfold m; rw [UScalar.size_def]; exact w.hBounds
    change (w.val + (m - x.val.length)) % m = _
    rw [show w.val + (m - x.val.length) = (w.val - x.val.length) + m by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [Usize.wrapping_add_val_eq,sub] at out
  change b.val.length = (p.val.length + (w.val - x.val.length)) % m at out
  rw [show p.val.length + (w.val - x.val.length) = a.val.length + 32*k.val by omega] at out
  by_cases hlt : a.val.length + 32*k.val < m
  · rwa [Nat.mod_eq_of_lt hlt] at out
  · have bound : 32*k.val < m := by rw [← width]; unfold m; rw [UScalar.size_def]; exact w.hBounds
    rw [show a.val.length + 32*k.val = (a.val.length + 32*k.val - m) + m by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at out
    omega

private theorem branch (x : Unit) : core.result.Result.Insts.CoreOpsTry.branch
    (core.result.Result.Ok (E := verifier.Error) x) = .ok (.Continue x) := by rfl

theorem reverseSlots {b x y z buf : Vec U8} {r r' : Array Usize 4#usize}
    (run : AspisV2ProverPin8.slots15 b x y z r = .ok (.Ok (buf,r'))) (n : buf.val.length = 64472) :
    b.val.length = 32440 ∧ fit x y z ∧ r = r' ∧ ProverRefine2.bytes buf.val = frame b x y z := by
  have first : Array.index_usize AspisV2ProverPin8.f5w24_format.SLOT_NODES 0#usize = .ok 347#usize := by
    unfold AspisV2ProverPin8.f5w24_format.SLOT_NODES; rfl
  have second : Array.index_usize AspisV2ProverPin8.f5w24_format.SLOT_NODES 1#usize = .ok 347#usize := by
    unfold AspisV2ProverPin8.f5w24_format.SLOT_NODES; rfl
  have third : Array.index_usize AspisV2ProverPin8.f5w24_format.SLOT_NODES 2#usize = .ok 307#usize := by
    unfold AspisV2ProverPin8.f5w24_format.SLOT_NODES; rfl
  have stored := run
  unfold AspisV2ProverPin8.slots15 at run
  rw [first,bind_ok] at run
  obtain ⟨⟨r,b1⟩,hx,more⟩ := V2.Prover8.Term.NK.bind_result run
  clear more
  rw [hx,prod_bind_ok] at run
  cases r
  case Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  rw [branch,bind_ok] at run
  rw [second,bind_ok] at run
  obtain ⟨⟨r,b2⟩,hy,more⟩ := V2.Prover8.Term.NK.bind_result run
  clear more
  rw [hy,prod_bind_ok] at run
  cases r
  case Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  rw [branch,bind_ok] at run
  rw [third,bind_ok] at run
  obtain ⟨⟨r,b3⟩,hz,more⟩ := V2.Prover8.Term.NK.bind_result run
  clear more
  rw [hz,prod_bind_ok] at run
  cases r
  case Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  rw [branch,bind_ok] at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective run))
  obtain ⟨fz,lz⟩ := previous (by decide) hz (by rw [n]; decide)
  change b3.val.length = b2.val.length + 9824 at lz
  obtain ⟨fy,ly⟩ := previous (by decide) hy (by change 11104 ≤ _; omega)
  change b2.val.length = b1.val.length + 11104 at ly
  obtain ⟨fx,lx⟩ := previous (by decide) hx (by change 11104 ≤ _; omega)
  change b1.val.length = b.val.length + 11104 at lx
  have len : b.val.length = 32440 := by omega
  have fits : fit x y z := ⟨fx,fy,fz⟩
  obtain ⟨_,eq,_,bytes⟩ := (slots b x y z r len).1 fits
  rw [stored] at eq
  cases Result.ok_injective eq
  exact ⟨len,fits,rfl,bytes⟩
#print axioms previous
#print axioms reverseSlots
end V2.Coupling.NK.Fifteen
