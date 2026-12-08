import R2LAttemptCCoverageClaimLoop

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def coverageClaimBase (lane : Nat) : Nat :=
  1084+16*(if lane<26 then lane-16 else lane-17)

def coverageClaimOffset (lane : Usize) : Usize :=
  Usize.wrapping_add 1084#usize (Usize.wrapping_mul 16#usize
    (if lane<26#usize then Usize.wrapping_sub lane 16#usize else Usize.wrapping_sub lane 17#usize))

theorem coverage_claim_offset (platform : PlatformWord64) (lane : Usize)
    (lo : 16≤lane.val) (hi : lane.val≤28) :
    (coverageClaimOffset lane).val=coverageClaimBase lane.val ∧
      (coverageClaimOffset lane).val+15<1344 := by
  let delta := if lane<26#usize then Usize.wrapping_sub lane 16#usize else Usize.wrapping_sub lane 17#usize
  have ed : delta.val=(if lane.val<26 then lane.val-16 else lane.val-17) := by
    by_cases small : lane.val<26
    · simp only [delta,show (lane<26#usize) ↔ lane.val<26 from Iff.rfl,small,ite_true]
      exact I2.wrap_sub_small platform lane 16#usize lo
    · simp only [delta,show (lane<26#usize) ↔ lane.val<26 from Iff.rfl,small,ite_false]
      exact I2.wrap_sub_small platform lane 17#usize (by change 17≤lane.val;omega)
  have bd : delta.val≤11 := by rw [ed];split <;> omega
  have em := I2.wrap_mul_small platform 16#usize delta (by change 16*delta.val<65536;omega)
  have ea := I2.wrap_add_small platform 1084#usize (Usize.wrapping_mul 16#usize delta)
    (by rw [em];change 1084+16*delta.val<65536;omega)
  have eq : (coverageClaimOffset lane).val=1084+16*delta.val := ea.trans (by rw [em];rfl)
  refine ⟨?_,?_⟩
  · rw [eq,ed];rfl
  · rw [eq];omega

def coverageClaimModelValue {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (row : Fin 1024) (balance : Bool) (beta : FieldInstance54.QM31) (kind : Nat) : FieldInstance54.QM31 :=
  (PTOP.GuardModel.rawWeight c ⟨kind%4+1,by omega⟩ row -
    if balance then PTOP.GuardModel.rawWeight c ⟨kind%4+1,by omega⟩ 0 else 0) * beta

/-- Full emitted claim writer, all native returns derived. The Boolean is the
caller's actual balance flag; its attachment to dynamic masks is separate. -/
theorem coverage_claims_model {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (lane row : Usize)
    (lo : 16≤lane.val) (hi : lane.val≤28) (hr : row.val<1024)
    (balance : Bool) (beta : K) (cb : ValueCanonical beta)
    (column : CoverageColumn) (cc : ∀ k,k<1344 → CanonM31 (coverageRead column k)) :
    ∃ out, prover.guard3.coverage_claims column alpha lane row balance beta=ok out ∧
      (∀ k,k<1344 → CanonM31 (coverageRead out k)) ∧
      (∀ k,k<1344 → absM31 (coverageRead out k) =
        if coverageClaimBase lane.val≤k ∧ k<coverageClaimBase lane.val+4*coverageClaimCount lane
        then PTOP.GuardModel.limb (coverageClaimModelValue (issuedEarlyRecord payload alpha)
          ⟨row.val,hr⟩ balance (iota (absQM31 beta)) ((k-coverageClaimBase lane.val)/4))
          ⟨(k-coverageClaimBase lane.val)%4,by omega⟩
        else absM31 (coverageRead column k)) := by
  obtain ⟨points,hp,_,_⟩ := statement_points_decoded platform alpha ca
  have all (kind : Fin 4) := coverage_scaled_claim_model platform payload alpha ca points hp row
    (Usize.ofNatCore kind.val (by have := kind.isLt;scalar_tac)) hr kind.isLt balance beta cb
  choose values ret can model using all
  let vals : Nat → K := fun k => values ⟨k%4,by omega⟩
  have returns (kind : Usize) (hk : kind.val<4) :
      coverageScaledClaim alpha points row kind balance beta=ok (vals kind.val) ∧ ValueCanonical (vals kind.val) := by
    have same : Usize.ofNatCore (kind.val%4) (by have := Nat.mod_lt kind.val (by decide : 0<4);scalar_tac)=kind :=
      UScalar.eq_of_val_eq (Nat.mod_eq_of_lt hk)
    exact ⟨by simpa only [same] using ret ⟨kind.val%4,by omega⟩,can ⟨kind.val%4,by omega⟩⟩
  obtain ⟨offset,bound⟩ := coverage_claim_offset platform lane lo hi
  obtain ⟨out,ho,co,frame⟩ := coverage_claims_loop_values platform alpha lane row (coverageClaimOffset lane)
    balance beta points vals bound returns column cc
  refine ⟨out,?_,co,?_⟩
  · unfold prover.guard3.coverage_claims
    simp only [hp,bind_ok,lift,result_ite_ok]
    exact ho
  · intro k hk
    rw [frame k hk,offset]
    split
    · rename_i inside
      rw [coverage_limb_model (vals ((k-coverageClaimBase lane.val)/4))
        ⟨(k-coverageClaimBase lane.val)%4,by omega⟩]
      apply congrArg (fun x => PTOP.GuardModel.limb x ⟨(k-coverageClaimBase lane.val)%4,by omega⟩)
      simpa only [vals,coverageClaimModelValue,Usize.ofNatCore_val_eq,Nat.mod_mod] using
        model ⟨((k-coverageClaimBase lane.val)/4)%4,by omega⟩
    · rfl

#print axioms coverage_claim_offset
#print axioms coverage_claims_model
end PTOP.R2L.C
end
