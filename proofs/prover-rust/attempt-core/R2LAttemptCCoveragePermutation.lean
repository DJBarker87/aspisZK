import R2LAttemptCCoverageTau
import SourceRow
import PlatformWord

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def coverageTransport : Array U32 5#usize :=
  Array.make 5#usize [3#u32,4#u32,2#u32,0#u32,1#u32]

theorem coverage_transport_read (d : Fin 5) :
    coverageTransport.val[d.val]!.val=PVSim.Guard.tau d := by
  fin_cases d <;> rfl

theorem coverage_tau_shift (platform : PlatformWord64) (d : U32) (hd : d.val<5) :
    U32.wrapping_mul 2#u32 d =
      UScalar.cast .U32 (Usize.wrapping_mul 2#usize (UScalar.cast .Usize d)) := by
  have castval : (UScalar.cast .Usize d).val=d.val :=
    PlatformWord.cast_u32_to_usize_val d
  apply UScalar.eq_of_val_eq
  rw [row_shift_index platform _ (by rw [castval];exact hd),castval,U32.wrapping_mul_val_eq]
  simp only [show (2#u32).val=2 from rfl,UScalar.size_def,UScalarTy.U32_numBits_eq]
  change (2*d.val)%4294967296=2*d.val
  exact Nat.mod_eq_of_lt (by omega)

/-- The native five-digit loop uses the same S2 row permutation as early16.
Only five small table entries are inspected; no 1024-row reduction is used. -/
theorem coverage_tau_action (platform : PlatformWord64) (j r : Usize)
    (d : U32) (hd : d.val<5) :
    ∃ out : Usize, coverageTauAction j coverageTransport r d=ok out ∧
      out.val=(r.val ||| rowDigit j.val d.val) := by
  have dc : (UScalar.cast .Usize d).val=d.val :=
    PlatformWord.cast_u32_to_usize_val d
  let t := coverageTransport.val[d.val]!
  have tv : t.val=PVSim.Guard.tau ⟨d.val,hd⟩ := coverage_transport_read ⟨d.val,hd⟩
  have tb : t.val<5 := by rw [tv];have := tau_bound ⟨d.val,hd⟩;omega
  have tc : (UScalar.cast .Usize t).val=t.val :=
    PlatformWord.cast_u32_to_usize_val t
  simp only [coverageTauAction,Array.getElem!_Nat_eq,dc]
  refine ⟨_,rfl,?_⟩
  rw [word_or_val,coverage_tau_shift platform d hd,coverage_tau_shift platform t tb]
  rw [row_piece_value platform j _ _ (by rw [dc];exact hd) (by rw [tc];exact tb),dc,tc,tv]
  simp only [rowDigit,Nat.mod_eq_of_lt hd]

/-- Complete return equation for the emitted coverage permutation. -/
theorem coverage_tau_row (platform : PlatformWord64) (j : Usize) :
    ∃ out, prover.guard3.coverage_tau j=ok out ∧ out.val=rowPerm j.val := by
  let Inv : Usize × U32 → Prop := fun s => s.2.val≤5 ∧ s.1.val=rowPrefix j.val s.2.val
  let Post := fun out : Usize => out.val=rowPerm j.val
  have step : ∀ s, Inv s → ∃ cf,
      prover.guard3.coverage_tau_loop.body j coverageTransport s.1 s.2=ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 5-t.2.val<5-s.2.val
      | .done out => Post out := by
    rintro ⟨r,d⟩ ⟨hd,hr⟩
    dsimp only at hd hr
    by_cases hit : d.val<5
    · obtain ⟨out,ho,eo⟩ := coverage_tau_action platform j r d hit
      have hn := coverage_tau_progress d hit
      refine ⟨.cont (out,U32.wrapping_add d 1#u32),?_,?_,?_⟩
      · simp only [guard3_coverage_tau_body_spec,indexedStep,hit,ite_true,ho,bind_ok]
      · refine ⟨?_,?_⟩
        · change (U32.wrapping_add d 1#u32).val≤5;omega
        · change out.val=rowPrefix j.val (U32.wrapping_add d 1#u32).val
          rw [hn,rowPrefix,eo,hr]
      · change 5-(U32.wrapping_add d 1#u32).val<5-d.val;omega
    · refine ⟨.done r,?_,?_⟩
      · simp only [guard3_coverage_tau_body_spec,indexedStep,hit,ite_false]
      · have he : d.val=5 := by omega
        change r.val=rowPerm j.val
        rw [hr,he,rowPrefix_final]
  obtain ⟨out,ho,eo⟩ := loop_total
    (fun s : Usize × U32 => prover.guard3.coverage_tau_loop.body j coverageTransport s.1 s.2)
    Inv (fun s => 5-s.2.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv)
    (0#usize,0#u32) ⟨by decide,rfl⟩
  exact ⟨out,ho,eo⟩

#print axioms coverage_transport_read
#print axioms coverage_tau_shift
#print axioms coverage_tau_action
#print axioms coverage_tau_row
end PTOP.R2L.C
end
