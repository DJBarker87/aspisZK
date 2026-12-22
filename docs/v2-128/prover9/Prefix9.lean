import Geometry9
import Trees9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover7 V2.Prover7.Withdrawal V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ProverRefine5 aspis_core.field.quintic f5w24_prover
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem canonF_fin5 (q : Quintic) (hq : CanonF q) (k : Fin 5) :
    CanonM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) := by
  unfold CanonF limb at hq
  fin_cases k
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 0 < q.val.length)] using hq.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 1 < q.val.length)] using hq.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 2 < q.val.length)] using hq.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 3 < q.val.length)] using hq.2.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 4 < q.val.length)] using hq.2.2.2.2

variable [t : Tape]

def lo (lib : PinnedAt Tape.O) := (tables lib.rev32_eq).choose
def hi (lib : PinnedAt Tape.O) := (tables lib.rev32_eq).choose_spec.choose

def helperCall (lib : PinnedAt Tape.O) :=
  beforeHelpers alg stmt (trace recovered) (lo lib) (hi lib) () master

def permuted (dc d : Array Quintic 1024#usize) :=
  ∀ j : Fin 1024, dc.val[j.val]'(by rw [dc.property]; exact j.isLt) =
      d.val[(Payment.swapDigits j).val]'(by rw [d.property]; exact (Payment.swapDigits j).isLt)

theorem first_tree (lib : PinnedAt Tape.O) (counts : Fill.Counts) :
    ∃ (u : HelpersIn) (ms : List M), helperCall lib = .ok (.Ok u) ∧
      rustRunningSeq Tape.O (salt 126#u8) 8246 0 = some (ms,8246) ∧
      TraceStateRefines u.noised.state (Payment.base (masked (clean recovered) ms)) ∧
      permuted u.dc u.d ∧
      TreeCommitted Tape.O (c1LeafDigest Tape.O u.salt1 (c1Col32 u.coeffs u.dc)) u.c1 ∧
      prove_f5w24_attempt alg stmt (trace recovered) (lo lib) (hi lib) () master =
        commit_helpers alg stmt () true (lo lib) (hi lib) u.salt1 u.salt2 u.salt3
          u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2 := by
  obtain ⟨mat,run⟩ := Fill.material (Fill.geometry_of_counts counts)
  obtain ⟨ms,seq⟩ := noise_draws
  obtain ⟨d,p1,p2⟩ := column_draws
  have tbl := (tables lib.rev32_eq).choose_spec.choose_spec
  have tr := at_helpers lib nonce_ne leaf_ne mat (Fill.reserve true) run ms 8246 seq d p1 p2 (lo lib) (hi lib)
  obtain ⟨noised, base_rows1, base_coeffs1, d_rows, d_coeffs, _, _,
      hnoised_wf, _, _, hb_eq, hd_eq, hcan, _, hattempt, hbefore⟩ :=
    prove_f5w24_attempt_refines_to_commit_helpers alg () Tape.O (pureDigest32_spec _)
      lib.less_eq lib.contains_eq lib.fresh_eq lib.wrapper_eq lib.box_eq stmt pub
      encoded.choose_spec.1 (trace recovered) input_wf (lo lib) (hi lib) master
      nonce_ne entropy_ne leaf_ne mat ⟨Fill.reserve true,run,rfl⟩ ms 8246 seq d p1 p2
  have hbase_c : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).property]; exact j.isLt)) :=
    fun c j => by
      rw [(hb_eq c.val c.isLt j).2]
      exact hnoised_wf.2.2 c.val _ c.isLt (Fin.isLt _)
  have hd_c : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)) :=
    fun j => by
      rw [hd_eq j]
      exact (hcan _ (Fin.isLt _)).1
  have hd_c5 : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; exact k.isLt)) :=
    fun j k => canonF_fin5 _ (hd_c j) k
  obtain ⟨c1,ok,comm⟩ := Checked.commit_c1_f5_refines alg () Tape.O (joint lib)
    lib.reserve_eq lib.truncate_eq lib.rev32_eq lib.rev8_eq (lo lib) tbl.2.2.1
    base_coeffs1 d_coeffs hbase_c hd_c5 (tree aspis_core.r0.merkle.C1_TAG)
  have reached := hbefore c1 ok
  refine ⟨_,ms,reached,seq,tr _ reached,hd_eq,comm,?_⟩
  unfold tree salt binding contextBytes digest0 leaf nonce secret payload at ok
  rw [ok, bind_ok] at hattempt
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) c1) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue c1) from rfl, bind_ok] at hattempt
  exact hattempt

#print axioms first_tree
end
end V2.Prover9
