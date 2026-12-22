import Withdrawal12
import Slices14
import ClaimValues14
import Points14
import Affine14
import Folding14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover7.Withdrawal (stmt)
open V2.Prover8.Witness V2.Prover9 V2.Prover11.Arith V2.Prover12 V2.Prover14.Frames
open V2.Prover11 (Pinned11)
open aspis_core.field.quintic aspis_core.field.decic f5w24_format f5w24_verify alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def decoded (lib : Pinned11) := (decode_last lib).choose

def Semantic (lib : Pinned11) :=
  read_state_f5_with_slices realHash stmt none sem () =
    Result.ok (.Ok (recorded.alpha,decoded lib,d81))

theorem initial (lib : Pinned11) :
    decode_f_slice last 120#usize = Result.ok (.Ok (decoded lib)) ∧
    ∃ z, batch_parts_and_horner_g_commuted batch (Vec.deref (decoded lib)) points
      Decic.ZERO recorded.kappa = Result.ok z ∧ CanonG z ∧ absG z = evalG claim0 :=
  ⟨(decode_last lib).choose_spec.1, claim_of_columns (decode_last lib).choose_spec.2
    answer_bytes point_bytes claim⟩

attribute [local irreducible] sha256Real V2.Prover12.recorded last decoded paddedVec batch stmt

theorem prepared (lib : Pinned11) (read : Semantic lib) (h : Seeds.Interior) :
    @Poly.Prepared (real h) batch := by
  obtain ⟨_,z,claimRun,cz,vz⟩ := initial lib
  obtain ⟨r,rr,br⟩ := row27
  obtain ⟨s,rs,vs⟩ := slice_index_range_to_u8_ok sem 32#usize (by rw [sem_len]; decide)
  obtain ⟨s',rs',vs'⟩ := slice_index_range_u8_ok sem 57#usize 89#usize
    (by decide) (by rw [sem_len]; decide)
  obtain ⟨a,ea,ua⟩ := copy32 s (by rw [vs,List.length_take,sem_len]; rfl)
  obtain ⟨b,eb,ub⟩ := copy32 s' (by rw [vs',List.length_take,List.length_drop,sem_len]; rfl)
  let result : PreparedF5W24 := {
    roots := Array.make 2#usize [a,b], kappa := recorded.kappa,
    alpha := recorded.pair, rho := recorded.rho, queries := recorded.queries,
    point_alpha := recorded.alpha, z := recorded.z, claim := z, state := recorded.state }
  refine ⟨result,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,cz,vz⟩
  change PreparedF5W24.from_proof realHash stmt (Vec.deref paddedVec) ()
    (Array.repeat 30#usize Decic.ZERO) = Result.ok (.Ok result,batch)
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  have s0 := padded_read 16#usize 8040#usize (by decide) (by decide)
  have s1 := padded_read 8040#usize 9840#usize (by decide) (by decide)
  have s2 := padded_read 9840#usize 9880#usize (by decide) (by decide)
  have s3 := padded_read 9880#usize 10120#usize (by decide) (by decide)
  have s4 := padded_read 10120#usize 10392#usize (by decide) (by decide)
  have s5 := padded_read 10392#usize 12952#usize (by decide) (by decide)
  change _ = Result.ok sem at s0
  change _ = Result.ok points at s1
  change _ = Result.ok inactive at s2
  change _ = Result.ok round0 at s3
  change _ = Result.ok folded at s4
  change _ = Result.ok finalMsg at s5
  unfold Semantic at read
  simp only [PreparedF5W24.from_proof,PreparedF5W24.from_proof_with_slices,
    semantic_start,size,semantic_end,s0,read,core.result.Result.Insts.CoreOpsTry.branch,
    Aeneas.Std.uncurry,bind_ok,bind_lift,row27_start,rr,sample r br,rs,ea,ua,rs',eb,ub,
    ood_start,boundary0,s1,boundary1,s2,inactive_zero,folded_start,s3,boundary2,s4,
    openings_start,s5,begin_frames,batch_step points point_bytes,kappa_step inactive inactive_bytes,
    fold_step0 round0 round_bytes,fold_step1 folded folded_bytes,run_queries finalMsg final_bytes,
    residual_step,claimRun]
  rw [show Array.make 2#usize [Poly.first,Poly.second] = recorded.pair by
    unfold Poly.first Poly.second V2.Prover12.recorded; rfl]
  rfl

#print axioms initial
#print axioms prepared
end
end V2.Prover14.Opening
