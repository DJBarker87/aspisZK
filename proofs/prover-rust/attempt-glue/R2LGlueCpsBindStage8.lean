import R2LGlueStages567
import R2LGlueStage8

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal PVSim.Prelude
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PTOP.R2L.Stages

/-! ## `CpsBindLaw` helper and Stage 8 instances -/

/-- Specialize `CpsBindLaw` at a concrete `ok out` return of the trivial continuation. -/
theorem cps_bind_law_of_ok {Out : Type} (H : Hash)
    (P : ∀ {A : Type}, (Out → Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hbind : CpsBindLaw H P) (out : Out)
    (hok : (eval H (P (fun x => .done (ok x)))).2 = ok out) :
    ∀ {A : Type} (cont : Out → Program Bytes State (Result A)),
      (eval H (P cont)).1 = (eval H (P (fun x => .done (ok x)))).1 ++ (eval H (cont out)).1 ∧
      (eval H (P cont)).2 = (eval H (cont out)).2 := by
  intro A cont
  have hex : ∃ x, (eval H (P (fun x => .done (ok x)))).2 = ok x := ⟨out, hok⟩
  have hlaw := hbind.law cont
  dsimp only at hlaw
  rw [dif_pos hex] at hlaw
  have hch : Classical.choose hex = out :=
    Result.ok_injective ((Classical.choose_spec hex).symm.trans hok)
  rw [hch] at hlaw
  exact hlaw

theorem transcript_new_bind_law (H : Hash) (oracle : Hash)
    (semantic_state : Array U8 32#usize) (variant : transport.Variant) :
    CpsBindLaw H (fun {_} next => transcriptNewProgram oracle semantic_state variant next) := by
  unfold transcriptNewProgram
  exact cps_bind_law_result H _ _ fun _ => cps_bind_law_ask H _ _ fun _ => cps_bind_law_pure H _

theorem transcript_block_bind_law (H : Hash) (self : transcript.Transcript Hash)
    (row : U8) (payload : Slice U8) :
    CpsBindLaw H (fun {_} next => PTOP.R2L.Gm.transcriptBlockProgram self row payload next) := by
  unfold PTOP.R2L.Gm.transcriptBlockProgram
  exact cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ => cps_bind_law_pure H _

theorem transcript_scalar_bind_law (H : Hash) (self : transcript.Transcript Hash)
    (row : U8) (payload : Slice U8) (nonzero : Bool) :
    CpsBindLaw H (fun {_} next => transcriptScalarProgram self row payload nonzero next) := by
  unfold transcriptScalarProgram
  exact cps_bind_law_comp H
    (fun {_} k => PTOP.R2L.Gm.transcriptBlockProgram self row payload k)
    (fun pair {_} next => resultProgram
      (if nonzero then sampler.gamma_sample pair.1 else sampler.ordinary_sample pair.1)
      fun out => next (out, pair.2))
    (transcript_block_bind_law H self row payload)
    (fun _ => cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _)

theorem folded_leaves_loop_bind_law (H : Hash)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) :
    ∀ (n : Nat) (leaves : alloc.vec.Vec (Array U8 32#usize)) (u : Usize),
      CpsBindLaw H (fun {_} cont => foldedLeavesLoopProgram word salts n leaves u cont) := by
  intro n
  induction n with
  | zero =>
    intro leaves u
    exact cps_bind_law_pure H leaves
  | succ n ih =>
    intro leaves u
    unfold foldedLeavesLoopProgram
    refine cps_bind_law_result H _ _ fun values1 =>
      cps_bind_law_result H _ _ fun a =>
      cps_bind_law_comp H
        (fun {_} k => privateLeafHashProgram 114#u8 (Array.to_slice values1) a k)
        (fun a1 {_} cont =>
          resultProgram (alloc.vec.Vec.push leaves a1) fun leaves1 =>
            foldedLeavesLoopProgram word salts n leaves1 (Usize.wrapping_add u 1#usize) cont)
        (private_leaf_hash_bind_law H 114#u8 (Array.to_slice values1) a)
        (fun a1 => cps_bind_law_result H _ _ fun leaves1 =>
          ih leaves1 (Usize.wrapping_add u 1#usize))

theorem folded_leaves_bind_law (H : Hash)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) :
    CpsBindLaw H (fun {_} cont => foldedLeavesProgram word salts cont) := by
  unfold foldedLeavesProgram
  exact folded_leaves_loop_bind_law H word salts (Usize.wrapping_shl 1#usize 18#u32).val
    (alloc.vec.Vec.with_capacity (Array U8 32#usize) (Usize.wrapping_shl 1#usize 18#u32)) 0#usize

theorem queries_body_bind_law (H : Hash) (self1 : transcript.Transcript Hash)
    (a1 : Array U8 32#usize)
    (index_mut_back : Array U8 32#usize → Array (Array U8 32#usize) 8#usize) :
    CpsBindLaw H (fun {_} next => queriesBodyProgram self1 a1 index_mut_back next) := by
  unfold queriesBodyProgram
  exact cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_result H _ _ fun _ =>
    cps_bind_law_pure H _

theorem transcript_queries_bind_law (H : Hash) (self : transcript.Transcript Hash)
    (row : U8) (payload : Slice U8) :
    CpsBindLaw H (fun {_} next => transcriptQueriesProgram self row payload next) := by
  unfold transcriptQueriesProgram
  exact cps_bind_law_ask H _ _ fun _ =>
    cps_bind_law_ask H _ _ fun a1 =>
    cps_bind_law_result H _ _ fun im =>
    queries_body_bind_law H _ (sourceState a1) im.2

#print axioms cps_bind_law_of_ok
#print axioms transcript_queries_bind_law

end PTOP.R2L.Glue
end
