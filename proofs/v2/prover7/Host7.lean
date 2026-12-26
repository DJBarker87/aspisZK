import Retry7

namespace V2.Prover7.Withdrawal
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_statement.pool_v1.f5w24_trace f5w24_prover
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- The external host digest occurs before the first mask draw. The
single-slice fast kernel does not occur in this prefix. -/
theorem host_diverges (lib : Contracts pinned)
    (bad : ∀ parts, aspis_prover.host_hashv parts = Result.div) :
    prove_f5w24_with_master_seed stmt (trace recovered) .S2 master = Result.div := by
  obtain ⟨lo,hi,hl,hh,_,_⟩ := tables lib.rev32_eq
  rw [driver_eq _ lo hi hl hh]
  have hd : attempt stmt (trace recovered) master lo hi 0#u8 = Result.div := by
    rw [attempt, show seedAt master 0#u8 = Result.ok master by simp [seedAt], bind_ok]
    obtain ⟨pub,hpub,_⟩ := encoded
    have hmap_ok : ∀ {A B E F : Type} {f : core.ops.function.FnOnce F E B} (x : A) (g : F),
        core.result.Result.map_err f (core.result.Result.Ok x) g = Result.ok (core.result.Result.Ok x) :=
      fun _ _ => rfl
    have hbr_ok : ∀ {A E : Type} (x : A),
        core.result.Result.Insts.CoreOpsTry.branch (E := E) (core.result.Result.Ok x) =
          Result.ok (core.ops.control_flow.ControlFlow.Continue x) :=
      fun _ => rfl
    have d : ∀ parts, Host.Insts.Aspis_coreDigestDigest32.digest () parts = Result.div := bad
    unfold prove_f5w24_attempt
    rw [hpub,bind_ok]
    simp only [hmap_ok,hbr_ok,bind_ok,bind_lift]
    rw [d,bind_div]
  unfold prove_f5w24_with_master_seed_loop
  rw [loop, body_eq _ _ _ _ _ _ (by decide), hd, step, bind_div, bind_div]

#print axioms host_diverges
end
end V2.Prover7.Withdrawal
