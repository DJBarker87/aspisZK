import nkwallet.join.Slot15NK
import nkwallet.join.Return14NK
open Lean in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← (V2.Coupling.NK.abstractHash
      ``AspisV2ProverPin8.prove_f5w24_attempt_nodes
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}

noncomputable section
namespace V2.Coupling.NK.Fifteen
open Aeneas Aeneas.Std AspisV2Prover alloc.vec f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange ProverRefine2 ProverRefine4.NK Thirteen Fourteen
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option autoImplicit false

def padded (x : Vec U8) (n : ℕ) :=
  ProverRefine2.bytes x.val ++ List.replicate (32*n - x.val.length) 0

def frame (b x y z : Vec U8) :=
  ProverRefine2.bytes b.val ++ padded x 347 ++ padded y 347 ++ padded z 307

def fit (x y z : Vec U8) :=
  x.val.length ≤ 11104 ∧ y.val.length ≤ 11104 ∧ z.val.length ≤ 9824

private theorem oversize (b x : Vec U8) (cap : Usize) (hc : cap.val ≤ 1024)
    (big : ¬x.val.length ≤ 32 * cap.val) :
    AspisV2ProverPin8.f5w24_prover.append_paths.append_slot b x cap = .ok (.Err .Merkle, b) := by
  have h : Vec.len x > Usize.wrapping_mul cap 32#usize := by
    change (Usize.wrapping_mul cap 32#usize).val < x.val.length
    rw [usize_mul_wrap_eq _ _ (by change cap.val * 32 ≤ _; omega)]
    change cap.val * 32 < _
    omega
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.append_slot
  rw [bind_lift,ite_eq_left h]

private theorem branch : core.result.Result.Insts.CoreOpsTry.branch
    (core.result.Result.Ok (E := verifier.Error) ()) = .ok (.Continue ()) := by rfl

theorem slots (b x y z : Vec U8) (r : Array Usize 4#usize) (n : b.val.length = 32440) :
    (fit x y z → ∃ buf, AspisV2ProverPin8.slots15 b x y z r = .ok (.Ok (buf,r)) ∧
      buf.val.length = 64472 ∧ ProverRefine2.bytes buf.val = frame b x y z) ∧
    (¬fit x y z → AspisV2ProverPin8.slots15 b x y z r = .ok (.Err .Merkle)) := by
  have first : Array.index_usize AspisV2ProverPin8.f5w24_format.SLOT_NODES 0#usize = .ok 347#usize := by
    unfold AspisV2ProverPin8.f5w24_format.SLOT_NODES; rfl
  have second : Array.index_usize AspisV2ProverPin8.f5w24_format.SLOT_NODES 1#usize = .ok 347#usize := by
    unfold AspisV2ProverPin8.f5w24_format.SLOT_NODES; rfl
  have third : Array.index_usize AspisV2ProverPin8.f5w24_format.SLOT_NODES 2#usize = .ok 307#usize := by
    unfold AspisV2ProverPin8.f5w24_format.SLOT_NODES; rfl
  unfold AspisV2ProverPin8.slots15 fit
  rw [first,bind_ok]
  by_cases hx : x.val.length ≤ 11104
  · obtain ⟨b1,h1,n1,v1⟩ := append_slot_refines b x 347#usize (by decide) (by omega) hx
    change b1.val.length = b.val.length + 11104 at n1
    rw [h1,prod_bind_ok,branch,bind_ok,second,bind_ok]
    by_cases hy : y.val.length ≤ 11104
    · obtain ⟨b2,h2,n2,v2⟩ := append_slot_refines b1 y 347#usize (by decide) (by omega) hy
      change b2.val.length = b1.val.length + 11104 at n2
      rw [h2,prod_bind_ok,branch,bind_ok,third,bind_ok]
      by_cases hz : z.val.length ≤ 9824
      · obtain ⟨b3,h3,n3,v3⟩ := append_slot_refines b2 z 307#usize (by decide) (by omega) hz
        change b3.val.length = b2.val.length + 9824 at n3
        rw [h3,prod_bind_ok,branch,bind_ok]
        exact ⟨fun _ => ⟨b3,rfl,by omega,by rw [v3,v2,v1]; rfl⟩,
          fun bad => (bad ⟨hx,hy,hz⟩).elim⟩
      · rw [oversize b2 z 307#usize (by decide) hz,prod_bind_ok]
        exact ⟨fun ok => (hz ok.2.2).elim,fun _ => by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
    · rw [oversize b1 y 347#usize (by decide) hy,prod_bind_ok]
      exact ⟨fun ok => (hy ok.2.1).elim,fun _ => by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  · rw [oversize b x 347#usize (by decide) hx,prod_bind_ok]
    exact ⟨fun ok => (hx ok.1).elim,fun _ => by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩

variable (H : MultiRho3.Hash) (p : PairForestTerminalStatement24) (tr : Trace24)
  (s : Digest) (lo hi : SharedLoPoints) (i : Fin 8)
def nodes := OpenHashPin8.AspisV2ProverPin8.prove_f5w24_attempt15 (host H) (fast H)
  (V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)) p tr lo hi () (block (MultiRho3.attemptSeed H s i))
local notation "N" => nodes H p tr s lo hi i
local notation "B" => before H p tr s lo hi i
theorem splitNodes : B = Std.bind N AspisV2ProverPin8.assemble15 :=
  OpenHashPin8.AspisV2ProverPin8.prove_f5w24_attempt_nodes (host H) (fast H)
    (V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)) p tr lo hi () (block (MultiRho3.attemptSeed H s i))

theorem construction {b x y z : Vec U8} {r : Array Usize 4#usize}
    (run : N = .ok (.Ok (b,x,y,z,r))) (n : b.val.length = 32440) :
    (fit x y z → ∃ buf, B = .ok (.Ok (buf,r)) ∧
      buf.val.length = 64472 ∧ ProverRefine2.bytes buf.val = frame b x y z) ∧
    (¬fit x y z → trial H p tr s lo hi i = .ok (.Err .Merkle)) := by
  have eq : B = AspisV2ProverPin8.slots15 b x y z r := by rw [splitNodes,run,bind_ok]; rfl
  rw [eq]
  exact ⟨(slots b x y z r n).1, fun bad => early H p tr s lo hi i _
    (eq.trans ((slots b x y z r n).2 bad))⟩

#print axioms slots
#print axioms splitNodes
#print axioms construction
end V2.Coupling.NK.Fifteen
