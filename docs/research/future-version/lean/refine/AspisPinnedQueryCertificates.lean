import AspisPinnedInput
import AspisV8R19.Q22WordScan
import R1QuerySamplerBridge

/-! Local symbolic query-chain and distinct-word scan equations. The pair
step preserves both reads; selection is a separate scanOut obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedCertificates
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.Q22WordScan AspisR1 FS2.Duplex

theorem query_pair_step {C : Type} (H : Bytes → State)
    (out : List State → List State → C) (n : Nat) (s b x : State)
    (bs xs : List State)
    (squeeze : H (bytes s ++ [1]) = b) (advance : H (bytes s ++ [2]) = x) :
    (eval (fun a => H a.toBytes)
      (QuerySampler.chain SelectedTranscriptParams.params out (n+1) s bs xs).toProgram).2 =
    (eval (fun a => H a.toBytes)
        (QuerySampler.chain SelectedTranscriptParams.params out n x (bs++[b]) (xs++[x])).toProgram).2 := by
  simp only [QuerySampler.chain, FS2.Sampler.toProgram, eval]
  simp only [squeezeA, advanceA, Addr.toBytes_ofBytes,
    AspisV8R19.DuplexFrames.squeeze, AspisV8R19.DuplexFrames.advance, squeeze, advance]

theorem query_pair_trace {C : Type} (H : Bytes → State)
    (out : List State → List State → C) (n : Nat) (s b x : State)
    (bs xs : List State)
    (sq : H (bytes s ++ [1]) = b) (adv : H (bytes s ++ [2]) = x) :
    (eval (fun a => H a.toBytes)
      (QuerySampler.chain SelectedTranscriptParams.params out (n+1) s bs xs).toProgram).1.map
        (fun q => (q.1.toBytes,q.2)) =
    (bytes s ++ [1],b) :: (bytes s ++ [2],x) ::
      (eval (fun a => H a.toBytes)
        (QuerySampler.chain SelectedTranscriptParams.params out n x (bs++[b]) (xs++[x])).toProgram).1.map
          (fun q => (q.1.toBytes,q.2)) := by
  simp only [QuerySampler.chain, FS2.Sampler.toProgram, eval, List.map_cons]
  simp only [squeezeA, advanceA, Addr.toBytes_ofBytes,
    AspisV8R19.DuplexFrames.squeeze, AspisV8R19.DuplexFrames.advance, sq, adv]

theorem scan_fresh (accepted : List Nat) (draws x : Nat) (xs : List Nat)
    (room : accepted.length < 22) (budget : draws < 64) (fresh : x ∉ accepted) :
    scan ⟨accepted,draws⟩ (x::xs) = scan ⟨accepted++[x],draws+1⟩ xs := by
  have stop : ¬ (accepted.length = 22 ∨ draws = 64) := by omega
  simp only [scan, ite_eq_right stop, keep, ite_eq_right fresh]

#print axioms query_pair_step
#print axioms query_pair_trace
#print axioms scan_fresh
end AspisRefine.PinnedCertificates
