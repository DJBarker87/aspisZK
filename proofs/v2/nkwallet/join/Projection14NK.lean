import nkwallet.join.StoppingNK

noncomputable section
namespace V2.Coupling.NK
open AspisV2Prover AspisV2ProverPin8 AspisV2ProverPin8.f5w24_prover AspisV2Prover.f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open PMF Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy MultiRho3
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

structure InputPair where
  pub : PairForestTerminalStatement24
  trace : Trace24

/-- Project the proof and attempt number. A client can choose any wire
response on a private sampling failure. -/
def observe (other : Retry5.NK.Output → Wire.Result) (o : Retry5.NK.Output) : Wire.Result :=
  match o.match with
  | .ok (.Ok (v,_,i)) =>
    if h : i.val < 8 then .proof ⟨i.val,h⟩ (V2.ProverRefine2.bytes v.val) else other o
  | .ok (.Err .Transcript) => .failedScan
  | .ok (.Err .AttemptsExhausted) => .exhausted
  | _ => other o

theorem project (other : Retry5.NK.Output → Wire.Result) (r : Wire.Result) (o : Retry5.NK.Output)
    (m : Matches r o) : r = observe other o ∨ r = .failedSeed := by
  cases r with
  | failedSeed => exact .inr rfl
  | exhausted | failedScan => left; rw [show o = _ from m]; rfl
  | proof i b =>
    obtain ⟨v,r,rfl,rfl⟩ := m
    left
    simp only [observe,Aeneas.Std.Result.match.ok,dite_eq_left (show (idx i).val < 8 from i.isLt)]
    rfl

end V2.Coupling.NK
