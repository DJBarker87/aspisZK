import compose5.Joint
import iff.AcceptingFixture
noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace V2.Compose.Step3.Capture
open V2.Sound.RO V2.Sound.RO.Exchange V2.Refine V2.Refine.Fwd8 V2.Refine.Rev
open V2.Refine.Iff.Fixture V2.Refine.Iff.Accepting
open V2Model.B3Replay V2.ZK V2.Funds10 V2.Funds10.Sample V2.Funds2.RuntimeRows24
open V2.Redirect2 V2.Refine.OnlineProof

/-- A total function agreeing with the finite log, with an arbitrary
continuation on inputs outside that log. The SDK law remains explicit. -/
def extendLog (H : Exchange.Bytes → Block) (k : Exchange.Bytes) : Block :=
  match frozenTrace.lookup k with
  | some d => fromDigest d
  | none => H k

theorem agrees (H) : TraceSound (extendLog H) frozenTrace := by
  intro k d hd
  have e := lookup_eq_some_of_mem_consistent fixture_cleanTrace.consistent hd
  rw [extendLog,e]
  exact (fromDigest_value d).symm

theorem clean : Iff.CleanTrace frozenTrace.length frozenTrace := by
  rw [frozenTrace_length]
  exact fixture_cleanTrace

theorem accepted (alloc : VerifierAllocations) : Fixture frozenTrace := by
  unfold Fixture
  rw [frozenTrace_length]
  exact (fixture_true_iff_true alloc ()).2.1

theorem fits : frozenTrace.length ≤ Qpriv := by rw [frozenTrace_length]; decide

theorem acceptedCall {H} (spec : SHA (extendLog H)) (alloc : VerifierAllocations) :
    signedCall.actual ∧ signedCall.recorded frozenTrace :=
  let ok := acceptance spec alloc (agrees H) clean (accepted alloc)
  ⟨ok.1,ok.2.1⟩
#print axioms accepted
#print axioms acceptedCall
end V2.Compose.Step3.Capture
