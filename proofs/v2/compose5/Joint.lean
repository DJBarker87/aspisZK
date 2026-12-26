import compose5.Trial
import compose4.Step

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

namespace V2.Compose.Step3.Capture
open V2.Sound.RO V2.Sound.RO.Exchange V2.Refine V2.Refine.Fwd8 V2.Refine.Rev
open V2Model.B3Replay V2.ZK V2.Funds10 V2.Funds10.Sample V2.Funds2.RuntimeRows24
open V2.Refine.Iff.Fixture
open V2.Redirect2 V2.Refine.OnlineProof

theorem actual_of_invoked {q c} (h : Invoked q c) : c.actual := by
  obtain ⟨_,_,_,_,_,verified⟩ := h
  obtain ⟨size,a0,a1,a2,a3,a4,a5,a6,req,poolId,pk,clk,mh,v0,v3,b0,b3,lane,buf,stmt,seq,
    ps,pay,t,n,live,after,proof,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,
    h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,rfl⟩ := verified
  exact h28

/-- Invoked hides the account slice and the program ID. This condition
still ranges over every successful call for the same request and return. -/
def Agreement (k : V2.Funds10.Sample.Keys) : Prop :=
  ∀ c, Invoked (withdrawal k) c →
    Iff.CommonCaller c.pub (some c.slices) fixturePay fixtureEnv ∧ V2.Refine.bytes c.proof.val = fixtureProofBytes

/-- The recorded requests of one call whose caller and proof bytes agree with the fixture. -/
theorem all_requests_at {z : Trace} {H : Exchange.Bytes → Block} (spec : SHA H)
    (alloc : VerifierAllocations) (sound : TraceSound H z)
    (clean : Iff.CleanTrace z.length z) (fixture : Fixture z) {c : Call}
    (common : Iff.CommonCaller c.pub (some c.slices) fixturePay fixtureEnv)
    (proof : V2.Refine.bytes c.proof.val = fixtureProofBytes) :
    TraceContains z (value ∘ H) (Requests c.pub (some c.slices) c.proof () H) := by
  have model : Iff.ModelAccepted fixturePay fixtureEnv z.length z (V2.Refine.bytes c.proof.val) := by
    rw [proof]
    exact fixture
  exact ((Iff.verify_iff_model_all_interfaces (b := c.proof) (s := ())
    spec alloc common sound clean).2.1.mpr model).2

theorem all_requests {z : Trace} {H : Exchange.Bytes → Block} (spec : SHA H)
    (alloc : VerifierAllocations) (sound : TraceSound H z)
    (clean : Iff.CleanTrace z.length z) (fixture : Fixture z)
    {k} (agreement : Agreement k) {c} (inv : Invoked (withdrawal k) c) :
    TraceContains z (value ∘ H) (Requests c.pub (some c.slices) c.proof () H) :=
  all_requests_at spec alloc sound clean fixture (agreement c inv).1 (agreement c inv).2

variable {R I V : Type} (E : Experiment R I V 1 1 Qpriv 1)

/-- Supply the step from Step.lean at the same accounts, initial state and
final state. No assumption on the distribution of the prover occurs here. -/
theorem joint {z : Trace} {H : Exchange.Bytes → Block} (spec : SHA H)
    (alloc : VerifierAllocations) (sound : TraceSound H z)
    (clean : Iff.CleanTrace z.length z) (fixture : Fixture z)
    (fits : z.length ≤ Qpriv)
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    {k s t} (keys : Matches k)
    (run : processAtW24 E.pool.pid ⟨k.vault,false⟩ E.pool.cb E.pool.cl s t (.spend (withdrawal k)))
    (before : cash ⟨k.vault,false⟩ s = 970000)
    (after : cash ⟨k.vault,false⟩ t = 683000) :
    ∃ full r w, let F := trial E full z k s t
                let a : Sample R 1 Qpriv := (r,fun _ => key,w)
                a ∈ F.law.support ∧ F.trace a = full ∧ (F.out a).1 = z ∧
                F.run a = ⟨s,t,[.spend (withdrawal k)]⟩ ∧ Matches k ∧
                HistoryW24 F.pool.pid F.pool.sys F.pool.vault F.pool.cb F.pool.cl
                  (F.run a).initial (F.run a).final (F.run a).events ∧
                cash F.pool.vault (F.run a).initial = 970000 ∧
                cash F.pool.vault (F.run a).final = 683000 ∧
                F.matchesCall a signedCall 0 ∧ signedCall.actual ∧ signedCall.recorded z ∧
                (F.offer a 0).pay.nullifier = (publish F.schedule a.2.1).serial F.target ∧
                (Agreement k → F.Runtime) ∧
                (∀ (id : V2.Funds5.PK) (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo),
                  InvokedAt id accounts (withdrawal k) signedCall →
                  (∀ c, InvokedAt id accounts (withdrawal k) c → c = signedCall) → F.Runtime) ∧
                (Agreement k → F.authorised a (withdrawal k) 0) := by
  obtain ⟨full,r,w,possible,log,visible,sub,events,matched,serial,ok,recorded,_⟩ :=
    sample E spec alloc sound clean fixture fits k s t
  let F := trial E full z k s t
  let a : Sample R 1 Qpriv := (r,fun _ => key,w)
  have history (b) : HistoryW24 F.pool.pid F.pool.sys F.pool.vault F.pool.cb F.pool.cl
      (F.run b).initial (F.run b).final (F.run b).events := by
    unfold Experiment.run F trial
    dsimp only
    split
    · exact .root run (.nil _)
    · exact .nil _
  have mem : withdrawal k ∈ F.spends a := by
    unfold Experiment.spends
    rw [events]
    exact List.mem_singleton_self _
  have selected : ∀ b q, q ∈ F.spends b → (F.out b).1 = z ∧ q = withdrawal k := by
    intro b q member
    change q ∈ logOf (if (F.out b).1 = z then (⟨s,t,[.spend (withdrawal k)]⟩ : Execution)
      else ⟨s,s,[]⟩).events at member
    split at member
    · exact ⟨by assumption,List.mem_singleton.mp member⟩
    · exact False.elim (List.not_mem_nil member)
  have core : ∀ b (c : Call), (F.out b).1 = z →
      Iff.CommonCaller c.pub (some c.slices) fixturePay fixtureEnv →
      V2.Refine.bytes c.proof.val = fixtureProofBytes →
      ∃ i, F.matchesCall b c i ∧ c.logged (F.trace b) := by
    intro b c on common proof
    have seen := all_requests_at spec alloc sound clean fixture common proof
    have incl : z.Sublist (F.trace b) := on ▸ sub b
    refine ⟨0,⟨common,proof,fixture_payment_validate⟩,H,spec,?_⟩
    intro p hp
    have same : (F.trace b).lookup (keyBytes p) = some (value (H (keyBytes p))) :=
      lookup_eq_some_of_mem_consistent (byteRun_consistent _ _ _) (incl.subset (seen _ hp))
    have back : fromDigest (value (H (keyBytes p))) = H (keyBytes p) :=
      value_inj (fromDigest_value _)
    rw [recordedHandler,same,show syscall p = Aeneas.Std.Result.ok (H (keyBytes p)) from spec p]
    simp only [back]
  have iff : Agreement k → F.Runtime := by
    intro agree
    refine Experiment.Runtime.ofReplayAll F sdk alloc history ?_
    intro b q member c inv _
    obtain ⟨on,rfl⟩ := selected b q member
    obtain ⟨common,proof⟩ := agree _ inv
    exact core b c on common proof
  have exec : ∀ (id : V2.Funds5.PK)
      (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo),
      InvokedAt id accounts (withdrawal k) signedCall →
      (∀ c, InvokedAt id accounts (withdrawal k) c → c = signedCall) → F.Runtime := by
    intro id accounts hsigned unique
    refine ⟨sdk,alloc,history,fun _ _ => (id,accounts),?_,?_⟩
    · intro b q member
      obtain ⟨_,rfl⟩ := selected b q member
      exact ⟨signedCall,hsigned,actual_of_invoked (invoked_of_invokedAt hsigned)⟩
    · intro b q member c inv _
      obtain ⟨on,rfl⟩ := selected b q member
      have same := unique c inv
      subst same
      exact core b _ on fixture_commonCaller fixtureProof_bytes
  refine ⟨full,r,w,possible,log,visible,events,keys,history a,?_,?_,matched,ok,recorded,serial,iff,exec,?_⟩
  · rw [events]; exact before
  · rw [events]; exact after
  · intro agree
    obtain ⟨i,auth⟩ := F.authorised_of_spend (iff agree) a _ mem
    exact (Subsingleton.elim i 0) ▸ auth

#print axioms actual_of_invoked
#print axioms all_requests
#print axioms joint
end V2.Compose.Step3.Capture
