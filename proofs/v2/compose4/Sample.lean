import compose4.Valid
import compose4.Serial
import compose4.ReturnLength

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace V2.Compose.Step3
open V2.Sound.RO V2.Sound.RO.Exchange V2.Refine V2.Refine.Fwd8 V2.Refine.Rev
open V2Model.B3Replay V2.ZK V2.Funds10 V2.Funds10.Sample
open V2.Redirect2 V2.Refine.OnlineProof

/-- Only model acceptance of the Step 3 proof. The log and SHA
interpretation are shared with the supported sample below. -/
def Fixture (z : Trace) := Iff.ModelAccepted pay envelope z.length z withdrawalProof.data

theorem acceptance {z : Trace} {H : Exchange.Bytes → Block} (spec : SHA H)
    (alloc : VerifierAllocations) (sound : TraceSound H z)
    (clean : Iff.CleanTrace z.length z) (fixture : Fixture z) :
    signedCall.actual ∧ signedCall.recorded z ∧
      TraceContains z (value ∘ H) (Requests stmt (some canonical) signedCall.proof () H) := by
  have acc : Iff.ModelAccepted pay envelope z.length z (V2.Refine.bytes signedCall.proof.val) := by
    rw [proof_bytes]
    exact fixture
  have iff := Iff.verify_iff_model_all_interfaces (b := signedCall.proof) (s := ())
    spec alloc caller sound clean
  obtain ⟨actual,seen⟩ := iff.2.1.mpr acc
  exact ⟨actual,iff.1.mpr acc,seen⟩

variable {R I V : Type} (E : Experiment R I V 1 1 Qpriv 1)

/-- The client requests the specified keys in order and publishes the
replies from the byte oracle. Only the public prefix selects settlement.
The execution is the same function of the public output for all keys. -/
def trial (full z : Trace) (k : V2.Funds10.Sample.Keys) (s t : V2.Funds5P.State) :
    Experiment R I V 1 1 Qpriv 1 :=
  { E with
    schedule := ⟨fun _ => 0,fun _ => salt⟩
    queries := fun _ _ => requests full
    observe := fun r x log => (log.take z.length,(E.observe r x log).2)
    pool := { E.pool with vault := ⟨k.vault,false⟩ }
    build := fun pub =>
      let p := E.build pub
      { p with submit := fun view i =>
        { p.submit view i with pay, env := envelope, proof := withdrawalProof.data } }
    execution := fun out => if out.1 = z then ⟨s,t,[.spend (withdrawal k)]⟩ else ⟨s,s,[]⟩ }

theorem sample {z : Trace} {H : Exchange.Bytes → Block} (spec : SHA H)
    (alloc : VerifierAllocations) (sound : TraceSound H z)
    (clean : Iff.CleanTrace z.length z) (fixture : Fixture z)
    (fits : z.length ≤ Qpriv) (k : V2.Funds10.Sample.Keys) (s t : V2.Funds5P.State) :
    ∃ full r w, let F := trial E full z k s t
                let a : Sample R 1 Qpriv := (r,fun _ => key,w)
                a ∈ F.law.support ∧ F.trace a = full ∧ (F.out a).1 = z ∧
                (∀ b, (F.out b).1.Sublist (F.trace b)) ∧
                F.run a = ⟨s,t,[.spend (withdrawal k)]⟩ ∧
                F.matchesCall a signedCall 0 ∧
                (F.offer a 0).pay.nullifier = (publish F.schedule a.2.1).serial F.target ∧
                signedCall.actual ∧ signedCall.recorded z ∧
                TraceContains z (value ∘ H) (Requests stmt (some canonical) signedCall.proof () H) ∧
                ∀ b, (F.out b).1 = z → signedCall.logged (F.trace b) ∧
                  signedCall.recorded (F.trace b) := by
  obtain ⟨ok,recOk,seen⟩ := acceptance spec alloc sound clean fixture
  obtain ⟨full,w,run,cut,_⟩ := embed fits sound
  obtain ⟨r,hr⟩ := E.coins.support_nonempty
  let F := trial E full z k s t
  let a : Sample R 1 Qpriv := (r,fun _ => key,w)
  have sub (b) : (F.out b).1.Sublist (F.trace b) := List.take_sublist _ _
  have printed : (F.out a).1 = z := by
    change (byteRun (requests full) Qpriv [] w).take z.length = z
    rw [run,cut]
  refine ⟨full,r,w,?_,run,printed,sub,?_,⟨caller,proof_bytes,validated⟩,
    serial_eq.symm,ok,recOk,seen,?_⟩
  · apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨r,hr,?_⟩
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨fun _ => key,mem_support_uniformOfFintype _,?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w,mem_support_uniformOfFintype _,rfl⟩
  · exact ite_eq_left printed
  · intro b hb
    have incl : z.Sublist (F.trace b) := hb ▸ sub b
    have log : signedCall.logged (F.trace b) := by
      refine ⟨H,spec,?_⟩
      intro p hp
      have same : (F.trace b).lookup (keyBytes p) = some (value (H (keyBytes p))) :=
        lookup_eq_some_of_mem_consistent (byteRun_consistent _ _ _)
          (incl.subset (seen _ hp))
      have back : fromDigest (value (H (keyBytes p))) = H (keyBytes p) :=
        value_inj (fromDigest_value _)
      rw [recordedHandler,same,show syscall p = Aeneas.Std.Result.ok (H (keyBytes p)) from spec p]
      simp only [back]
    exact ⟨log,Call.recorded_of_actual ok log⟩

#print axioms acceptance
#print axioms sample
end V2.Compose.Step3
