import RealWalletCoupling10
import RealWithdrawalWitness10
import compose.Linked

noncomputable section
namespace V2.ClientProof.Satisfier10
open PMF Sound Sound.Geom Sound.IOP Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Coupling Coupling.Twelve Coupling.Fourteen Coupling.Fourteen.Adaptive
open Coupling.Fifteen AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof ByteRun9 RealWallet10 RealWitness10
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open V2.Funds2.RuntimeRows24 (AdoptedV1SdkRows24)
open V2.Funds10 (HistoryW24)
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual
  v2Geometry V2.Cost2.v2EquivF_comp
  Fifteen.table Fourteen.Adaptive.oracle Twelve.payment
  Runtime.witness Runtime.input Runtime.execution Client.drive
  V2Model.Live.simCampaign

/-! ## A joint satisfier for the premises of `v2_composed_security_real_wallet`

For the real V2-PIN-5 withdrawal witness `realPay`/`realArgs`, one concrete
`Experiment`, one `Runtime`, one `Reduction`, one `RealWalletExecution`, a concrete
`Runtime.Callbacks` with a discharged `DurablePublicationContract`, and the pinned
`HonestInputPrecondition10` are built together and fed to the theorem itself.

What the instance is (and is not):
* The wallet client is a fixed script of `Npriv` payment requests followed by `Qpriv`
  oracle asks of one fixed string `k0`; its output does not depend on the prover
  results, so `Client.drive` is a point mass for every oracle table and every plan
  distribution (this is what `RealWalletExecution.observe_eq_drive` forces).
* The pool execution is the empty history, so the spend-dependent obligations
  (`Runtime.replay`, `Reduction.reads`) hold vacuously. No spend is exercised.
* Named premises kept as hypotheses of `satisfier_security`: the adopted SDK rows
  `AdoptedV1SdkRows24`, `VerifierAllocations` (the `JointExternalAgreement24` field was
  removed with the unified externals, see UNIFY10.md),
  `CryptoAssumptionsD1 256`, and the honest-device allocations
  `HonestDeviceAllocations10` (`WorkerScratch24.new` depends on the opaque constant
  `alloc.vec.Vec.try_reserve_exact`, so allocation success does not follow from
  definitions). The pool, schedule, initial state, offer, `SharedLoPoints` values,
  host record, `otherOut`, storage and mode are free values: the premises hold for
  every choice of them.
* Discharged here, with no new axiom: `HonestInputPrecondition10` (on `realPay`/`realArgs`,
  with `Qpriv ≤ rMax`), `Experiment.Runtime` (empty history), `Experiment.Reduction`
  (vacuous `reads`), `RealWalletExecution` (all four fields) and
  `DurablePublicationContract` (an explicit `Submit` callback, `idealSubmit`). -/

def k0 : Bytes := []

def payAll {I V : Type} (i : I) (v : PMF V) : (n : ℕ) → Wire.Client I V n 0
  | 0 => .done v
  | n+1 => .pay i fun _ => payAll i v n

def askAll {I V : Type} (i : I) (v : PMF V) (b : Bytes) (n : ℕ) : (r : ℕ) → Wire.Client I V n r
  | 0 => payAll i v n
  | r+1 => .ask b fun _ => askAll i v b n r

theorem drive_payAll {I V : Type} (H : MultiRho3.Hash) (a : Coupling.Fifteen.Client.Hooks I)
    (other : Retry5.Output → Wire.Result) (i : I) (v : PMF V) :
    ∀ (n : ℕ) (tr : Trace) (qs : List I) (s : Fin n → Digest) (d : Coupling.Fifteen.Client.Disk),
      Coupling.Fifteen.Client.drive H a other (SimSound3.record (payAll i v n) tr qs) s d =
        v.map fun x => (tr, List.replicate n i ++ qs, x) := by
  intro n
  induction n with
  | zero =>
    intro tr qs s d
    simp [payAll, SimSound3.record, Coupling.Fifteen.Client.drive]
  | succ n ih =>
    intro tr qs s d
    simp only [payAll, SimSound3.record, Coupling.Fifteen.Client.drive, ih, PMF.bind_const]
    congr 1
    funext x
    simp [List.replicate_succ', List.append_assoc]

theorem drive_askAll {I V : Type} (H : MultiRho3.Hash) (a : Coupling.Fifteen.Client.Hooks I)
    (other : Retry5.Output → Wire.Result) (i : I) (v : PMF V) (b : Bytes) (n : ℕ) :
    ∀ (r : ℕ) (tr : Trace) (qs : List I) (s : Fin n → Digest) (d : Coupling.Fifteen.Client.Disk),
      Coupling.Fifteen.Client.drive H a other (SimSound3.record (askAll i v b n r) tr qs) s d =
        v.map fun x => (List.replicate r (b, H b) ++ tr, List.replicate n i ++ qs, x) := by
  intro r
  induction r with
  | zero =>
    intro tr qs s d
    simpa [askAll] using drive_payAll H a other i v n tr qs s d
  | succ r ih =>
    intro tr qs s d
    simp only [askAll, SimSound3.record, Coupling.Fifteen.Client.drive, ih]
    congr 1
    funext x
    simp [List.replicate_succ', List.append_assoc]

attribute [irreducible] payAll askAll

theorem oracleRun_const (H : Bytes → Digest) (b : Bytes) :
    ∀ n l, oracleRun (fun _ _ => b) H n l = List.replicate n (b, H b) ++ l := by
  intro n
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    simp [oracleRun, ih, List.replicate_succ', List.append_assoc]

theorem covers_const (U : Finset Bytes) (b : Bytes) (hb : b ∈ U) :
    ∀ n l, CoversUser U (fun _ _ => b) n l := by
  intro n
  induction n with
  | zero => intro l; trivial
  | succ n ih =>
    intro l
    rw [CoversUser]
    exact ⟨hb, fun d => ih _⟩

theorem qpriv_le_rMax : Qpriv ≤ Coupling.Twelve.rMax := by
  unfold Coupling.Twelve.rMax Qpriv
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

section Instance
variable (P : Pool) (sched : Schedule 1 1) (s0 : V2.Funds5P.State) (o0 : Offer)

def E0 : Experiment (Fin nMax → Digest) Unit Unit 1 1 Qpriv 1 where
  coins := V2.ZK3.uniformOfFintype (Fin nMax → Digest)
  schedule := sched
  build := fun _ =>
    { family := fun _ => realPay
      client := askAll () (PMF.pure ()) k0 Npriv Qpriv
      submit := fun _ _ => o0 }
  queries := fun _ _ => fun _ _ => k0
  observe := fun _ _ log => (log, List.replicate Npriv (), ())
  pool := P
  execution := fun _ => ⟨s0, s0, []⟩
  target := 0

def args0 : Keys 1 → Unit → Args := fun _ _ => realArgs
def extra0 : Keys 1 → Finset Bytes := fun _ => {k0}

theorem honest0 : ClientProof.HonestInputPrecondition10
    (fun x : Keys 1 => (E0 P sched s0 o0).plan x |>.family) (args0) Qpriv where
  valid _ _ := realValid
  fields_match _ _ := realFields_eq
  correct_tree _ _ := realCorrectTree
  budget := qpriv_le_rMax
  fingerprints _ _ := rfl

theorem rt0 (sdk : AdoptedV1SdkRows24 P.pid P.sys P.cb P.rb P.cl)
    (valloc : V2.Refine.Rev.VerifierAllocations) : (E0 P sched s0 o0).Runtime := by
  refine ⟨sdk, valloc, fun _ => HistoryW24.nil _,
    fun _ _ => (P.pid, Aeneas.Std.Slice.from [] (by simp)), ?_, ?_⟩
  · intro s q hq
    exact absurd hq (by simp [Experiment.spends, Experiment.run, E0, V2.Funds10.logOf])
  · intro s q hq
    exact absurd hq (by simp [Experiment.spends, Experiment.run, E0, V2.Funds10.logOf])

/-- AUDITFIX F8: the reduction of the toy experiment is a `SerialReduction` (no `reads` field);
both its `serialEq` is vacuous because the pool history is empty. -/
def A0 : (E0 P sched s0 o0).SerialReduction 256 where
  code := fun _ _ => Linked.literal Linked.key
  salt := fun _ _ => Linked.literal Linked.salt
  cost := fun _ _ => Nat.le_refl _
  serialEq := by
    intro s q i w hauth
    exact absurd hauth.1 (by simp [Experiment.spends, Experiment.run, E0, V2.Funds10.logOf])


theorem table_mem {K I V : Type} {r : ℕ}
    (e : Fin orderF ≃ F) (π : Equiv.Perm Observer.Expansion) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (valid : (x : K) → (j : I) → ValidTrace (Payment.Pin3.relation (Wire.statement (pay x j)).statement D))
    (client : K → Wire.Client I V nMax r) (extra : K → Finset Bytes) (x : K) {b : Bytes}
    (hb : b ∈ extra x) : b ∈ Fifteen.table e π D pay valid client extra x := by
  unfold Fifteen.table
  exact (Coupling.R3.available _).choose_spec.1 (Finset.mem_union_right _ hb)

theorem k0_mem (x : Keys 1) :
    k0 ∈ tableOf (E0 P sched s0 o0) args0 (honest0 P sched s0 o0) extra0 x :=
  table_mem _ _ _ _ _ _ _ x (Finset.mem_singleton_self k0)

end Instance

/-! ### Ideal submit callback: discharges `DurablePublicationContract` -/

section IdealSubmit
open ClientProof.Driver
open ClientProof.Dispatch (Ready whole sweepJob)

/-- The reply for a ready job is the whole sweep buffer; any other request is rejected. -/
def idealSubmit (H : MultiRho3.Hash) (alloc : Dispatch.Allocation) : Submit :=
  fun _ t bytes salt' =>
    if hx : ∃ (p : Coupling.Fourteen.Worker.Phase) (salt : ClientProof.Interval.Seed)
        (_ : Ready H (alloc p bytes salt) bytes salt),
        Coordinator.tag p = t ∧ salt.to_slice = salt' then
      .ok (.Ok (whole H _ _ _ hx.choose_spec.choose_spec.choose))
    else .ok (.Err .Rejected)

theorem tag_injective {p q : Coupling.Fourteen.Worker.Phase} (h : Coordinator.tag p = Coordinator.tag q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem idealSubmit_published (H : MultiRho3.Hash) (alloc : Dispatch.Allocation)
    (commit : AspisV2Client.f5w24_prover.wallet_driver.Selected) (plan : Coupling.Fourteen.Worker.Plan) :
    Published H alloc commit (idealSubmit H alloc) plan := by
  intro p bytes salt h
  have hx : ∃ (p' : Coupling.Fourteen.Worker.Phase) (salt' : ClientProof.Interval.Seed)
      (h' : Ready H (alloc p' bytes salt') bytes salt'),
      Coordinator.tag p' = Coordinator.tag p ∧ salt'.to_slice = salt.to_slice :=
    ⟨p, salt, h, rfl, rfl⟩
  have key : ∀ (p' : Coupling.Fourteen.Worker.Phase) (salt' : ClientProof.Interval.Seed)
      (h' : Ready H (alloc p' bytes salt') bytes salt'),
      Coordinator.tag p' = Coordinator.tag p → salt'.to_slice = salt.to_slice →
      whole H _ _ _ h' = whole H _ _ _ h := by
    intro p' salt' h' ht hs
    obtain rfl := tag_injective ht
    have hsalt : salt' = salt := by
      refine (Aeneas.Std.Array.eq_iff _ _).mpr ?_
      have := (Aeneas.Std.Slice.eq_iff _ _).mp hs
      simpa [Aeneas.Std.Array.to_slice, Aeneas.Std.Slice.from_val] using this
    subst hsalt
    rfl
  have same : whole H _ _ _ hx.choose_spec.choose_spec.choose = whole H _ _ _ h :=
    key _ _ _ hx.choose_spec.choose_spec.choose_spec.1 hx.choose_spec.choose_spec.choose_spec.2
  refine ⟨whole H _ _ _ h, ?_, ?_⟩
  · simp only [idealSubmit, hx, same, dite_true]
  · exact (Dispatch.deliver H _ bytes salt h (plan p (sweepJob H _ _ _ h))).symm

end IdealSubmit

/-- Joint satisfier. All premises of `v2_composed_security_real_wallet` are built for one
experiment on the real withdrawal witness; the conclusion is the theorem's own. -/
theorem satisfier_security
    (P : Pool) (sched : Schedule 1 1) (s0 : V2.Funds5P.State) (o0 : Offer)
    (sdk : AdoptedV1SdkRows24 P.pid P.sys P.cb P.rb P.cl)
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (crypto : (E0 P sched s0 o0).GamesFor (A0 P sched s0 o0))
    (lo hi : SharedLoPoints) (clo chi : AspisV2Client.f5w24_prover.SharedLoPoints)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (hash : AspisV2Client.f5w24_prover.Host) (otherOut : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected) :
    (E0 P sched s0 o0).Security 256 := by
  refine v2_composed_security_real_wallet (E0 P sched s0 o0) args0 (honest0 P sched s0 o0)
    extra0 lo hi otherOut io mode w (rt0 P sched s0 o0 sdk valloc) (A0 P sched s0 o0) crypto
    (fun _ _ _ _ _ => PMF.pure fun _ p _ =>
      ⟨fun _ => 0, List.finRange (Fourteen.Worker.count p), List.mem_finRange⟩)
    (fun x z => ⟨clo, chi, hash, fun _ _ _ _ _ =>
      idealSubmit (oracleOf (E0 P sched s0 o0) args0 (honest0 P sched s0 o0) extra0 x z)
        (Workspace.fresh w)⟩)
    ?_ alloc ?_
  · exact
    { coins_uniform := rfl
      queries_covered := fun s x => covers_const _ k0 (k0_mem P sched s0 o0 x) Qpriv []
      observe_eq_drive := by
        intro x z
        have hq : (E0 P sched s0 o0).queries z.2 x = fun _ _ => k0 := rfl
        have hc : ((E0 P sched s0 o0).plan x).client = askAll () (PMF.pure ()) k0 Npriv Qpriv := rfl
        rw [hq, oracleRun_const, hc, drive_askAll, PMF.pure_map]
        have ho : ∀ r x l, (E0 P sched s0 o0).observe r x l = (l, List.replicate Npriv (), ()) :=
          fun _ _ _ => rfl
        rw [ho]
        simp only [List.append_nil]
      observe_sublist := fun _ _ log => List.Sublist.refl log }
  · intro x z j s d i plan
    exact idealSubmit_published _ _ _ plan

#print axioms satisfier_security
end V2.ClientProof.Satisfier10
