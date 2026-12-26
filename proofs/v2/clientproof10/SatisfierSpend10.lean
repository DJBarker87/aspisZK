import Satisfier10
import compose.NonVacuity
import compose.Visible

noncomputable section
namespace V2.ClientProof.SatisfierSpend10
open PMF Sound Sound.Geom Sound.IOP Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Coupling Coupling.Twelve Coupling.Fourteen Coupling.Fourteen.Adaptive
open Coupling.Fifteen AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof ByteRun9 RealWallet10 RealWitness10
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open V2.Funds2.RuntimeRows24 (AdoptedV1SdkRows24)
open V2.Funds10 (HistoryW24)
open V2.ClientProof.Satisfier10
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
attribute [local irreducible] V2.Sound.RO.Exchange.byteRun

/-! ### A client whose output depends on the oracle answers

`askSeqV i key fin upd n r a` asks `key (r-1)`, ..., `key 0` in this order, threading an
accumulator through the answers, and then makes `n` payment requests; the final output
distribution is `fin` of the accumulator. -/

def askSeqV {I V α : Type} (i : I) (key : ℕ → Bytes) (fin : α → PMF V) (upd : α → Digest → α)
    (n : ℕ) : (r : ℕ) → α → Wire.Client I V n r
  | 0, a => payAll i (fin a) n
  | r+1, a => .ask (key r) fun d => askSeqV i key fin upd n r (upd a d)

def accAfter {α : Type} (H : Bytes → Digest) (key : ℕ → Bytes) (upd : α → Digest → α) :
    ℕ → α → α
  | 0, a => a
  | r+1, a => accAfter H key upd r (upd a (H (key r)))

attribute [irreducible] askSeqV

theorem drive_askSeqV {I V α : Type} (H : MultiRho3.Hash) (a : Coupling.Fifteen.Client.Hooks I)
    (other : Retry5.Output → Wire.Result) (i : I) (key : ℕ → Bytes) (fin : α → PMF V)
    (upd : α → Digest → α) (n : ℕ) :
    ∀ (r : ℕ) (a0 : α) (tr : Trace) (qs : List I) (s : Fin n → Digest) (d : Coupling.Fifteen.Client.Disk),
      Coupling.Fifteen.Client.drive H a other (SimSound3.record (askSeqV i key fin upd n r a0) tr qs) s d =
        (fin (accAfter H key upd r a0)).map fun x =>
          ((List.range r).map (fun j => (key j, H (key j))) ++ tr, List.replicate n i ++ qs, x) := by
  intro r
  induction r with
  | zero =>
    intro a0 tr qs s d
    have := drive_payAll H a other i (fin a0) n tr qs s d
    simpa [askSeqV, accAfter] using this
  | succ r ih =>
    intro a0 tr qs s d
    simp only [askSeqV, SimSound3.record, Coupling.Fifteen.Client.drive, ih, accAfter]
    congr 1
    funext x
    simp [List.range_succ, List.append_assoc]

theorem oracleRun_key (H : Bytes → Digest) (key : ℕ → Bytes) :
    ∀ n l, oracleRun (fun m _ => key m) H n l =
      (List.range n).map (fun j => (key j, H (key j))) ++ l := by
  intro n
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    simp [oracleRun, ih, List.range_succ, List.append_assoc]

theorem covers_key (U : Finset Bytes) (key : ℕ → Bytes) (hb : ∀ m, key m ∈ U) :
    ∀ n l, CoversUser U (fun m _ => key m) n l := by
  intro n
  induction n with
  | zero => intro l; trivial
  | succ n ih =>
    intro l
    rw [CoversUser]
    exact ⟨hb n, fun d => ih _⟩

theorem accAfter_last (H : Bytes → Digest) (key : ℕ → Bytes) :
    ∀ r (b : Digest), accAfter H key (fun _ d => d) (r+1) b = H (key 0) := by
  intro r
  induction r with
  | zero => intro b; rfl
  | succ r ih => intro b; rw [accAfter, ih]

/-! ### The composed theorem with a serial reduction

`v2_composed_security_real_wallet` asks for `E.Reduction t`, whose `reads` field equates the
whole 20-limb candidate with `opening w`. The same proof gives the theorem for
`E.SerialReduction t` and `E.GamesFor A` (the interface of `compose_of_serial_sim`). -/

section Serial
variable {I V : Type} {h m Q k : ℕ}
  (E : Experiment (Fin nMax → Digest) I V h m Q k)
  (args : Keys h → I → Args)
  (honest : ClientProof.HonestInputPrecondition10 (fun x => (E.plan x).family) args Qpriv)
  (extra : Keys h → Finset Bytes)
  (lo hi : SharedLoPoints) (otherOut : Retry5.Output → Wire.Result)
  (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
  (w : AspisV2Client.f5w24_prover.WorkerScratch24)

/-- AUDITFIX F8: since `v2_composed_security_real_wallet` itself now takes `SerialReduction` and
`GamesFor`, this statement coincides with it; the name is kept for the records that cite it. -/
theorem v2_composed_security_real_wallet_serial {t : ℕ}
    (rt : E.Runtime) (A : E.SerialReduction t) (games : E.GamesFor A)
    (plans : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution E (tableOf E args honest extra)
      (fun x z => Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
        (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf E args honest extra x z) mode (supplyOf w) (cb x z)) :
    E.Security t := by
  have hmarg := real_wallet_marginal_close10 E args honest extra lo hi otherOut io mode w plans cb
    exec alloc published
  exact compose_of_serial_sim E verifier_checked prover_checked rt A games
    (fun s => exec.observe_sublist s.1 s.2.1 (E.trace s)) hmarg

end Serial

/-! ### Spend instance

The source experiment: the wallet client asks the keys of `full` (newest first, as
`byteRun` does) and then submits `Npriv` payment requests; its output is the answer to
`key 0`. `Linked.Withdrawal.trial` turns it into the experiment in which the pinned
withdrawal is settled exactly when the published trace equals `full`. -/

section Spend
variable (P : Pool) (sched : Schedule 1 1) (acc : V2.Funds10.Sample.Keys)
  (s0 s1 : V2.Funds5P.State) (o0 : Offer) (full : Trace) (b : Bytes)

/-- The key asked at call index `n`: `full[n]`, or the empty string past the end. -/
def keyAt (n : ℕ) : Bytes := if h : n < full.length then (full[n]'h).1 else []

def S1 : Experiment (Fin nMax → Digest) Unit Digest 1 1 Qpriv 1 where
  coins := V2.ZK3.uniformOfFintype (Fin nMax → Digest)
  schedule := sched
  build := fun _ =>
    { family := fun _ => realPay
      client := askSeqV () (keyAt full) (fun d : Digest => PMF.pure d) (fun _ d => d) Npriv Qpriv 0
      submit := fun _ _ => { o0 with proof := b } }
  queries := fun _ _ => fun n _ => keyAt full n
  observe := fun _ _ log => (log, List.replicate Npriv (), (log.lookup (keyAt full 0)).getD 0)
  pool := P
  execution := fun _ => ⟨s0, s0, []⟩
  target := 0

def D1 : Linked.Withdrawal (Fin nMax → Digest) Unit Digest :=
  ⟨S1 P sched s0 o0 full b, acc, s0, s1, fun out => out.1 = full⟩

def E1 : Experiment (Fin nMax → Digest) Unit Digest 1 1 Qpriv 1 :=
  (D1 P sched acc s0 s1 o0 full b).trial

def extra1 : Keys 1 → Finset Bytes := fun _ => insert [] (full.map Prod.fst).toFinset

theorem keyAt_mem (x : Keys 1) (n : ℕ) : keyAt full n ∈ extra1 full x := by
  unfold keyAt extra1
  split
  · rename_i h
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩))
  · exact Finset.mem_insert_self _ _

theorem honest1 : ClientProof.HonestInputPrecondition10
    (fun x : Keys 1 => (E1 P sched acc s0 s1 o0 full b).plan x |>.family) (args0) Qpriv where
  valid _ _ := realValid
  fields_match _ _ := realFields_eq
  correct_tree _ _ := realCorrectTree
  budget := qpriv_le_rMax
  fingerprints _ _ := rfl

theorem lookup_head (H : Bytes → Digest) (key : ℕ → Bytes) (n : ℕ) (hn : 0 < n) (l : Trace) :
    (((List.range n).map (fun j => (key j, H (key j))) ++ l).lookup (key 0)).getD 0 = H (key 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [List.range_succ_eq_map]
  simp

theorem accAfter_pos (H : Bytes → Digest) (key : ℕ → Bytes) (n : ℕ) (hn : 0 < n) (b : Digest) :
    accAfter H key (fun _ d => d) n b = H (key 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact accAfter_last H key m b

theorem exec1 {hooks : ∀ x, MultiRho3.Randomness (tableOf (E1 P sched acc s0 s1 o0 full b)
        args0 (honest1 P sched acc s0 s1 o0 full b) (extra1 full) x) nMax → Client.Hooks Unit}
    {otherOut : Retry5.Output → Wire.Result} :
    RealWalletExecution (E1 P sched acc s0 s1 o0 full b)
      (tableOf (E1 P sched acc s0 s1 o0 full b) args0 (honest1 P sched acc s0 s1 o0 full b)
        (extra1 full)) hooks otherOut where
  coins_uniform := rfl
  queries_covered := fun s x => covers_key _ (keyAt full)
    (fun n => table_mem _ _ _ _ _ _ _ x (keyAt_mem full x n)) Qpriv []
  observe_eq_drive := by
    intro x z
    have hq : (E1 P sched acc s0 s1 o0 full b).queries z.2 x = fun n _ => keyAt full n := rfl
    have hc : ((E1 P sched acc s0 s1 o0 full b).plan x).client =
        askSeqV () (keyAt full) (fun d : Digest => PMF.pure d) (fun _ d => d) Npriv Qpriv 0 := rfl
    have ho : ∀ r x l, (E1 P sched acc s0 s1 o0 full b).observe r x l =
        (l, List.replicate Npriv (), (l.lookup (keyAt full 0)).getD 0) := fun _ _ _ => rfl
    rw [hq, hc, drive_askSeqV, PMF.pure_map, ho, oracleRun_key]
    have hpos : 0 < Qpriv := by unfold Qpriv; positivity
    rw [accAfter_pos _ _ _ hpos, lookup_head _ _ _ hpos]
    simp
  observe_sublist := fun _ _ log => List.Sublist.refl log

theorem rt1 (sdk : AdoptedV1SdkRows24 P.pid P.sys P.cb P.rb P.cl)
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (hist : HistoryW24 P.pid P.sys ⟨acc.vault, false⟩ P.cb P.cl s0 s1
      [(D1 P sched acc s0 s1 o0 full b).event])
    (vis : ∃ (id : V2.Funds5.PK) (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo),
      Linked.Withdrawal.VisibleAt (D1 P sched acc s0 s1 o0 full b) id accounts b full) :
    (E1 P sched acc s0 s1 o0 full b).Runtime := by
  obtain ⟨vid, vacc, H, spec, hexec, hv⟩ := vis
  refine ⟨sdk, valloc, ?_, fun _ _ => (vid, vacc), ?_, ?_⟩
  · intro s
    by_cases h : ((E1 P sched acc s0 s1 o0 full b).out s).1 = full
    · have : (E1 P sched acc s0 s1 o0 full b).run s = ⟨s0, s1, [(D1 P sched acc s0 s1 o0 full b).event]⟩ := ite_eq_left h
      rw [this]
      exact hist
    · have : (E1 P sched acc s0 s1 o0 full b).run s = ⟨s0, s0, []⟩ := ite_eq_right h
      rw [this]
      exact .nil s0
  · intro s q hq
    by_cases h : ((E1 P sched acc s0 s1 o0 full b).out s).1 = full
    · have hrun : (E1 P sched acc s0 s1 o0 full b).run s =
          ⟨s0, s1, [(D1 P sched acc s0 s1 o0 full b).event]⟩ := ite_eq_left h
      have hq' : q = V2.Funds10.Sample.withdrawal acc := by
        have := hq
        unfold Experiment.spends at this
        rw [hrun] at this
        simpa [V2.Funds10.logOf, V2.Funds10.queries, Linked.Withdrawal.event, D1] using this
      subst hq'
      exact hexec
    · have hrun : (E1 P sched acc s0 s1 o0 full b).run s = ⟨s0, s0, []⟩ := ite_eq_right h
      unfold Experiment.spends at hq
      rw [hrun] at hq
      simp [V2.Funds10.logOf] at hq
  · intro s q hq c hinv hact
    by_cases h : ((E1 P sched acc s0 s1 o0 full b).out s).1 = full
    · have hrun : (E1 P sched acc s0 s1 o0 full b).run s =
          ⟨s0, s1, [(D1 P sched acc s0 s1 o0 full b).event]⟩ := ite_eq_left h
      have hq' : q = V2.Funds10.Sample.withdrawal acc := by
        have := hq
        unfold Experiment.spends at this
        rw [hrun] at this
        simpa [V2.Funds10.logOf, V2.Funds10.queries, Linked.Withdrawal.event, D1] using this
      subst hq'
      obtain ⟨hcaller, hbytes, hcalls⟩ := hv c hinv hact
      refine ⟨0, ⟨hcaller, hbytes, Linked.validated⟩, ?_⟩
      have e : (D1 P sched acc s0 s1 o0 full b).source.trace s = full := h
      exact Linked.Withdrawal.logged_of_visible (D1 P sched acc s0 s1 o0 full b) spec s
        (by rw [e]) hcalls
    · have hrun : (E1 P sched acc s0 s1 o0 full b).run s = ⟨s0, s0, []⟩ := ite_eq_right h
      unfold Experiment.spends at hq
      rw [hrun] at hq
      simp [V2.Funds10.logOf] at hq

/-- Joint satisfier with one honest spend in the pool history. -/
theorem spend_security
    (sdk : AdoptedV1SdkRows24 P.pid P.sys P.cb P.rb P.cl)
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (hist : HistoryW24 P.pid P.sys ⟨acc.vault, false⟩ P.cb P.cl s0 s1
      [(D1 P sched acc s0 s1 o0 full b).event])
    (vis : ∃ (id : V2.Funds5.PK) (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo),
      Linked.Withdrawal.VisibleAt (D1 P sched acc s0 s1 o0 full b) id accounts b full)
    (crypto : (E1 P sched acc s0 s1 o0 full b).GamesFor (D1 P sched acc s0 s1 o0 full b).reduction)
    (lo hi : SharedLoPoints) (clo chi : AspisV2Client.f5w24_prover.SharedLoPoints)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (hash : AspisV2Client.f5w24_prover.Host) (otherOut : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected) :
    (E1 P sched acc s0 s1 o0 full b).Security 256 := by
  refine v2_composed_security_real_wallet_serial (E1 P sched acc s0 s1 o0 full b) args0
    (honest1 P sched acc s0 s1 o0 full b) (extra1 full) lo hi otherOut io mode w
    (rt1 P sched acc s0 s1 o0 full b sdk valloc hist vis)
    (D1 P sched acc s0 s1 o0 full b).reduction crypto
    (fun _ _ _ _ _ => PMF.pure fun _ p _ =>
      ⟨fun _ => 0, List.finRange (Fourteen.Worker.count p), List.mem_finRange⟩)
    (fun x z => ⟨clo, chi, hash, fun _ _ _ _ _ =>
      idealSubmit (oracleOf (E1 P sched acc s0 s1 o0 full b) args0
        (honest1 P sched acc s0 s1 o0 full b) (extra1 full) x z) (Workspace.fresh w)⟩)
    (exec1 P sched acc s0 s1 o0 full b) alloc ?_
  intro x z j s d i plan
  exact idealSubmit_published _ _ _ plan

/-- The spend branch is reachable: when `full` is the answer list of the keys it names
(the embedding that `Step3.embed` supplies from a sound trace), the sample with these
answers, any wallet coins and any key lies in the support of `E1.law`, and its settlement
is the withdrawal. -/
theorem spend_reachable (w : Fin Qpriv → Digest)
    (tape : byteRun (fun n _ => keyAt full n) Qpriv [] w = full) :
    ∃ s ∈ (E1 P sched acc s0 s1 o0 full b).law.support,
      (E1 P sched acc s0 s1 o0 full b).run s =
        ⟨s0, s1, [(D1 P sched acc s0 s1 o0 full b).event]⟩ := by
  obtain ⟨r, hr⟩ := (V2.ZK3.uniformOfFintype (Fin nMax → Digest)).support_nonempty
  let x : Keys 1 := Classical.choice inferInstance
  refine ⟨(r, x, w), ?_, ite_eq_left ?_⟩
  · apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨r, hr, ?_⟩
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨x, V2.ZK.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, V2.ZK.mem_support_uniformOfFintype _, rfl⟩
  · exact tape

/-! ### The strong `Reduction` field

`E.Reduction t` is `E.SerialReduction t` plus `reads`: for every authorised, extracted, fresh
run, the whole 20-limb candidate equals `opening w`. `Linked.Withdrawal.reduction` gives
`serialEq` only. `nf` compresses 20 limbs to 10, so equality of nullifiers does not give
equality of inputs (`nf_not_injective`), and `reads` for the withdrawal fixture states that the
witness the extractor returns for the 65,372 proof bytes opens to the wallet's key and salt.
No record in the repository proves that. -/

theorem nf_not_injective : ¬ Function.Injective V2.Redirect.nf := by
  intro h
  have hle := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
  have hp : 1 < V2.Sound.p := by unfold V2.Sound.p; norm_num
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hp (by norm_num)))

/-- Exactly what `Reduction.reads` adds to `serialEq` for the literal programs of
`Linked.Withdrawal.reduction`. -/
def OpensLiteral : Prop :=
  ∀ s q i w, (E1 P sched acc s0 s1 o0 full b).authorised s q i →
    (E1 P sched acc s0 s1 o0 full b).extracted s i w →
    Live.fresh ((E1 P sched acc s0 s1 o0 full b).plan s.2.1).family
      (projectView ((E1 P sched acc s0 s1 o0 full b).out s))
      ((E1 P sched acc s0 s1 o0 full b).offer s i) →
    V2.Compose.Experiment.candidate (fun _ _ => Linked.literal Linked.key) (fun _ _ => Linked.literal Linked.salt)
      s i = V2.Redirect.opening w

def strongReduction (opens : OpensLiteral P sched acc s0 s1 o0 full b) :
    (E1 P sched acc s0 s1 o0 full b).Reduction 256 where
  code := fun _ _ => Linked.literal Linked.key
  salt := fun _ _ => Linked.literal Linked.salt
  cost := fun _ _ => Nat.le_refl _
  reads := opens

/-- The theorem as stated (strong `Reduction`), conditional on `OpensLiteral`. -/
theorem spend_security_strong
    (sdk : AdoptedV1SdkRows24 P.pid P.sys P.cb P.rb P.cl)
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (hist : HistoryW24 P.pid P.sys ⟨acc.vault, false⟩ P.cb P.cl s0 s1
      [(D1 P sched acc s0 s1 o0 full b).event])
    (vis : ∃ (id : V2.Funds5.PK) (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo),
      Linked.Withdrawal.VisibleAt (D1 P sched acc s0 s1 o0 full b) id accounts b full)
    (opens : OpensLiteral P sched acc s0 s1 o0 full b)
    (crypto : (E1 P sched acc s0 s1 o0 full b).CryptoAssumptionsD1 256)
    (lo hi : SharedLoPoints) (clo chi : AspisV2Client.f5w24_prover.SharedLoPoints)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (hash : AspisV2Client.f5w24_prover.Host) (otherOut : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected) :
    (E1 P sched acc s0 s1 o0 full b).Security 256 := by
  refine v2_composed_security_real_wallet_opening (E1 P sched acc s0 s1 o0 full b) args0
    (honest1 P sched acc s0 s1 o0 full b) (extra1 full) lo hi otherOut io mode w
    (rt1 P sched acc s0 s1 o0 full b sdk valloc hist vis)
    (strongReduction P sched acc s0 s1 o0 full b opens) crypto
    (fun _ _ _ _ _ => PMF.pure fun _ p _ =>
      ⟨fun _ => 0, List.finRange (Fourteen.Worker.count p), List.mem_finRange⟩)
    (fun x z => ⟨clo, chi, hash, fun _ _ _ _ _ =>
      idealSubmit (oracleOf (E1 P sched acc s0 s1 o0 full b) args0
        (honest1 P sched acc s0 s1 o0 full b) (extra1 full) x z) (Workspace.fresh w)⟩)
    (exec1 P sched acc s0 s1 o0 full b) alloc ?_
  intro x z j s d i plan
  exact idealSubmit_published _ _ _ plan

end Spend

#print axioms drive_askSeqV
#print axioms v2_composed_security_real_wallet_serial
#print axioms V2.ClientProof.SatisfierSpend10.spend_security
#print axioms V2.ClientProof.SatisfierSpend10.exec1
#print axioms V2.ClientProof.SatisfierSpend10.rt1
#print axioms V2.ClientProof.SatisfierSpend10.spend_reachable
#print axioms V2.ClientProof.SatisfierSpend10.nf_not_injective
#print axioms V2.ClientProof.SatisfierSpend10.spend_security_strong
#print axioms V2.ClientProof.SatisfierSpend10.honest1
#print axioms V2.ClientProof.SatisfierSpend10.strongReduction
end V2.ClientProof.SatisfierSpend10
