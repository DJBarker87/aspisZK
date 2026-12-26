import Native
import SettlementExpiry6

noncomputable section
namespace V2.JointWitness
open Aeneas Aeneas.Std
open Sound.RO Sound.RO.Exchange Sound.IOP Sound.RO.Exchange.Strict.Run
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model V2Model.Bridge
open Funds.BoundedCollision Funds.MerkleForest24 Funds.UtxoConservation24
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10 Funds11 Funds11.NonVacuity
open Funds12 Funds12.Step3Discharge Refine.Rev
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
attribute [local irreducible] byteRun

open Funds3.WholeDispatch24
/-- Local input facts about a single executed SPL terminal instruction.
The caller supplies the verifier account slice and the logged calls. -/
structure Terminal (p sys token : PK) (sv : SplVaultSpec24) (initial : Copy)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (s t : State) (q : Query) (full : Trace) where
  a : Slice AspisV2Pool.solana_account_info.AccountInfo
  ix : Slice U8
  top : AspisV2Pool.processor.process_instruction p a ix = .ok (.Ok ())
  magic : classifyPoolMagic ix = .asq2
  entry : AccountsMatchState24 cb cl s a
  link : ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
    SplTerminalW24Link24 p token sys sv initial s t a ix r (.spend q)
  lane : ∀ exec : Asq2Execution24 p cb cl s t q, exec.lane.lane_id.val = 3
  id : PK
  acc : Slice AspisV2.solana_account_info.AccountInfo
  accepted : AcceptedW24On p q id acc
  unique : ∀ k v, AcceptedW24On p q k v → v = acc
  forward : ∀ (exec : Asq2Execution24 p cb cl s t q)
    (v : Slice AspisV2.solana_account_info.AccountInfo), Forwarded exec.a exec.layout v → v = acc
  logged : ∀ c, InvokedOn id acc q c → c.actual → c.logged full

namespace Terminal
variable {p sys token sv initial cb cl s t q full}
  (r : Terminal p sys token sv initial cb cl s t q full)

def call := (invokedOn_of_acceptedOn r.accepted).choose

theorem invoked : InvokedOn r.id r.acc q r.call ∧ r.call.actual :=
  (invokedOn_of_acceptedOn r.accepted).choose_spec

theorem recorded : r.call.recorded full :=
  Call.recorded_of_actual r.invoked.2 (r.logged _ r.invoked.1 r.invoked.2)

include r in
theorem step (inc : PK) :
    processAtPhysicalW24 p sys (.spl token sys inc sv initial) cb cl s t (.spend q) :=
  ⟨rfl, r.a, r.ix, r.top, r.entry, by rw [r.magic]; exact r.link⟩

theorem valid (cons : Refine.Fwd8.TraceConsistent full) :
    Payment.validate (offerOfCall r.call).pay = some (offerOfCall r.call).pay.toStatement :=
  (canonical_offer_of_acceptedOn (acceptedW24_of_acceptedW24On r.accepted)
    r.invoked.1 cons r.recorded).2.2

theorem authorise {E : Experiment Coins Unit Sound.RO.Digest 1 1 Qpriv 2} (b : TrialSample)
    (i : Fin 2) (pid : E.pool.pid = p) (cell : E.pool.cb = cb) (lam : E.pool.cl = cl)
    (mem : q ∈ E.spends b) (offer : E.offer b i = offerOfCall r.call)
    (trace : E.trace b = full) (cons : Refine.Fwd8.TraceConsistent full) :
    Asq2ExecutedCallAuth24 E b s t q i := by
  subst p cb cl
  have h := acceptedW24_of_acceptedW24On r.accepted
  refine ⟨mem,h,fun exec ver v vec c _ fwd _ run deref atV _ => ?_⟩
  have inv : InvokedOn ver.key v q c := ⟨vec,run,deref,atV⟩
  have eq : c = r.call := invokedOn_unique (r.forward exec v fwd ▸ inv) r.invoked.1
  subst c
  unfold Experiment.matchesCall
  rw [offer,trace]
  exact ⟨canonical_offer_of_acceptedOn h r.invoked.1 cons r.recorded, r.recorded⟩
end Terminal

/-- Both spends act on a single state function over all addresses. The
custody reference is the vault immediately after initialisation. -/
structure SplPath (p sys token inc master : PK) (sv : SplVaultSpec24)
    (cb : PoolCellBytes24) (rb : PoolRefBytes24) (cl : PoolCellLamports24) where
  pre : State
  start : State
  deposited : State
  first : State
  transferred : State
  second : State
  finish : State
  tr : Query
  wd : Query
  owner : Digest24
  salt : Digest24
  asset : M24
  full : Trace
  tape : Words Qpriv
  replay : byteRun (Step3.requests full) Qpriv [] tape = full
  nonempty : full ≠ []
  genesis : As2iGenesis24 p sys (.spl token sys inc sv (start sv.vaultKey))
    ⟨sv.vaultKey,false⟩ cb cl pre start
  empty : cash ⟨sv.vaultKey,false⟩ start = 0
  deposit : processAtPhysicalW24 p sys (.spl token sys inc sv (start sv.vaultKey))
    cb cl start deposited (.deposit 1000000)
  depositLink : As2dDepositLink24 (p := p) (.spl token sys inc sv (start sv.vaultKey))
    cb cl master start deposited 1000000 0 owner depositAmt1000 asset salt
  ck0 : processAtPhysicalW24 p sys (.spl token sys inc sv (start sv.vaultKey))
    cb cl deposited first .checkpoint
  ck0Link : As2cCheckpointLink24 p cb cl master deposited first
  send : Terminal p sys token sv (start sv.vaultKey) cb cl first transferred tr full
  ck1 : processAtPhysicalW24 p sys (.spl token sys inc sv (start sv.vaultKey))
    cb cl transferred second .checkpoint
  ck1Link : As2cCheckpointLink24 p cb cl master transferred second
  draw : Terminal p sys token sv (start sv.vaultKey) cb cl second finish wd full
  transfer : tr.withdrawal = none
  payout : 0 < paid wd.withdrawal

namespace SplPath
variable {p sys token inc master sv cb rb cl}
  (a : SplPath p sys token inc master sv cb rb cl)

def spec : VaultCustodySpec p := .spl token sys inc sv (a.start sv.vaultKey)
def events : List Event :=
  [.deposit 1000000, .checkpoint, .spend a.tr, .checkpoint, .spend a.wd]
def calls (i : Fin 2) := if i = 0 then a.send.call else a.draw.call
def experiment : TrialGame 2 :=
  play ⟨p,sys,cb,rb,cl,⟨sv.vaultKey,false⟩⟩ a.salt a.start a.finish a.events a.full a.calls

theorem physical : PhysicalHistoryW24 p sys a.spec cb cl a.start a.finish a.events :=
  .poolRoot a.deposit (.poolRoot a.ck0 (.poolRoot (a.send.step inc)
    (.poolRoot a.ck1 (.poolRoot (a.draw.step inc) (.nil _)))))

theorem markers (sdk : AdoptedV1SdkRows24 p sys cb rb cl) :
    Spent p a.second (ident a.tr) ∧ Spent p a.finish (ident a.tr) ∧
    Spent p a.finish (ident a.wd) ∧ ident a.tr ≠ ident a.wd ∧
    Expiry6.NotExpired a.send.ix ∧ Expiry6.NotExpired a.draw.ix := by
  have tr := processAtW24_sound sdk (processAtPhysicalW24_to_processAtW24 (a.send.step inc))
  have ck := processAtW24_sound sdk (processAtPhysicalW24_to_processAtW24 a.ck1)
  have wd := processAtW24_sound sdk (processAtPhysicalW24_to_processAtW24 (a.draw.step inc))
  have prev := (tr.2.2 a.tr (List.mem_singleton_self _)).2.2.mono ck.2.1
  obtain ⟨_,fresh,spent⟩ := wd.2.2 a.wd (List.mem_singleton_self _)
  exact ⟨prev,prev.mono wd.2.1,spent,fun e => fresh (e ▸ prev),
    Expiry6.process_instruction_asq2_not_expired a.send.top a.send.magic,
    Expiry6.process_instruction_asq2_not_expired a.draw.top a.draw.magic⟩

#print axioms physical
#print axioms markers
#print axioms Terminal.authorise
end SplPath
end V2.JointWitness
