import compose5.Invocation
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
open V2.Funds5 V2.Funds5P V2.Compose.Step3.Linked.Withdrawal
variable {R I V : Type} (E : Experiment R I V 1 1 Qpriv 1)
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)

def verifierClock (c : AspisV2Pool.solana_clock.Clock) : AspisV2.solana_clock.Clock :=
  ⟨c.slot,c.epoch_start_timestamp,c.epoch,c.leader_schedule_epoch,c.unix_timestamp⟩

def placed (rb : PoolRefBytes24) : Experiment R I V 1 1 Qpriv 1 :=
  { E with pool := ⟨pk s program,keyAt s 6,cb,rb,cl,⟨(keys s).vault,false⟩⟩ }

/-- Internal byte computations and the two registry checks that are
still required for this witness. -/
structure Remaining (clk : AspisV2Pool.solana_clock.Clock) : Prop where
  codecs : Decodes
  registry : selection s h clk.slot
  verifier : VerifierData s h clk.slot
  /-- V2-PIN-6: the clock slot does not exceed the statement's `expiry_slot`. -/
  live : clk.slot.val ≤ payment.expiry_slot.val

/-- A conditional witness for the signed call. No caller agreement,
verifier acceptance or successful execution is assumed at the top level. -/
theorem jointWithdrawal {H rb clk rent}
    (spec : SHA (extendLog H)) (alloc : VerifierAllocations)
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (clock : sysvarLivenessRow clk rent)
    (env : Environment s h) (token : TokenCalls s h)
    (page : PageCalls s h) (carrierHash : CarrierHash) (seedHash : SeedHash)
    {seed} (creation : Creation s h rent seed)
    (calls : VerifierCalls s h (verifierClock clk)) (remaining : Remaining s h clk) :
    ∃ t full r w, let k := keys s
                  let F := trial (placed (cb := cb) (cl := cl) E s rb) full frozenTrace k (initial s) t
                  let a : Sample R 1 Qpriv := (r,fun _ => key,w)
                  a ∈ F.law.support ∧ F.trace a = full ∧ (F.out a).1 = frozenTrace ∧
                  F.run a = ⟨initial s,t,[.spend (withdrawal k)]⟩ ∧ Matches k ∧
                  HistoryW24 F.pool.pid F.pool.sys F.pool.vault F.pool.cb F.pool.cl
                    (F.run a).initial (F.run a).final (F.run a).events ∧
                  cash F.pool.vault (F.run a).initial = 970000 ∧
                  cash F.pool.vault (F.run a).final = 683000 ∧
                  F.matchesCall a signedCall 0 ∧ signedCall.actual ∧ signedCall.recorded frozenTrace ∧
                  (F.offer a 0).pay.nullifier = (publish F.schedule a.2.1).serial F.target ∧
                  Invoked (withdrawal k) signedCall ∧ (OtherCalls k → F.Runtime) ∧
                  (∀ (id : V2.Funds5.PK)
                    (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo),
                    InvokedAt id accounts (withdrawal k) signedCall →
                    (∀ c, InvokedAt id accounts (withdrawal k) c → c = signedCall) → F.Runtime) ∧
                  (OtherCalls k → F.authorised a (withdrawal k) 0) ∧
                  adapter s h ∧ AcceptedW24 (pk s program) (withdrawal k) ∧
                  cash F.pool.vault (physical s (middle s)) = 720000 := by
  have pending : Pending s h clk rent :=
    ⟨remaining.codecs,pageData s h sdk.pubkeyEq page,carrierBytes carrierHash,
      remaining.registry,
      custody s h sdk env token rent,prepare s h sdk env creation (markerData s h env.ops seedHash),remaining.live⟩
  have cpi := verifierInputs s h sdk.pubkeyEq env.ops calls remaining.verifier
  have dispatch := adapter_run s h sdk.pubkeyEq cpi (acceptedCall spec alloc).1
  obtain ⟨t,hist,ok,start,mid,last,_⟩ := concrete s h sdk clock
    (checkedInputs s h sdk env pending cpi.hash) rfl rfl dispatch env.ops
  obtain ⟨full,r,w,support,log,out,events,matchKeys,history,before,after,call,actual,recorded,
      serial,iff,exec,auth⟩ :=
    joint (placed (cb := cb) (cl := cl) E s rb) spec alloc (agrees H) clean (accepted alloc)
      fits sdk (matches_keys s) hist start last
  exact ⟨t,full,r,w,support,log,out,events,matchKeys,history,before,after,call,actual,recorded,
    serial,signedInvocation s h cpi dispatch actual,fun o => iff ((others _).mpr o),exec,
    fun a => auth ((others _).mpr a),dispatch,ok,mid⟩

#print axioms jointWithdrawal
end V2.Compose.Step3.Capture
