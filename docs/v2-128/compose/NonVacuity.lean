import compose.DispatchFacts
import compose.Visible

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace V2.Compose
open Aeneas Aeneas.Std V2.Funds5 V2.Funds5P V2.Funds10
open V2.Funds10.Sample V2.Campaign V2Model

open AspisV2Pool V2.Funds2.RuntimeRows24 V2.Funds3.WholeDispatch24

/-- Owner rule of 16 December 2026, for the non-vacuity witness only.
At the top-level Pool call, processor.rs:1475–1484 calls get_stack_height
(solana-program 2.3.0, instruction.rs:33–40). The no-argument syscall
sol_get_stack_height returns 1 (solana-instruction 2.3.3, syscalls.rs:76–80
and lib.rs:290). There is no buffer or CPI case in this row. -/
def stackHeightLivenessRow : Prop :=
  processor.runtime_stack_height_v1 = .ok 1#usize ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize

/-- Owner rule of 16 December 2026, for this witness only. At entry the
Pool clears exactly zero bytes (processor.rs:1258, solana-program 2.3.0,
program.rs:106). No success on any nonempty payload is required. -/
def clearReturnDataLivenessRow : Prop :=
  AspisV2Pool.solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8)) = .ok ()

/-- Reconstruct the successful top-level call from the actual dispatch. -/
theorem withdrawal_entry (height : stackHeightLivenessRow)
    (clear : clearReturnDataLivenessRow) {p : PK} {a : Slice AI} {ix : Bytes}
    (len : 4 ≤ ix.val.length)
    (dispatch : processor.dispatch_pool_instruction_v1 p a ix = .ok (.Ok (.Ok ()))) :
    processor.process_instruction p a ix = .ok (.Ok ()) := by
  have enough : ¬ Slice.len ix < 4#usize := by
    intro h
    have h' := (UScalar.lt_equiv _ _).mp h
    rw [Slice.len_val] at h'
    exact (Nat.not_lt_of_le len) h'
  have gate : processor.require_transaction_level_invocation_v1 1#usize = .ok (.Ok ()) := by
    unfold processor.require_transaction_level_invocation_v1
    rw [height.2,bind_ok,ite_eq_right (by decide)]
  unfold processor.process_instruction
  rw [lift,bind_ok,clear,bind_ok,height.1,bind_ok,gate,bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,ite_eq_right enough,
    dispatch]

theorem withdrawal_step (height : stackHeightLivenessRow)
    (clear : clearReturnDataLivenessRow) {p v cb cl s t e} {a : Slice AI} {ix : Bytes}
    (len : 4 ≤ ix.val.length) (magic : classifyPoolMagic ix = .asq2)
    (dispatch : processor.dispatch_pool_instruction_v1 p a ix = .ok (.Ok (.Ok ())))
    (accounts : AccountsMatchState24 cb cl s a)
    (effects : ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
      terminalW24Link p v s t a ix r e) :
    processAtW24 p v cb cl s t e := by
  refine ⟨a,ix,withdrawal_entry height clear len dispatch,accounts,?_⟩
  rw [magic]
  exact effects

#print axioms withdrawal_entry
#print axioms withdrawal_step

namespace Linked.Withdrawal
open V2.ZK V2.Sound.RO.Exchange

/-- Signed withdrawal.ix, the 429 verifier bytes and four Pool hints. -/
def instruction : Slice U8 :=
  (Array.make 433#usize (request.val ++ [255#u8,0#u8,254#u8,253#u8]) (by rfl)).to_slice

theorem instruction_prefix : 4 ≤ instruction.val.length ∧ classifyPoolMagic instruction = .asq2 ∧
    instruction.val.take 429 = request.val := ⟨by decide,rfl,rfl⟩

/-- Witness only, under the owner rule of 16 December 2026. One Clock
and one Rent on this call, at processor.rs:1383–1384. The Solana sysvar
getters read exactly one value of their respective types (solana-sysvar
2.3.0 clock.rs:134 and rent.rs:134, sol_get_clock_sysvar and sol_get_rent_sysvar).
The returned values are also the arguments to the terminal call. -/
def sysvarLivenessRow (clk : solana_clock.Clock) (rent : solana_rent.Rent) : Prop :=
  AspisV2Pool.solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clk) ∧
  solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent)

theorem dispatch {p : PK} {a : Slice AI} {clk rent} (sys : sysvarLivenessRow clk rent)
    (terminal : pair_forest_w24.process_pair_forest_terminal_w24 rt p a instruction
      clk.slot rent () = .ok (.Ok (), ())) :
    processor.dispatch_pool_instruction_v1 p a instruction = .ok (.Ok (.Ok ())) := by
  have start : ∃ m, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      U8) instruction { «end» := 4#usize } = .ok m ∧ m.val = PoolMagic24.asq2.bytes := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
      core.slice.index.SliceIndexRangeToUsizeSlice.index
    have len : (4#usize).val ≤ instruction.length := instruction_prefix.1
    simp only [len, ↓reduceIte]
    exact ⟨_,rfl,(Slice.from_val _ _).trans rfl⟩
  obtain ⟨m,idx,bytes⟩ := start
  unfold processor.dispatch_pool_instruction_v1
  rw [idx,bind_ok]
  have full (a : Array U8 4#usize) :
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8)) a () = .ok a.to_slice := by
    rfl
  iterate 6
    rw [full,bind_ok,slice_eq_u8_iff_val_eq,bind_ok,bytes,Array.to_slice,Slice.from_val,
      Array.make_val,ite_eq_right (by decide)]
  rw [full,bind_ok,slice_eq_u8_iff_val_eq,bind_ok,bytes,Array.to_slice,Slice.from_val,
    Array.make_val,ite_eq_left (by decide)]
  simp only [sys.1,sys.2,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,terminal]
  rfl

#print axioms dispatch
end Linked.Withdrawal

theorem receipt_fields :
    V2.Prover7.Withdrawal.nullifier.val = V2.Funds10.Sample.nf.val ∧
    V2.Prover7.Withdrawal.pool.val = pk_master.val ∧
    V2.Prover7.Withdrawal.destination.val = pk_dest.val ∧
    V2.Prover7.Withdrawal.payout.val = pk_payout.val ∧
    V2.Prover7.Withdrawal.payment.amount.val = 250 ∧
    V2.Prover7.Withdrawal.payment.fee_amount.val = 37 ∧
    tokens after_vault + 250000 + 37000 = tokens before_vault :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,observed_deltas.2.2.2.2⟩

variable {R I V : Type} (E : Experiment R I V 1 1 Qpriv 1)

/-- Required embedding of the receipt in the support of the same execution.
No acceptance, extraction or probability bound occurs in these fields. -/
structure Receipt where
  sample : Sample R 1 Qpriv
  possible : sample ∈ E.law.support
  keys : V2.Funds10.Sample.Keys
  matchKeys : Matches keys
  vault : E.pool.vault = ⟨keys.vault,false⟩
  events : (E.run sample).events = [.spend (withdrawal keys)]
  before : ∃ owner n, (E.run sample).initial keys.vault =
    ⟨owner,n,alloc.slice.Slice.into_vec before_vault.to_slice⟩
  afterImage : ∃ owner n, (E.run sample).final keys.vault =
    ⟨owner,n,alloc.slice.Slice.into_vec after_vault.to_slice⟩

theorem no_receipt_of_stack_diverges
    (diverges : processor.runtime_stack_height_v1 = .div)
    (rt : E.Runtime) : ¬ Nonempty (Receipt E) := by
  rintro ⟨r⟩
  obtain ⟨_,eq,_⟩ := stack_required (rt.history r.sample) (by rw [r.events]; simp)
  rw [diverges] at eq
  exact ok_not_div eq.symm

def RecordedWithdrawal : Prop :=
  ∃ s ∈ E.law.support, ∃ keys, Matches keys ∧
    (E.run s).events = [.spend (withdrawal keys)] ∧
    E.start s = 970000 ∧ E.finish s = 683000 ∧
    paid (withdrawal keys).withdrawal = 250000 ∧ paid (withdrawal keys).fee = 37000 ∧
    E.authorised s (withdrawal keys) 0 ∧
    (¬ E.starkFailure s → ∃ w, E.extracted s 0 w)

theorem receipt_realised {t : ℕ} (sec : E.Security t) (r : Receipt E) :
    RecordedWithdrawal E := by
  have mem : withdrawal r.keys ∈ E.spends r.sample := by
    unfold Experiment.spends
    rw [r.events]
    exact List.mem_singleton_self _
  obtain ⟨i,auth⟩ := (sec.authorisation r.sample).1 _ mem
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  refine ⟨r.sample,r.possible,r.keys,r.matchKeys,r.events,?_,?_,rfl,rfl,auth,?_⟩
  · obtain ⟨owner,n,b⟩ := r.before
    unfold Experiment.start
    rw [r.vault]
    change balance _ = _
    rw [b,as_balance,observed_deltas.1]
  · obtain ⟨owner,n,b⟩ := r.afterImage
    unfold Experiment.finish
    rw [r.vault]
    change balance _ = _
    rw [b,as_balance,observed_deltas.2.1]
  · intro good
    by_contra fail
    apply good
    refine ⟨_,mem,?_⟩
    rintro ⟨j,w,_,ext⟩
    have hj : j = 0 := Subsingleton.elim _ _
    exact fail ⟨w,hj ▸ ext⟩

/-- This is conditional on a realised experiment. It does not construct the
external SDK operations, owner reduction or privacy coupling from a receipt. -/
theorem v2_compose_joint_instance
    (rt : E.Runtime) (C : E.Coupling) (A : E.Reduction workBudget)
    (crypto : E.CryptoAssumptionsD1 workBudget) (r : Receipt E) :
    E.Security workBudget ∧ RecordedWithdrawal E ∧
    mass E.law E.starkFailure < 1 / 2^37 ∧ mass E.law E.redirect < 1 / 2^14 := by
  have sec := v2_composed_security_pin5 E rt C A crypto
  exact ⟨sec,receipt_realised E sec r,sec.soundness.1.trans_lt one_submission.2.1,
    sec.resistance.trans_lt one_submission.2.2⟩

namespace Linked.Withdrawal
open V2.Sound.RO.Exchange V2.ZK
variable (d : Withdrawal R I V)

/-- This is the remaining internal execution obligation for the signed
instruction. The terminal handler is Pool code, so success is not an SDK row. -/
structure Terminal where
  a : Slice AI
  clk : solana_clock.Clock
  rent : solana_rent.Rent
  call : pair_forest_w24.process_pair_forest_terminal_w24 rt d.trial.pool.pid a
    instruction clk.slot rent () = .ok (.Ok (), ())
  entry : AccountsMatchState24 d.trial.pool.cb d.trial.pool.cl d.initial a
  effects : terminalW24Link d.trial.pool.pid d.trial.pool.vault d.initial d.final
    a instruction rent d.event

def onTape (s : Sample R 1 Qpriv) := d.committed (d.trial.out s)

/-- Byte agreement on committed outputs only. Validation of the fixed
public payment was proved separately. -/
def ReplayAgreement : Prop :=
  ∀ s, d.onTape s → ∀ c, Invoked (withdrawal d.accounts) c → c.actual →
    V2.Refine.Iff.CommonCaller c.pub (some c.slices) pay envelope ∧
    V2.Refine.bytes c.proof.val = (d.trial.offer s 0).proof ∧ c.logged (d.trial.trace s)

theorem runtime (t : d.Terminal) (height : stackHeightLivenessRow)
    (clear : clearReturnDataLivenessRow) (sys : sysvarLivenessRow t.clk t.rent)
    (sdk : AdoptedV1SdkRows24 d.trial.pool.pid d.trial.pool.sys
      d.trial.pool.cb d.trial.pool.rb d.trial.pool.cl)
    (joint : JointExternalAgreement24) (alloc : V2.Refine.Rev.VerifierAllocations)
    (log : d.ReplayAgreement) : d.trial.Runtime := by
  have step : processAtW24 d.trial.pool.pid d.trial.pool.vault d.trial.pool.cb
      d.trial.pool.cl d.initial d.final d.event := by
    refine withdrawal_step height clear instruction_prefix.1 instruction_prefix.2.1
      (dispatch sys t.call) t.entry ?_
    intro r hr
    have eq := core.result.Result.Ok.inj (Result.ok_injective (hr.symm.trans sys.2))
    exact eq.symm ▸ t.effects
  refine ⟨sdk,joint,alloc,?_,?_⟩
  · intro s
    unfold Experiment.run
    unfold trial
    dsimp only
    split
    · exact .root step (.nil _)
    · exact .nil _
  · intro s q mem c inv actual
    have ok : d.onTape s ∧ q = withdrawal d.accounts := by
      unfold Experiment.spends Experiment.run at mem
      change q ∈ logOf (if d.onTape s then (⟨d.initial,d.final,[d.event]⟩ : Execution)
        else ⟨d.initial,d.initial,[]⟩).events at mem
      split at mem
      · exact ⟨by assumption,List.mem_singleton.mp mem⟩
      · exact False.elim (List.not_mem_nil mem)
    obtain ⟨on,rfl⟩ := ok
    obtain ⟨caller,proof,trace⟩ := log s on c inv actual
    exact ⟨0,⟨caller,proof,validated⟩,trace⟩

theorem support (r : R) (hr : r ∈ d.source.coins.support)
    (x : V2.Redirect2.Keys 1) (y : Words Qpriv) :
    (r,x,y) ∈ d.trial.law.support := by
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨r,hr,?_⟩
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨x,mem_support_uniformOfFintype x,?_⟩
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,mem_support_uniformOfFintype y,rfl⟩

structure Images : Prop where
  keys : Matches d.accounts
  before : ∃ owner n, d.initial d.accounts.vault =
    ⟨owner,n,alloc.slice.Slice.into_vec before_vault.to_slice⟩
  afterImage : ∃ owner n, d.final d.accounts.vault =
    ⟨owner,n,alloc.slice.Slice.into_vec after_vault.to_slice⟩

/-- Construct all seven account keys and both vault images under the
adopted byte round trip. The two states elsewhere are still free inputs. -/
theorem images_exist (src : Experiment R I V 1 1 Qpriv 1)
    (sdk : PoolPubkeyBytesRow) (s t : V2.Funds5P.State)
    (committed : Live.CampaignOut I V → Prop) :
    ∃ data : Withdrawal R I V, data.source = src ∧ data.committed = committed ∧
      data.Images ∧ ∀ k, k ≠ data.accounts.vault →
        data.initial k = s k ∧ data.final k = t k := by
  obtain ⟨keys,matchKeys,_⟩ := observed_query sdk
  let v := keys.vault
  let pre := Function.update s v
    ⟨(s v).copied_owner,(s v).copied_lamports,alloc.slice.Slice.into_vec before_vault.to_slice⟩
  let post := Function.update t v
    ⟨(t v).copied_owner,(t v).copied_lamports,alloc.slice.Slice.into_vec after_vault.to_slice⟩
  refine ⟨⟨src,keys,pre,post,committed⟩,rfl,rfl,⟨matchKeys,?_,?_⟩,?_⟩
  · exact ⟨_,_,Function.update_self ..⟩
  · exact ⟨_,_,Function.update_self ..⟩
  · intro k ne
    exact ⟨Function.update_of_ne ne ..,Function.update_of_ne ne ..⟩

def receipt (images : d.Images) (r : R) (hr : r ∈ d.source.coins.support)
    (y : Words Qpriv) (commit : d.onTape (r,fun _ => key,y)) : Receipt d.trial := by
  have run : d.trial.run (r,fun _ => key,y) = ⟨d.initial,d.final,[d.event]⟩ :=
    ite_eq_left commit
  refine ⟨_,d.support r hr (fun _ => key) y,d.accounts,images.keys,rfl,?_,?_,?_⟩
  · rw [run]; rfl
  · rw [run]; exact images.before
  · rw [run]; exact images.afterImage

def Conclusion : Prop :=
    d.trial.Security 256 ∧ RecordedWithdrawal d.trial ∧
    (∃ s ∈ d.trial.law.support, d.trial.authorised s (withdrawal d.accounts) 0 ∧
      (d.trial.offer s 0).pay.nullifier =
        (V2.Redirect2.publish d.trial.schedule s.2.1).serial d.trial.target) ∧
    mass d.trial.law d.trial.starkFailure ≤
      (2 : ℝ)^96 * 2^(-(668 : ℝ)/5) + 2^(-(267 : ℝ)/2) + shaTerm Qpriv ∧
    mass d.trial.law d.trial.redirect ≤ starkTerm Qpriv 1 + shaTerm Qpriv + 1200 / 2^128 ∧
    mass d.trial.law d.trial.starkFailure < 1 / 2^37 ∧
    mass d.trial.law d.trial.redirect < 1 / 2^36 ∧
    ∀ real, d.HKDFKeyIndependence real (2^112) (2^96) →
      mass (derivedLaw real) d.trial.redirect < 1 / 2^13

theorem joint_of_replay (t : d.Terminal) (height : stackHeightLivenessRow)
    (clear : clearReturnDataLivenessRow) (sys : sysvarLivenessRow t.clk t.rent)
    (sdk : AdoptedV1SdkRows24 d.trial.pool.pid d.trial.pool.sys
      d.trial.pool.cb d.trial.pool.rb d.trial.pool.cl)
    (joint : JointExternalAgreement24) (alloc : V2.Refine.Rev.VerifierAllocations)
    (log : d.ReplayAgreement) (images : d.Images)
    (registered : d.source.schedule.salt 0 = salt)
    (r : R) (hr : r ∈ d.source.coins.support) (y : Words Qpriv)
    (commit : d.onTape (r,fun _ => key,y))
    (C : d.source.Coupling) (crypto : Poseidon2W24 d.source.schedule) :
    d.Conclusion := by
  have rt := d.runtime t height clear sys sdk joint alloc log
  have sec := d.security rt C crypto
  obtain ⟨stark,owner,red⟩ := d.bounds sec
  let recpt := d.receipt images r hr y commit
  refine ⟨sec,receipt_realised _ sec recpt,?_,stark,owner,
    sec.soundness.1.trans_lt one_submission.2.1,red,?_⟩
  · have mem : withdrawal d.accounts ∈ d.trial.spends recpt.sample := by
      unfold Experiment.spends
      rw [recpt.events]
      exact List.mem_singleton_self _
    obtain ⟨i,auth⟩ := (sec.authorisation _).1 _ mem
    have hz : i = 0 := Subsingleton.elim _ _
    refine ⟨_,recpt.possible,hz ▸ auth,?_⟩
    change pay.nullifier = V2.Redirect.nf (joinInput key (d.source.schedule.salt d.trial.target))
    rw [show d.trial.target = 0 from Subsingleton.elim _ _,registered]
    exact serial_eq.symm
  intro real kdf
  have h := (abs_le.mp kdf).2
  unfold hkdfLoss at h
  linarith only [h,red]

theorem fixed_replay {b : V2.Sound.RO.Exchange.Bytes} {z : Trace}
    (C : d.source.Coupling) (log : d.Visible b z) : (d.fixed b z).ReplayAgreement := by
  obtain ⟨H,spec,calls⟩ := log
  intro s mem c inv actual
  obtain ⟨caller,proof,seen⟩ := calls c inv actual
  change (d.source.out s).1 = z at mem
  exact ⟨caller,proof,d.logged_of_visible spec s (mem ▸ C.asks s) seen⟩

/-- The commitment and replay obligations now refer to a single supported
output. The caller and proof must still match every actual call allowed
by Invoked for this request and return value. -/
theorem joint_withdrawal (t : d.Terminal) (height : stackHeightLivenessRow)
    (clear : clearReturnDataLivenessRow) (sys : sysvarLivenessRow t.clk t.rent)
    (sdk : AdoptedV1SdkRows24 d.trial.pool.pid d.trial.pool.sys
      d.trial.pool.cb d.trial.pool.rb d.trial.pool.cl)
    (joint : JointExternalAgreement24) (alloc : V2.Refine.Rev.VerifierAllocations)
    (images : d.Images) (registered : d.source.schedule.salt 0 = salt)
    (r : R) (hr : r ∈ d.source.coins.support) (y : Words Qpriv)
    (b : V2.Sound.RO.Exchange.Bytes)
    (log : d.Visible b (d.source.out (r,fun _ => key,y)).1)
    (C : d.source.Coupling) (crypto : Poseidon2W24 d.source.schedule) :
    (d.fixed b (d.source.out (r,fun _ => key,y)).1).Conclusion := by
  let z := (d.source.out (r,fun _ => key,y)).1
  let f := d.fixed b z
  let terminal : f.Terminal := ⟨t.a,t.clk,t.rent,t.call,t.entry,t.effects⟩
  have im : f.Images := ⟨images.keys,images.before,images.afterImage⟩
  exact f.joint_of_replay terminal height clear sys sdk joint alloc (d.fixed_replay C log)
    im registered r hr y rfl (d.fixed_coupling b z C) crypto

#print axioms fixed_replay
#print axioms runtime
#print axioms images_exist
#print axioms support
#print axioms joint_withdrawal
end Linked.Withdrawal

#print axioms receipt_fields
#print axioms no_receipt_of_stack_diverges
#print axioms receipt_realised
#print axioms v2_compose_joint_instance
end V2.Compose
