import compose6.RegistryAuth
import compose6.OtherCalls
import compose6.Hashes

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
local notation "v" => readonlyInfo s h

/-- Verifier witness-only liveness rows without the SHA binding row, which is
now derived directly from `SHA (extendLog poolContinuation)` under the unified
externals (no `JointExternalAgreement24` premise). -/
structure VerifierLiveness (clk : AspisV2.solana_clock.Clock) : Prop where
  pool : _root_.r1_pool_adapter_w24.pool_program_id = .ok program
  time : _root_.solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clk)
  length : _root_.solana_account_info.AccountInfo.try_data_len (v 17) = .ok (.Ok 1768#usize)
  proof : Read s h 10 staged.to_slice
  laneRead : Read s h 2 data2.to_slice
  masterRead : Read s h 0 data0.to_slice
  checkpointRead : Read s h 1 data1.to_slice
  addr0 : _root_.solana_pubkey.Pubkey.create_program_address vSeeds0 (pk s program) = .ok (.Ok (v 0).key)
  addr1 : _root_.solana_pubkey.Pubkey.create_program_address vSeeds1 (pk s program) = .ok (.Ok (v 1).key)
  addr2 : _root_.solana_pubkey.Pubkey.create_program_address laneSeeds (pk s program) = .ok (.Ok (v 2).key)

/-- Closed Pool-side joint withdrawal witness on the real PIN-5 ELF-digest
capture (`48502802...`, `72256713...`). All twelve translated codec equations,
both registry authentication checks, and all three Pool/adapter SHA-256 digests
are discharged internally. UNIFY10: `F.Runtime` (replay on the executed CPI context) holds as
soon as every call executed on the context of `signedCall` is `signedCall` (the last-but-two
conjunct; the `invokedOn_unique` theorem of `funds12.CpiContext` proves that hypothesis, so no
quantification over other account slices remains). The earlier equivalences
`F.Runtime ↔ TwoSliceAgreement k` are replaced by the implication `TwoSliceAgreement k → F.Runtime`,
because `Runtime` no longer ranges over every `Invoked` call. -/
theorem jointWithdrawalClosed {rb clk rent}
    (spec : SHA (extendLog poolContinuation)) (alloc : VerifierAllocations)
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (clock : sysvarLivenessRow clk rent)
    (env : Environment s h) (token : TokenCalls s h)
    (page : PageCalls s h) {seed} (creation : Creation s h rent seed)
    (calls : VerifierLiveness s h (verifierClock clk))
    (rc : RegistryAuthCalls s h)
    (live : clk.slot.val ≤ payment.expiry_slot.val) :
    ∃ t full r w, let k := keys s
                  let F := trial (placed (cb := cb) (cl := cl) E s rb) full frozenTrace k (initial s) t
                  let a : Sample R 1 Qpriv := (r, fun _ => key, w)
                  a ∈ F.law.support ∧ F.trace a = full ∧ (F.out a).1 = frozenTrace ∧
                  F.run a = ⟨initial s, t, [.spend (withdrawal k)]⟩ ∧ Matches k ∧
                  HistoryW24 F.pool.pid F.pool.sys F.pool.vault F.pool.cb F.pool.cl
                    (F.run a).initial (F.run a).final (F.run a).events ∧
                  cash F.pool.vault (F.run a).initial = 970000 ∧
                  cash F.pool.vault (F.run a).final = 683000 ∧
                  F.matchesCall a signedCall 0 ∧ signedCall.actual ∧ signedCall.recorded frozenTrace ∧
                  (F.offer a 0).pay.nullifier = (publish F.schedule a.2.1).serial F.target ∧
                  Invoked (withdrawal k) signedCall ∧
                  (TwoSliceAgreement k → F.Runtime) ∧
                  (∃ (id : V2.Funds5.PK)
                      (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo),
                    InvokedAt id accounts (withdrawal k) signedCall ∧
                    ((∀ c, InvokedAt id accounts (withdrawal k) c → c = signedCall) → F.Runtime)) ∧
                  (TwoSliceAgreement k → F.authorised a (withdrawal k) 0) ∧
                  adapter s h ∧ AcceptedW24 (pk s program) (withdrawal k) ∧
                  cash F.pool.vault (physical s (middle s)) = 720000 := by
  let vcalls : VerifierCalls s h (verifierClock clk) :=
    ⟨calls.pool, calls.time, calls.length, calls.proof, calls.laneRead, calls.masterRead,
      calls.checkpointRead, calls.addr0, calls.addr1, calls.addr2, digestRow_of_sha spec⟩
  have hrem : Remaining s h clk := remainingProved s h sdk env vcalls rc live
  obtain ⟨t, full, r, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hiff, hexec, hauth, hadapt, hacc, hmid⟩ :=
    jointWithdrawal E s h spec alloc sdk clock env token page
      (carrierHash_of_sha spec) (seedHash_of_sha spec) creation vcalls hrem
  have hiffTwo : TwoSliceAgreement (keys s) →
      (trial (placed (cb := cb) (cl := cl) E s rb) full frozenTrace (keys s) (initial s) t).Runtime :=
    fun two => hiff ((otherCalls_iff_two_slices (keys s)).mpr two)
  obtain ⟨id, accounts, vec, hrun, hret, hver⟩ := h13
  exact ⟨t, full, r, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    ⟨id, accounts, vec, hrun, hret, hver⟩,
    hiffTwo, ⟨id, accounts, ⟨vec, hrun, hret, hver⟩, hexec id accounts ⟨vec, hrun, hret, hver⟩⟩,
    fun htwo => hauth ((otherCalls_iff_two_slices _).mpr htwo),
    hadapt, hacc, hmid⟩

#print axioms jointWithdrawalClosed
end V2.Compose.Step3.Capture
