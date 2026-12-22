import Pool10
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

open V2.Coupling
theorem charged {rb clk rent}
    (spec : SHA (extendLog poolContinuation)) (alloc : VerifierAllocations)
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (ext : JointExternalAgreement24) (clock : sysvarLivenessRow clk rent)
    (env : Environment s h) (token : TokenCalls s h)
    (page : PageCalls s h) {seed} (creation : Creation s h rent seed)
    (calls : VerifierLiveness s h (verifierClock clk))
    (rc : RegistryAuthCalls s h) :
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
                  Invoked (withdrawal k) signedCall ∧
                  CarrierHash ∧ SeedHash ∧ digestRow ∧
                  (∃ ps, Executes (Settlement.program inner10) ps (Settlement.actual inner10) ∧
                    ps.map keyBytes = Settlement.keys oracle10 inner10) ∧
                  TraceContains frozenTrace oracle10 (Settlement.keys oracle10 inner10) ∧
                  Consistent (extendLog poolContinuation) history10 ∧
                  history10.length ≤ 1372 ∧ history10.toFinset.card ≤ 1266 ∧
                  ∀ z, Consistent (extendLog poolContinuation) z →
                    Settlement.events oracle10 [bindingKey] ++ Settlement.replayList oracle10 [inner10]
                      (Settlement.events oracle10 [carrierKey,seedKey] ++ z) = history10 ++ z := by
  obtain ⟨t, full, r, w, a,b,c,d,e,f,g,i,j,ok,recOk,_,inv,_⟩ :=
    jointWithdrawalClosed E s h spec alloc sdk ext clock env token page creation calls rc
  exact ⟨t,full,r,w,a,b,c,d,e,f,g,i,j,ok,recOk,inv,carrierHash_of_sha spec ext,
    seedHash_of_sha spec ext,digestRow_of_sha spec ext,logged10 spec alloc ok⟩

theorem commonBudget (q : ℕ) (hq : q ≤ 2^96) (tx : List Trace)
    (n : tx.length ≤ 2^20) (lim : ∀ l ∈ tx, l.length ≤ 1372) :
    q + tx.flatten.length ≤ 2^96 + 1369 * 2^20 + 2^28 * 2^20 := by
  have bound (ls : List Trace) (h : ∀ l ∈ ls, l.length ≤ 1372) :
      ls.flatten.length ≤ 1372 * ls.length := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      rw [List.forall_mem_cons] at h
      rw [List.flatten_cons,List.length_append,List.length_cons]
      have := ih h.2
      omega
  have := bound tx lim
  omega

#print axioms charged
#print axioms commonBudget
end V2.Compose.Step3.Capture
