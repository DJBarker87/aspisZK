import Joint10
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
attribute [local irreducible] byteRun frozenTrace
theorem joined {rb clk rent}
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
                  TraceSound (extendLog poolContinuation) (history10 ++ F.trace a) ∧
                  (F.trace a).length = Qpriv ∧
                  (history10 ++ F.trace a).length ≤ 2^96 + 1369 + 2^28 ∧
                  Settlement.events oracle10 [bindingKey] ++ Settlement.replayList oracle10 [inner10]
                    (Settlement.events oracle10 [carrierKey,seedKey] ++ F.trace a) =
                      history10 ++ F.trace a := by
  obtain ⟨t, old, r, tape, _,_,_,run,matchK,hist,start,finish,_,ok,recOk,inv,
          carrier,seeded,bound,ps,seen,_,count,_,order⟩ :=
    charged E s h spec alloc sdk ext clock env token page creation calls rc
  rw [run] at hist start finish
  obtain ⟨full,w,eq,cut,sound⟩ := embed fits (agrees poolContinuation)
  obtain ⟨u,hu⟩ := E.coins.support_nonempty
  let F := trial (placed (cb := cb) (cl := cl) E s rb) full frozenTrace (keys s) (initial s) t
  let a : Sample R 1 Qpriv := (u,fun _ => key,w)
  have printed : (F.out a).1 = frozenTrace := by
    change (byteRun (requests full) Qpriv [] w).take frozenTrace.length = frozenTrace
    rw [eq,cut]
  have act : F.run a = ⟨initial s,t,[.spend (withdrawal (keys s))]⟩ := ite_eq_left printed
  have support : a ∈ F.law.support := by
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨u,hu,?_⟩
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨fun _ => key,mem_support_uniformOfFintype _,?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w,mem_support_uniformOfFintype _,rfl⟩
  have sz : full.length = Qpriv := eq ▸ byteRun_length (requests full) Qpriv w
  have both : TraceSound (extendLog poolContinuation) (history10 ++ full) := by
    intro k d hd
    rcases List.mem_append.mp hd with left|right
    · obtain ⟨k',_,p⟩ := List.mem_map.mp left
      exact (congrArg Prod.snd p).symm.trans (congrArg oracle10 (congrArg Prod.fst p))
    · exact sound k d right
  refine ⟨t,full,u,w,support,eq,printed,act,matchK,?_,?_,?_,
    ⟨fixture_commonCaller,fixtureProof_bytes,fixture_payment_validate⟩,ok,recOk,inv,
    carrier,seeded,bound,ps,seen,?_⟩
  · change HistoryW24 _ _ _ _ _ (F.run a).initial (F.run a).final (F.run a).events
    rw [act]; exact hist
  · change cash F.pool.vault (F.run a).initial = _
    rw [act]; exact start
  · change cash F.pool.vault (F.run a).final = _
    rw [act]; exact finish
  · have e : F.trace a = full := eq
    change TraceSound _ (history10 ++ F.trace a) ∧ (F.trace a).length = Qpriv ∧
      (history10 ++ F.trace a).length ≤ 2^96 + 1369 + 2^28 ∧
      Settlement.events oracle10 [bindingKey] ++ Settlement.replayList oracle10 [inner10]
        (Settlement.events oracle10 [carrierKey,seedKey] ++ F.trace a) = history10 ++ F.trace a
    rw [e]
    refine ⟨both,sz,?_,order full (fun k d l => sound k d (mem_of_lookup_eq_some l))⟩
    rw [List.length_append,sz]
    exact (Nat.add_le_add_right count Qpriv).trans (by decide)

#print axioms joined
end V2.Compose.Step3.Capture
