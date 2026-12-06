import CoverHeadCoins
import AspisAdaptivePublicSimulator
import SimFreshCover
import PublicStoreObservation
import PublicReservationProvenance

/-! The entropy and reservation premises of native head realization hold
for every actually published public-simulator attempt. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close ManySpend.PublicSampler
open PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.ComposeTerminal31P
open PTOP.ProtocolRecords PTOP.T1AssemblyPivot PTOP.SpecAttemptPivot PTOP.ComposeStaged32P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
theorem retry_first_terminal {S Pi : Type} (step : Nat → S → Outcome31 Pi)
    (n k : Nat) (tape : Fin (n+1) → S) (tag : Terminal21)
    (first : step k (tape 0) = .inl tag) :
    runRetry step retry31 (n+1) k tape = some (0,.inl tag) := by
  simp only [runRetry, call31, first, retry31, if_false]


variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} (P : PublicProtocol pivot F E)

/-- A read-bearing call cannot have terminated in the initial public prelude. -/
theorem draw_has_entry {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : PVSim.Causal.Publication → Pi)
    (tape : Fin CallLawPivot.K → AttemptSeed pivot P.g P.base P.words (protocolLayout P)
      P.tower P.ext P.terminal P.queryPoint P.foldPoint)
    (z : Bytes × State)
    (hz : z ∈ PTOP.AspisPrivacyCertificate62.outputReads62
      (callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv publish0 tape)) :
    publicEntry v pc := by
  cases ht : environment31 (publicCoins pc 0) (v.walletLocal.available 0) v.walletLocal.store with
  | none => exact ht
  | some tag =>
    let tape8 : Fin (7+1) → AttemptSeed pivot P.g P.base P.words (protocolLayout P)
      P.tower P.ext P.terminal P.queryPoint P.foldPoint := tape
    have first := (attemptDraw_terminal_iff pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      v pc pv publish0 0 (tape8 0) tag).mpr ht
    unfold callDraw callOutcome at hz
    change z ∈ PTOP.AspisPrivacyCertificate62.outputReads62
      (modelOutput31 (runRetry (attemptDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv publish0)
        retry31 (7+1) 0 tape8)) at hz
    rw [retry_first_terminal _ 7 0 tape8 tag first] at hz
    exact False.elim (List.not_mem_nil (by simpa only [modelOutput31, PTOP.AspisPrivacyCertificate62.outputReads62] using hz))

/-- A published attempt has a nonzero nonce absent even from the initial
store. All earlier reservations only append to that store. -/
theorem published_nonce_fresh {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : PVSim.Causal.Publication → Pi) (k : Nat)
    (seed : AttemptSeed pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint) (o : Pi × List (Bytes × State))
    (hpub : attemptDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv publish0 k seed = .inr (some o)) :
    nonzero (publicCoins pc k).1 ∧ ¬ ∃ old ∈ v.walletLocal.store, old.2 = (publicCoins pc k).1 := by
  have envNone : (publicEnvironment v pc pv k).prelude () = none := by
    cases he : (publicEnvironment v pc pv k).prelude () with
    | none => rfl
    | some tag =>
      have hterm := (attemptDraw_terminal_iff pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
        v pc pv publish0 k seed tag).mpr he
      rw [hterm] at hpub
      cases hpub
  obtain ⟨sec,hs,hn,he,hfresh⟩ := environment_none_secrets (publicCoins pc k)
    (v.walletLocal.available k) (publicStoreAt v pc pv k) envNone
  refine ⟨hn,?_⟩
  rintro ⟨old,hm,he⟩
  obtain ⟨extra,ext,_⟩ := ManySpend.PublicStore.store_at_extension v pc pv k
  apply hfresh
  refine ⟨old,?_,he⟩
  rw [ext]
  exact List.mem_append_left _ hm

/-- The native address carrier contains every replay head of a published
attempt, using only the native public precheck and the simulator's initial
entry. No witness-validity or law-equality premise is used. -/
theorem published_head_addresses {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (pc : PC50) (pv : State)
    (entry : publicEntry (pubView s store) pc) (publish0 : PVSim.Causal.Publication → Pi) (k : Nat)
    (seed : AttemptSeed pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint) (o : Pi × List (Bytes × State))
    (hpub : attemptDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      (pubView s store) pc pv publish0 k seed = .inr (some o))
    (tr : Block33 → Nat → State) :
    ∀ z ∈ headReadsX s.publicInput s.variant pv (publicCoins pc k).1 tr, z.1 ∈ AD57 s store := by
  obtain ⟨hn,hfresh⟩ := published_nonce_fresh P (pubView s store) pc pv publish0 k seed o hpub
  exact head_addresses_of_entry s store hpre pc entry _ hn hfresh pv tr

end ManySpend.Cover
end
#print axioms ManySpend.Cover.draw_has_entry
#print axioms ManySpend.Cover.published_nonce_fresh
#print axioms ManySpend.Cover.published_head_addresses
