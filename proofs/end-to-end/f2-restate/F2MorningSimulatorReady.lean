import F2MorningPublicSimulatorCode

/-! The supported simulator reads availability only at the eight
attempt lanes and keeps the same stopping index and retained store. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend ManySpend.PublicSampler V1Close
open PTOP.ComposeTerminal31P (call31)
open PTOP.AspisPrivacyCertificate50P (PC50)
open PVSim.Prelude
open AspisV8R19.SourceDuplexStep (State)

variable (v : PublicView) (ready : Nat → Fin 16 → Bool)

def withReady : PublicView := {v with walletLocal := {v.walletLocal with available := ready}}

variable (h : ∀ k < 8, v.walletLocal.available k = ready k)

include h

theorem publicStoreAt_ready (pc : PC50) (dig : State) (n : Nat) (hn : n ≤ 8) :
    publicStoreAt v pc dig n = publicStoreAt (withReady v ready) pc dig n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [publicStoreAt, publicStoreAt, ← ih (by omega)]
    simp only [publicNextStore, withReady, h n (by omega)]

theorem publicEnvironment_ready (pc : PC50) (dig : State) (k : Nat) (hk : k < 8) :
    publicEnvironment v pc dig k = publicEnvironment (withReady v ready) pc dig k := by
  unfold publicEnvironment
  rw [publicStoreAt_ready v ready h pc dig k (by omega), h k hk]
  rfl

omit h in
/-- Agreement of the attempt program only at visited slots suffices for
exact retry execution, including the original index on each terminal. -/
theorem retry_window_congr {S O : Type} (step step' : Nat → S → O) (retry : O → Prop)
    {k n : Nat} (t : Fin n → S) (h : ∀ j : Nat, k ≤ j → j < k+n → ∀ z, step j z = step' j z) :
    runRetry step retry n k t = runRetry step' retry n k t := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [call31]
    rw [h k (le_refl _) (by omega)]
    split
    · exact congrArg (Option.map (fun z => (z.1.succ,z.2)))
        (ih (k := k+1) (Fin.tail t) (fun j h₁ h₂ z => h j (by omega) (by omega) z))
    · rfl

variable (P : V1Close.PublicProtocol PTOP.R2L.Compile.maskPivot PTOP.Satisfier.F PTOP.Satisfier.E)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] V1Close.publicPublish PTOP.ComposeStaged32P.render32

/-- The attempt's publication continuation only uses the public input
and the fixed wire variant, both retained by readiness replacement. -/
theorem publicAttempt_ready (pc : PC50) (pv : State) (k : Nat) (hk : k < 8)
    (seed : AttemptSeed _ P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint) :
    attemptDraw _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv id k seed =
    attemptDraw _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (withReady v ready) pc pv id k seed := by
  unfold attemptDraw
  have he := publicEnvironment_ready v ready h pc pv k hk
  rw [he]
  have hp (tc nonce fields tree) :
      publicPublish P.g (PTOP.ComposeArithmetic22P.canonicalRep22 P.base P.words P.tower) P.ext
        v (id) pv nonce tc tree fields =
      publicPublish P.g (PTOP.ComposeArithmetic22P.canonicalRep22 P.base P.words P.tower) P.ext
        (withReady v ready) (id) pv nonce tc tree fields := by
    unfold publicPublish
    rfl
  simp only [publicPublication, hp]

theorem publicOutcome_ready (pc : PC50) (pv : State) (tape : SimulatorTape P) :
    callOutcome _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv id tape =
    callOutcome _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (withReady v ready) pc pv id tape := by
  unfold callOutcome
  apply retry_window_congr
  intro k _ hk seed
  exact publicAttempt_ready v ready h P pc pv k (by simpa only [PTOP.CallLawPivot.K, Nat.zero_add] using hk) seed

theorem publicStore_ready (pc : PC50) (pv : State) (tape : SimulatorTape P) :
    callStore _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv id tape =
    callStore _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (withReady v ready) pc pv id tape := by
  unfold callStore
  rw [← publicOutcome_ready v ready h P pc pv tape]
  apply publicStoreAt_ready v ready h
  cases callOutcome _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv id tape with
  | none => exact le_rfl
  | some a => exact a.1.isLt

attribute [local irreducible] callDraw callStore

omit h in
/-- The original allowed code needs the eight supplied attempt rows of
readiness. Filling other lanes arbitrarily preserves the whole program. -/
theorem publicCode_ready (old new : AspisRR.Public → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : SimulatorTape P) (hEq : ∀ k < 8, old x k = new x k) :
    publicCode P old serialize x st pc tape = publicCode P new serialize x st pc tape := by
  unfold publicCode
  congr 1
  funext dig
  let v := adapterView (fun _ => 2) (fun x _ => old x) x st
  have hReady (k : Nat) (hk : k < 8) : v.walletLocal.available k = new x k := hEq k hk
  have outcome := publicOutcome_ready v (new x) hReady P pc dig tape
  have store := publicStore_ready v (new x) hReady P pc dig tape
  unfold ManySpend.Rpl.adapterProgram
  have hd : callDraw _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc dig id tape =
    callDraw _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (withReady v (new x)) pc dig id tape := by
    unfold callDraw
    rw [outcome]
  have hd' : callDraw _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      (adapterView (fun _ => 2) (fun x _ => old x) x st) pc dig id tape =
    callDraw _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      (adapterView (fun _ => 2) (fun x _ => new x) x st) pc dig id tape := hd
  have hs' : callStore _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      (adapterView (fun _ => 2) (fun x _ => old x) x st) pc dig id tape =
    callStore _ P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      (adapterView (fun _ => 2) (fun x _ => new x) x st) pc dig id tape := store
  simp only [adapterResult, hd', hs']
  rfl

#print axioms publicStoreAt_ready
#print axioms publicEnvironment_ready
#print axioms retry_window_congr
#print axioms publicAttempt_ready
#print axioms publicOutcome_ready
#print axioms publicStore_ready
#print axioms publicCode_ready
end AspisE2E.F2Morning.Probe
