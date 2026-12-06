import RplCallBlocked
import RplProvider

noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeArithmetic27P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler ManySpend.FiniteTree
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Attempt
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader supportT Finset.univ attemptAddressCarrier
variable (D : Finset Bytes)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

set_option hygiene false in
local notation "Seed" => ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint

open ManySpend.TraceFold
variable (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

private theorem eval_returns {Q A R : Type} (H : Q → A) (p : HonestCall.Program Q A R) :
    AspisRR.RealDelivered.returns p (evalProgram H p) := by
  induction p with
  | done r => rfl
  | ask q next ih => exact ⟨H q,ih (H q)⟩

/-- All actual executions of the auxiliary adapter keep its recorded store. -/
theorem adapterProgram_eval_store (x : AspisRR.Public) (st : WalletStore) (pc : PC50)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (dig : State) (H : Bytes → State) :
    (evalProgram H (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available x st pc tape dig)).2 =
    (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).2 :=
  adapterProgram_store pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 serialize variant available x st pc tape dig _ (eval_returns H _)

/-- The selected map retains the effective anchor on every input table. -/
theorem selectedTapeSwap_callAnchor (v : PublicView) (pc : PC50) (outside : Bytes → State)
    (s : HonestCall.Rev2.OracleState Bytes State) (q0 : Bytes) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    callAnchor D outside s q0
      (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 D (callBlocked D s q0) cover v pc (callAnchor D outside s q0) (H,tape)).1 =
      callAnchor D outside s q0 H := by
  apply effective_congr_at
  by_cases hq : q0 ∈ D
  · simp only [extendTable, dif_pos hq]
    exact selectedTapeSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D (callBlocked D s q0) cover v pc (callAnchor D outside s q0)
      (H,tape) ⟨q0,hq⟩ (callBlocked_anchor D s q0 hq)
  · simp only [extendTable, dif_neg hq]

/-- Equality of the COMPLETE adapter next store, including retained history,
for the selected tree map and its retained call-time effective anchor. -/
theorem selectedTapeSwap_adapterStore (x : AspisRR.Public) (st : WalletStore) (pc : PC50)
    (outside : Bytes → State) (s : HonestCall.Rev2.OracleState Bytes State) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    let anchor := callAnchor D outside s x.pubBytes
    let m := selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D (callBlocked D s x.pubBytes) cover
      (adapterView variant available x st) pc anchor (H,tape)
    (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc m.2 (anchor m.1)).2 =
    (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape (anchor H)).2 := by
  dsimp only
  rw [selectedTapeSwap_callAnchor pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D cover]
  unfold adapterResult
  dsimp only
  rw [← selectedTapeSwap_store pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D (callBlocked D s x.pubBytes) cover
    (adapterView variant available x st) pc (callAnchor D outside s x.pubBytes) id H tape]

/-- The auxiliary program's actual next store agrees with the original adapter
under the finite selected coupling. Its extra reads require no freshness premise
for this store equality. -/
theorem selectedTapeSwap_adapterProgram_store (x : AspisRR.Public) (st : WalletStore) (pc : PC50)
    (outside : Bytes → State) (s : HonestCall.Rev2.OracleState Bytes State) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (evalOracle : Bytes → State) :
    let anchor := callAnchor D outside s x.pubBytes
    let m := selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D (callBlocked D s x.pubBytes) cover
      (adapterView variant available x st) pc anchor (H,tape)
    (evalProgram evalOracle (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available x st pc m.2 (anchor m.1))).2 =
    (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape (anchor H)).2 := by
  dsimp only
  rw [adapterProgram_eval_store]
  exact selectedTapeSwap_adapterStore pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D cover serialize variant available x st pc outside s H tape

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.adapterProgram_eval_store
#print axioms ManySpend.Rpl.selectedTapeSwap_callAnchor
#print axioms ManySpend.Rpl.selectedTapeSwap_adapterStore
#print axioms ManySpend.Rpl.selectedTapeSwap_adapterProgram_store
