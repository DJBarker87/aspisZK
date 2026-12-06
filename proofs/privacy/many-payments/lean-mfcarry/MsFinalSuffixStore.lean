import MsFinalProvider
import WireMultiSimReceipt
import MultiKeys
import ProgrammedPrefixInvariant
import ProgrammedSuffixRelation

noncomputable section
open Classical
namespace ManySpend.MsFinal
open ManySpend.WireMulti
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

open HonestCall HonestCall.Rev2 ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open PTOP.AspisPrivacyCertificate62
variable (W : ManySpend.WireMulti.OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (rel : MsFinal.RelSpec rows entry)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : W.Wire → List Bytes)
local notation "Wire" => W.Wire
set_option hygiene false in
local notation "RP" => MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed
open ManySpend.LocalReservation HonestCall.RevPublic

/-- Only a reached later call is constrained. Unused ordinal seeds do not
enter the event or this consequence. -/
theorem later_keys_disjoint (mode : Nat → World)
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (k j : Nat) (real sim : WalletStore)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Q := Bytes) (A := State) (Ctx := Unit)) (r : Request) (x : AspisRR.Public)
    (ne : j ≠ k) (reached : Entry.event (.request j r x) ∈ log)
    (hj : mode j = .simulated)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (WireMulti.protocols rows) mode)
      (MultiKeys.initial (WireMulti.protocols rows) real sim) k d log) :
    ∀ n, SelectedKeys (d.simSamplerCoins j).simCoins n →
      ¬ SelectedKeys (MultiKeys.coins (WireMulti.protocols rows) mode d k) n := by
  intro n hn hk
  apply off
  refine ⟨n,(MultiKeys.mem_batch (WireMulti.protocols rows) mode d k n).mpr hk,
    Or.inr ⟨j,r,x,ne,reached,?_⟩⟩
  apply (MultiKeys.mem_batch (WireMulti.protocols rows) mode d j n).mpr
  simpa only [MultiKeys.coins,hj] using hn


/-- At either endpoint, the actual selected call leaves its simulator store
unchanged outside the selected mode's keys, including a denied request. -/
theorem checked_frame (mode : Nat → World)
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (k : Nat) (r : Request) (st ss : WalletStore) (H : Bytes → State) (state : OracleState Bytes State) :
    SameAt (fun n => ¬ SelectedKeys (MultiKeys.coins (WireMulti.protocols rows) mode d k) n)
      ((pcheckedCall RP (mode k) d k () r st ss).runFrom H state).result.2.2.nonces ss.nonces := by
  cases hm : mode k with
  | real =>
    rw [PrefixInvariant.real_simStore]
    exact fun _ _ => Iff.rfl
  | simulated =>
    simp only [pcheckedCall,PTrace.runFrom]
    split
    · simp only [PTrace.runFrom,runFrom_bind]
      have hp : (RP).base.publicOf d.family () r = r.publicInput := rfl
      rw [hp]
      rw [MultiKeys.coins, hm]
      exact simPhase_frame W rows fallback entry side initial simInitial cost charges serialize exposed k r r.publicInput
        ss (d.simSamplerCoins k) (d.simCodeCoins k) H state
    · exact fun _ _ => Iff.rfl


/-- Whole simulated continuation from an actual endpoint log. No journal
or oracle projection is erased; only the dormant native store may differ. -/
theorem suffix_same_at (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (WireMulti.Seed rows))
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (mode : Nat → World) (k : Nat) (after : ∀ i, k < i → mode i = .simulated)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Q := Bytes) (A := State) (Ctx := Unit))
    (off : ¬ HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (WireMulti.protocols rows) mode)
      (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) k d log)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (st st' ss tt : WalletStore) (i j o : Nat) (H : Bytes → State) (state : OracleState Bytes State)
    (hi : k < i)
    (same : SameAt (fun n => ¬ SelectedKeys (MultiKeys.coins (WireMulti.protocols rows) mode d k) n)
      ss.nonces tt.nonces)
    (incl : ∀ e ∈ entries ((pscheduled RP env (fun _ => .simulated) d C () st ss i j o).runFrom H state).journal, e ∈ log) :
    StoreRelation.Agree
      (fun a b => SameAt (fun n => ¬ SelectedKeys (MultiKeys.coins (WireMulti.protocols rows) mode d k) n)
        a.nonces b.nonces)
      ((pscheduled RP env (fun _ => .simulated) d C () st ss i j o).runFrom H state)
      ((pscheduled RP env (fun _ => .simulated) d C () st' tt i j o).runFrom H state) := by
  apply StoreRelation.simulated_suffix RP _ (fun _ _ _ _ h => h) env d (k+1) H log
    ?_ C () st st' ss tt i j o state (by omega) same incl
  intro i c r ss tt state hi req same
  have later : k < i := by omega
  exact simPhase_relation W rows fallback entry side initial simInitial cost charges serialize exposed i r r.publicInput
    ss tt (d.simSamplerCoins i) (d.simCodeCoins i) H state _ same
    (later_keys_disjoint W rows
      mode d k i initial simInitial log r r.publicInput (by omega) req (after i later) off)


end ManySpend.MsFinal
end
