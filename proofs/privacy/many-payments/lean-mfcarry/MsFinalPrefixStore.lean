import MsFinalProvider
import WireMultiNativeReceipt
import MultiKeys
import ProgrammedPrefixInvariant
import NativePrefixOwnership
import ProgrammedPrefixRequests
import ProgrammedPrefixInclusion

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
open ManySpend.LocalReservation ManySpend.NativeProvenance HonestCall.RevPublic

/-- Reservation provenance through the actual all-real campaign prefix.
The simulator's nonce store remains its initial store. Native additions are
owned by earlier real sampler coordinates; no fresh/accepting premise. -/
theorem prefix_owned (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (WireMulti.Seed rows))
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (k : Nat) (H : Bytes → State) (r : Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom H OracleState.empty).result =
        .selected () r deliver next st ss k j o) :
    OwnedExtension (EarlierKeys (fun j => (d.samplerCoins j).realCoins) k) initial.nonces st.nonces ∧
      ss.nonces = simInitial.nonces := by
  let Inv := fun i (st ss : WalletStore) =>
    OwnedExtension (EarlierKeys (fun j => (d.samplerCoins j).realCoins) i) initial.nonces st.nonces ∧
      ss.nonces = simInitial.nonces
  have read : ∀ i q a st ss, Inv i st ss →
      Inv i ((RP).base.observeRead q a st) ((RP).base.simObserveRead q a ss) := by
    intros
    assumption
  have call : ∀ i c r st ss H state, Inv i st ss →
      Inv (i+1) ((pcheckedCall RP .real d i c r st ss).runFrom H state).result.2.1
        ((pcheckedCall RP .real d i c r st ss).runFrom H state).result.2.2 := by
    intro i c r st ss H state hi
    obtain ⟨own,sim⟩ := hi
    have hc : c = () := Subsingleton.elim _ _
    subst c
    constructor
    · exact earlier_extension_step (fun j => (d.samplerCoins j).realCoins) i _ _ _ own
        (checked_real_owned W rows fallback entry side initial simInitial cost charges serialize exposed
          d i r st ss H state)
    · rw [PrefixInvariant.real_simStore]
      exact sim
  have h := PrefixInvariant.seek_preserves RP env d Inv read call k H C
    () initial simInitial 0 0 0 OracleState.empty (Nat.zero_le _) ⟨extension_refl _ _,rfl⟩
  rw [reached] at h
  exact h.2


/-- Earlier native ownership plus actual reached requests discharges the
foreign-reservation origin premise of off_keyClash_foreign. -/
theorem keys_prefix_same_at (mode : Nat → World)
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (k : Nat) (real sim st ss : WalletStore)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Q := Bytes) (A := State) (Ctx := Unit))
    (before : ∀ j, j < k → mode j = .real)
    (owned : OwnedExtension (EarlierKeys (fun j => (d.samplerCoins j).realCoins) k) real.nonces st.nonces)
    (simStore : ss.nonces = sim.nonces)
    (requests : ∀ j, j < k → ∃ r x, Entry.event (.request j r x) ∈ log)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (WireMulti.protocols rows) mode)
      (MultiKeys.initial (WireMulti.protocols rows) real sim) k d log) :
    SameAt (SelectedKeys (MultiKeys.coins (WireMulti.protocols rows) mode d k))
      st.nonces ss.nonces := by
  have realOrigin : ∀ e ∈ st.nonces,
      e.2 ∈ MultiKeys.initial (WireMulti.protocols rows) real sim d ∨
      ∃ j r x, j ≠ k ∧ Entry.event (.request j r x) ∈ log ∧
        e.2 ∈ MultiKeys.batch (WireMulti.protocols rows) mode d j := by
    obtain ⟨extra,eq,own⟩ := owned
    intro e he
    rw [eq] at he
    rcases List.mem_append.mp he with old | added
    · left
      exact List.mem_append_left _ (List.mem_map.mpr ⟨e,old,rfl⟩)
    · obtain ⟨j,hj,key⟩ := own e added
      obtain ⟨r,x,req⟩ := requests j hj
      right
      refine ⟨j,r,x,by omega,req,?_⟩
      apply (MultiKeys.mem_batch (WireMulti.protocols rows) mode d j e.2).mpr
      simpa only [MultiKeys.coins,before j hj] using key
  have simOrigin : ∀ e ∈ ss.nonces,
      e.2 ∈ MultiKeys.initial (WireMulti.protocols rows) real sim d ∨
      ∃ j r x, j ≠ k ∧ Entry.event (.request j r x) ∈ log ∧
        e.2 ∈ MultiKeys.batch (WireMulti.protocols rows) mode d j := by
    intro e he
    left
    rw [simStore] at he
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  have realNo : ∀ e ∈ st.nonces, ¬ SelectedKeys (MultiKeys.coins (WireMulti.protocols rows) mode d k) e.2 :=
    fun e he hs => off ⟨e.2, (MultiKeys.mem_batch (WireMulti.protocols rows) mode d k e.2).mpr hs, realOrigin e he⟩
  have simNo : ∀ e ∈ ss.nonces, ¬ SelectedKeys (MultiKeys.coins (WireMulti.protocols rows) mode d k) e.2 :=
    fun e he hs => off ⟨e.2, (MultiKeys.mem_batch (WireMulti.protocols rows) mode d k e.2).mpr hs, simOrigin e he⟩
  intro key selected
  constructor
  · rintro ⟨e,he,eq⟩
    exact False.elim (realNo e he (eq ▸ selected))
  · rintro ⟨e,he,eq⟩
    exact False.elim (simNo e he (eq ▸ selected))


/-- Concrete reached prefix store agreement under the charged event itself.
Every foreign-key origin and request-membership premise is discharged by the
native sampler/code and campaign interpreter. The supplied log may be the full
endpoint journal; only inclusion of the actual prefix entries is required. -/
theorem prefix_same_at (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (WireMulti.Seed rows))
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (k : Nat) (H : Bytes → State) (r : Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom H OracleState.empty).result =
        .selected () r deliver next st ss k j o)
    (mode : Nat → World) (before : ∀ j, j < k → mode j = .real)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Q := Bytes) (A := State) (Ctx := Unit))
    (included : ∀ e ∈ entries ((CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom H OracleState.empty).journal, e ∈ log)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (WireMulti.protocols rows) mode)
      (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) k d log) :
    SameAt (SelectedKeys (MultiKeys.coins (WireMulti.protocols rows) mode d k))
      st.nonces ss.nonces := by
  obtain ⟨owned,sim⟩ := prefix_owned W rows fallback entry side rel initial simInitial cost charges serialize exposed env d C k H
    r deliver next st ss j o reached
  have requests := PrefixRequests.seek_requests RP env (fun _ => .real) k d H C
    () initial simInitial 0 0 0 OracleState.empty
  dsimp only at requests
  rw [reached] at requests
  apply keys_prefix_same_at W rows
    mode d k initial simInitial st ss log before owned sim
  · intro a ha
    obtain ⟨r,x,req⟩ := requests a (Nat.zero_le _) ha
    exact ⟨r,x,included _ req⟩
  · exact off


/-- At either adjacent endpoint, absence of the existing coordinate KeyClash
is sufficient for native/simulator prefix nonce-store agreement. The actual
canonical endpoint supplies the log inclusion and all reached provenance. -/
theorem endpoint_prefix_same_at (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (WireMulti.Seed rows))
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (k : Nat) (r : Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty).result =
        .selected () r deliver next st ss k j o)
    (mode : Nat → World) (before : ∀ j, j < k → mode j = .real)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (WireMulti.protocols rows) mode)
      (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) k d
      (entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)) :
    SameAt (SelectedKeys (MultiKeys.coins (WireMulti.protocols rows) mode d k))
      st.nonces ss.nonces := by
  exact prefix_same_at W rows fallback entry side rel initial simInitial cost charges serialize exposed env d C k d.oracle
    r deliver next st ss j o reached mode before _
    (CampaignSplice.prefix_entries_in_canonical RP env mode k before d C ()) off


end ManySpend.MsFinal
end
