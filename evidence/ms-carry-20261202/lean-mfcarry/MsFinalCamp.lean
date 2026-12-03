import MsFinalProgDrop
import WireMultiSimReceipt
import CampaignFootprint
import AspisCampaignCall
import ReplayLogLength
import CampaignHorizon
import FootprintTDef

/-! Per-call read/PB envelopes and prefix footprint bound for `MsFinal.provider`. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq

noncomputable section
open Classical

namespace ManySpend.MsFinal.Multi2
open ManySpend.WireMulti ManySpend.MsFinal

open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.TraceFold ManySpend.CampaignBound
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

set_option hygiene false in
local notation "Wire" => W.Wire

section MultiProviderBounds

variable (W : ManySpend.WireMulti.OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (rel : MsFinal.RelSpec rows entry)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)

set_option hygiene false in
local notation "RP" => MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Seed" => WireMulti.Seed rows

theorem multi_phase_embed
    (d : Draw Unit Bytes State Seed) (i : Nat) (r : ManySpend.Request) (x : AspisRR.Public)
    (st : WalletStore) (sc cc : Seed) :
    embed (phaseCall ((RP).base.honest d.family) (.sampler i) (.code i) i () r x st sc cc) =
      PTrace.mark (.samplerStarts i) (PTrace.mark (.codeStarts i)
        (embed (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          (let j := Multi.lookup rows fallback x
           let row := rows j
           let P := row.protocol
           WireMulti.nativeCode W pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
             P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
             i () r x (Multi.scheduleFamily rows entry r.note) sc.realCoins st
             (Multi.projectSeed (WireMulti.protocols rows) j cc))))) := rfl

theorem multi_simPhase_read_count
    (i : Nat) (r : ManySpend.Request) (x : AspisRR.Public) (st : WalletStore) (sc cc : Seed)
    (H : Bytes → State) (state : OracleState Bytes State) :
    readCount (entries ((simPhaseCall RP i () r x st sc cc).runFrom H state).journal) = 1 := by
  have hsp : simPhaseCall RP i () r x st sc cc =
      simPhaseCall (WireMulti.provider W rows fallback entry side initial simInitial cost charges serialize exposed)
        i () r x st sc cc := rfl
  rw [hsp, WireMulti.simPhase_trace]
  cases hp : findPatch state.patches x.pubBytes <;>
    simp only [PTrace.runFrom, hp, entries_inl, entries_inr, entries_append,
      entries_map_inr, entries_nil, List.nil_append, List.append_nil, readCount]

/-- Per-call read envelope of `MsFinal.provider` in both worlds. -/
theorem multi_call_reads {dq : DecidableEq Bytes} (world : World)
    (d : Draw Unit Bytes State Seed) (i : Nat) (x : Unit) (r : ManySpend.Request)
    (st ss : WalletStore) (H : Bytes → State) (s : OracleState Bytes State) :
    readCount (entries ((pcheckedCall RP world d i x r st ss).runFrom H s).journal) ≤
      ManySpend.Capacity.providerReadCap := by
  obtain rfl : dq = (instDecidableEqList : DecidableEq Bytes) := Subsingleton.elim _ _
  cases x
  have cap1 : 1 ≤ ManySpend.Capacity.providerReadCap := by
    rw [ManySpend.Capacity.providerReadCap_eq]; omega
  cases world
  · simp only [pcheckedCall, checkedCall, embed, entries_mark_run, readCount_cons_event]
    split
    · simp only [embed, entries_mark_run, readCount_cons_event, embed_bind, entries_bind_run, readCount_app,
        multi_phase_embed]
      simp only [readCount_cons_event, embed, PTrace.runFrom, entries_nil, readCount,
        Nat.add_zero]
      let j := Multi.lookup rows fallback r.publicInput
      let row := rows j
      let P := row.protocol
      exact ManySpend.Capacity.native_effective_read_envelope _ _ H s (.code i) _
    · simp only [embed, entries_mark_run, readCount_cons_event, PTrace.runFrom, entries_nil, readCount]
      exact Nat.zero_le _
  · simp only [pcheckedCall, entries_mark_run, readCount_cons_event]
    split
    · simp only [entries_mark_run, readCount_cons_event, entries_bind_run, readCount_app]
      rw [multi_simPhase_read_count]
      simp only [PTrace.runFrom, entries_nil, readCount, Nat.add_zero]
      exact cap1
    · simp only [PTrace.runFrom, entries_nil, readCount]
      exact Nat.zero_le _

theorem multi_simPhase_pb
    (i : Nat) (r : ManySpend.Request) (x : AspisRR.Public) (st : WalletStore) (sc cc : Seed) :
    ManySpend.CampaignBound.PB (simPhaseCall RP i () r x st sc cc) 1437 := by
  have hsp : simPhaseCall RP i () r x st sc cc =
      simPhaseCall (WireMulti.provider W rows fallback entry side initial simInitial cost charges serialize exposed)
        i () r x st sc cc := rfl
  rw [hsp, WireMulti.simPhase_trace]
  simp only [ManySpend.CampaignBound.PB]
  intro dig
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  exact ⟨PublicCampaign.drawPatches_length pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 _ _ _ _, trivial⟩

/-- Per-call programmed-point envelope of `MsFinal.provider` in both worlds. -/
theorem multi_call_pb (world : World)
    (d : Draw Unit Bytes State Seed) (i : Nat) (x : Unit) (r : ManySpend.Request)
    (st ss : WalletStore) :
    ManySpend.CampaignBound.PB (pcheckedCall RP world d i x r st ss) 1437 := by
  cases x
  cases world
  · exact ManySpend.CampaignBound.PB_mono _ 0 1437 (ManySpend.CampaignBound.PB_embed _) (by omega)
  · simp only [pcheckedCall, ManySpend.CampaignBound.PB]
    split
    · simp only [ManySpend.CampaignBound.PB]
      refine ManySpend.CampaignBound.PB_bind _ _ 1437 0 1437
        (multi_simPhase_pb W rows fallback entry side rel initial simInitial cost charges serialize exposed _ _ _ _ _ _)
        ?_ rfl
      intro z
      simp only [ManySpend.CampaignBound.PB]
    · simp only [ManySpend.CampaignBound.PB]

/-- Prefix footprint bound for `MsFinal.Prog.front` on any `CBounded` campaign. -/
theorem multi_front_footprint
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (V Pw : Nat)
    (verifyReads : ∀ (pub : Wire) (H : Bytes → State), ManySpend.FiniteTree.queries H (env.verify pub) ≤ V)
    (ownReads : ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : Seed) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (env.ownProve x pub w seed) ≤ Pw)
    (r s c p : Nat) (hB : ManySpend.CampaignBound.CBounded C r s c p)
    (mode : Nat → World) (j : Nat) (d : Draw Unit Bytes State Seed) :
    (ManySpend.ProgBad.footprint (MsFinal.Prog.front W rows fallback entry side rel initial simInitial cost charges
      serialize exposed env C mode j d).final).length ≤
      ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap r s c p + c * 1437 := by
  have h := ManySpend.CampaignBound.seek_footprint RP env (dq := inferInstance)
    V Pw ManySpend.Capacity.providerReadCap verifyReads ownReads
    (fun world d i x r st ss H s => multi_call_reads W rows fallback entry side rel initial simInitial cost charges
      serialize exposed (dq := inferInstance) world d i x r st ss H s)
    1437
    (fun world d i x r st ss => multi_call_pb W rows fallback entry side rel initial simInitial cost charges
      serialize exposed world d i x r st ss)
    mode j d d.oracle C r s c p hB ()
  unfold MsFinal.Prog.front
  simp only [ManySpend.ProgBad.footprint, List.length_append, List.length_map]
  exact h

end MultiProviderBounds

end ManySpend.MsFinal.Multi2
end
