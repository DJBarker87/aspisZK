import MsFinalCutReal
import MsFinalCutSim

noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.MsFinal.Cut
open ManySpend.MsFinal
open ManySpend.WireMulti
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.AspisPrivacyCertificate55fP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
set_option hygiene false in
local notation "Wire" => W.Wire
variable (W : ManySpend.WireMulti.OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable {m : Nat}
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
variable (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (n : Nat) (rest : MultiCampaign.Rest (WireMulti.protocols rows))
    (other : Fin n → Seed) (kF : Fin n)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
set_option hygiene false in
local notation "d0" => MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside
set_option hygiene false in
local notation "p" => prefixProgram RP env kF.val d0 C ()
set_option hygiene false in
local notation "start" => startRA RP env kF.val d0 C () (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback)
set_option hygiene false in
local notation "a" => fun i : Candidate p => MsFinal.Candidates.dataAt rows fallback (start i)
set_option hygiene false in
local notation "Ps" => fun i : Candidate p => MsFinal.Candidates.protocolAt rows fallback (start i)
variable (outside : Bytes → State) (Q1 Q2 : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => WireMulti.FullPub.reply W Ps a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test

set_option hygiene false in
local notation "Tapes" => (∀ j, Multi.TapeFor (WireMulti.protocols rows) j)
@[irreducible] def cutR (h : AU a → State) (r σ : PC50) (t : (Tapes)) : ℚ :=
  PTOP.T1AssemblyPivot.indicator (test (pobservation (pscheduledExecution RP env (cutoff (kF.val+1)) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h)))) = true)
@[irreducible] def cutS (h : AU a → State) (r σ : PC50) (t : (Tapes)) : ℚ :=
  PTOP.T1AssemblyPivot.indicator (test (pobservation (pscheduledExecution RP env (cutoff kF.val) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h)))) = true)
@[irreducible] def cutN (h : AU a → State) (r : PC50) : ℚ :=
  PTOP.T1AssemblyPivot.indicator (nativeRaw a (MultiFullPublication.encode Ps a) (select p) ob h r = true)
@[irreducible] def cutK (h : AU a → State) (σ : PC50) : ℚ :=
  let i := stmtOf (select p) ob h
  publicKernel (Ps i) (MultiFullPublication.encode Ps a) (pubView (a i).s (a i).store) σ
    (h (addressIn a i (anchor57 (a i).s (a i).store))) (fun o => G4 (rawDet a i) ob (h,o) = true)
@[irreducible] def cutJ (h : AU a → State) (σ : PC50) (t : (Tapes)) : ℚ :=
  match (evalProgram (extendTable (addressUnion a) outside h) p).result with
  | .selected _ r _ _ _ ss _ _ _ => PTOP.T1AssemblyPivot.indicator (CutObserver.jointAfter RP env (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other (extendTable (addressUnion a) outside h)) test
      (evalProgram (extendTable (addressUnion a) outside h) p) (fun q => q = r.publicInput.pubBytes) (extendTable (addressUnion a) outside h)
      (WireMulti.adapterAt W rows fallback serialize r.publicInput ss (⟨σ,σ,t⟩ : Seed)
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)).1 = true)
  | .finished _ => 0
@[irreducible] def cutRA (h : AU a → State) : Prop := CutObserver.RA RP (evalProgram (extendTable (addressUnion a) outside h) p) = true
@[irreducible] def cutBR (h : AU a → State) (r σ : PC50) (t : (Tapes)) : Prop :=
  HonestCall.RevPublic.KeyClash (MultiKeys.batch (WireMulti.protocols rows) (cutoff (kF.val+1))) (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h)) (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (kF.val+1)) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h))).journal) ∨ ProgrammingBad kF.val (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (kF.val+1)) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h))).journal)
@[irreducible] def cutBS (h : AU a → State) (r σ : PC50) (t : (Tapes)) : Prop :=
  HonestCall.RevPublic.KeyClash (MultiKeys.batch (WireMulti.protocols rows) (cutoff kF.val)) (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h)) (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h))).journal) ∨ ProgrammingBad kF.val (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h))).journal)
@[irreducible] def cutSame (h : AU a → State) (σ : PC50) : Prop :=
  match (evalProgram (extendTable (addressUnion a) outside h) p).result with
  | .selected _ r _ _ st ss _ _ _ => (Allowed (Multi.schedulePolicy rows entry) r →
      ManySpend.LocalReservation.SameAt (SelectedKeys σ) st.nonces ss.nonces)
  | .finished _ => True

theorem front_ordinal (h : AU a → State) :
    CampaignSplice.OrdinalK kF.val (evalProgram (extendTable (addressUnion a) outside h) p).result := by
  have l := CampaignSplice.leaves_run (CampaignSplice.OrdinalK kF.val) (extendTable (addressUnion a) outside h) _
    (CampaignSplice.seek_leaves RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0) OracleState.empty
  have e : evalProgram (extendTable (addressUnion a) outside h) p = (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0).runFrom
      (extendTable (addressUnion a) outside h) OracleState.empty := by
    unfold prefixProgram
    convert fold_run (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial
      0 0 0) OracleState.empty using 4 <;> first | rfl | exact Subsingleton.elim _ _
  rw [e]; exact l

theorem cut_nonra_branch
    (capacity : ∀ h : AU a → State, readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (h : AU a → State) (hra : ¬ cutRA W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h) :
    (∀ r σ t, cutR W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test h r σ t =
              cutS W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test h r σ t) ∧
    (∀ r, cutN W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test h r = 0) ∧
    (∀ σ, cutK W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test h σ = 0) := by
  unfold cutRA at hra
  have notRA : CutObserver.RA RP (evalProgram (extendTable (addressUnion a) outside h) p) = false := by simpa using hra
  obtain ⟨same, nz, kz⟩ := nonra_point W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test h notRA (capacity h)
  refine ⟨?_, ?_, ?_⟩
  · intro r σ t; unfold cutR cutS; rw [same (⟨r,σ,t⟩ : Seed)]
  · intro r; unfold cutN; rw [nz r]; unfold PTOP.T1AssemblyPivot.indicator; simp
  · intro σ; unfold cutK; exact kz σ

theorem cut_real_branch
    (capacity : ∀ h : AU a → State, readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (afterNative : ∀ (h : AU a → State) obs, queries (extendTable (addressUnion a) outside h)
      (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2)
    (h : AU a → State) (hra : cutRA W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h)
    (r σ : PC50) (t : Tapes)
    (hb : ¬ cutBR W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h r σ t) :
    cutR W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test h r σ t =
    cutN W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test h r := by
  unfold cutRA at hra
  unfold cutBR at hb
  have ord := front_ordinal W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h
  unfold CutObserver.RA at hra
  cases hres : (evalProgram (extendTable (addressUnion a) outside h) p).result with
  | finished z => rw [hres] at hra; simp at hra
  | selected c' r' deliver next st ss i j o =>
    rw [hres] at hra ord
    have hi : i = kF.val := ord
    subst hi
    have allowed : Allowed (Multi.schedulePolicy rows entry) r' := of_decide_eq_true hra
    have core := real_point W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test h (⟨r,σ,t⟩ : Seed) r' deliver next st ss j o hres allowed
      (fun hk => hb (Or.inl hk)) (fun hp => hb (Or.inr hp)) (capacity h) (afterNative h)
    unfold cutR cutN
    rw [core]

theorem cut_sim_branch
    (h : AU a → State) (hra : cutRA W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h)
    (r σ : PC50) (t : Tapes)
    (hb : ¬ cutBS W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h r σ t) :
    cutS W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test h r σ t =
    cutJ W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test h σ t := by
  unfold cutRA at hra
  unfold cutBS at hb
  have ord := front_ordinal W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h
  unfold CutObserver.RA at hra
  cases hres : (evalProgram (extendTable (addressUnion a) outside h) p).result with
  | finished z => rw [hres] at hra; simp at hra
  | selected c' r' deliver next st ss i j o =>
    rw [hres] at hra ord
    have hi : i = kF.val := ord
    subst hi
    have allowed : Allowed (Multi.schedulePolicy rows entry) r' := of_decide_eq_true hra
    have core := sim_point W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test h (⟨r,σ,t⟩ : Seed) r' deliver next st ss j o hres allowed
      (fun hk => hb (Or.inl hk)) (fun hp => hb (Or.inr hp))
    unfold cutS cutJ
    rw [core, hres]
    rfl

theorem cut_same_bad_branch
    (h : AU a → State) (r σ : PC50) (t : Tapes)
    (hns : ¬ cutSame W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h σ) :
    cutBS W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h r σ t := by
  unfold cutSame at hns
  unfold cutBS
  have ord := front_ordinal W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h
  cases hres : (evalProgram (extendTable (addressUnion a) outside h) p).result with
  | finished z => rw [hres] at hns; simp at hns
  | selected c' r' deliver next st ss i j o =>
    rw [hres] at hns ord
    have hi : i = kF.val := ord
    subst hi
    have allowed : Allowed (Multi.schedulePolicy rows entry) r' := Classical.byContradiction (fun na => hns (fun ha => absurd ha na))
    have notSame : ¬ ManySpend.LocalReservation.SameAt (SelectedKeys σ) st.nonces ss.nonces :=
      fun hs => hns (fun _ => hs)
    left
    exact same_bad W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h (⟨r,σ,t⟩ : Seed) r' deliver next st ss j o hres allowed notSame

end ManySpend.MsFinal.Cut
end
