import MultiRplHiddenWClean

/-! External-program suffix lockstep (`ext_lockstep_suffix_m`) for `ManySpend.MultiRpl.provider`,
split from `MultiRplHiddenWLockstep` to stay comfortably under `-M5000`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRpl.HiddenW

open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.LocalReservation ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplHiddenW
open ManySpend.FiniteTree ManySpend.TraceFold
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

section ExtLockstep
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)

set_option hygiene false in
local notation "RPL_m" => MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed

theorem ext_lockstep_suffix_m {R : Type}
    (k : Nat) (extra : Bytes → Prop) (keys : State → Prop) (H : Bytes → State) (o : HonestCall.Origin)
    (p : Program Bytes State R) (st ss1 ss2 : WalletStore)
    (cont : R × WalletStore × WalletStore → CleanTrace)
    (s1 s2 : OracleState Bytes State) (cap : Nat)
    (hrel : OracleRel k extra s1 s2) (hsr : StoreRel keys ss1 ss2)
    (hcap : totalReads (entries ((embed (external (RPL_m).base o p st ss1)).runFrom H s1).journal) ≤ cap)
    (hmiss : ∀ q ∈ forbiddenList (runCleanCap cap H (extClean o p st ss2 cont) s2), ¬ extra q) :
    let r1 := (embed (external (RPL_m).base o p st ss1)).runFrom H s1
    (∀ o' q, Aux.patchedRead o' q k ∉ auxOf r1.journal) ∧
    ∃ cap' s2' ss2',
      cap' + totalReads (entries r1.journal) = cap ∧
      OracleRel k extra r1.final s2' ∧
      StoreRel keys r1.result.2.2 ss2' ∧
      (∀ q ∈ forbiddenList (runCleanCap cap' H (cont (r1.result.1, r1.result.2.1, ss2')) s2'), ¬ extra q) := by
  induction p generalizing st ss1 ss2 s1 s2 cap with
  | done r =>
    simp only [external, embed, PTrace.runFrom, auxOf, entries_nil, totalReads, List.filter_nil, List.length_nil, Nat.add_zero]
    exact ⟨fun _ _ hm => by simp at hm, cap, s2, ss2, rfl, hrel, hsr, hmiss⟩
  | ask q0 next ih =>
    have h1 : embed (external (RPL_m).base o (Program.ask q0 next) st ss1) =
        PTrace.read o q0 (fun a => embed (external (RPL_m).base o (next a)
          (observeRead q0 a st) (observeRead q0 a ss1))) := rfl
    rw [h1] at hcap ⊢
    rw [entries_runFrom_read, totalReads_cons_read] at hcap
    cases cap with
    | zero => omega
    | succ cap =>
      simp only [extClean, runCleanCap, forbiddenList] at hmiss
      rw [List.cons_append] at hmiss
      have hq0 : ¬ extra q0 := hmiss q0 List.mem_cons_self
      obtain ⟨hfp, _, hne_k⟩ := hrel q0 hq0
      have heff : effective s1.patches H q0 = effective s2.patches H q0 := by
        simp only [effective, hfp]
      have hcap' : totalReads (entries ((embed (external (RPL_m).base o (next (effective s1.patches H q0))
          (observeRead q0 (effective s1.patches H q0) st) (observeRead q0 (effective s1.patches H q0) ss1))).runFrom H { s1 with reads := (q0, o) :: s1.reads }).journal) ≤ cap := by
        omega
      have hmiss' : ∀ q ∈ forbiddenList (runCleanCap cap H
          (extClean o (next (effective s1.patches H q0))
            (observeRead q0 (effective s1.patches H q0) st)
            (observeRead q0 (effective s1.patches H q0) ss2) cont)
          { s2 with reads := (q0, o) :: s2.reads }), ¬ extra q := by
        rw [heff]; intro q hq; exact hmiss q (List.mem_cons_of_mem q0 hq)
      obtain ⟨hno, cap', s2', ss2', hsum, hrel', hsr', hmiss''⟩ := ih (effective s1.patches H q0)
        (observeRead q0 (effective s1.patches H q0) st)
        (observeRead q0 (effective s1.patches H q0) ss1)
        (observeRead q0 (effective s1.patches H q0) ss2)
        { s1 with reads := (q0, o) :: s1.reads } { s2 with reads := (q0, o) :: s2.reads } cap
        (oracleRel_read hrel o o q0) (storeRel_observeRead keys q0 _ hsr) hcap' hmiss'
      refine ⟨fun o' q hm => ?_, cap', s2', ss2', ?_, hrel', hsr', hmiss''⟩
      · simp only [PTrace.runFrom, auxOf, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
        rcases hm with hhit | hrest
        · cases hfp0 : findPatch s1.patches q0 with
          | none => rw [hfp0] at hhit; simp [auxOf] at hhit
          | some pt =>
            rw [hfp0] at hhit; simp only [auxOf, List.mem_singleton] at hhit
            cases hhit; exact hne_k pt hfp0 rfl
        · exact hno o' q hrest
      · rw [entries_runFrom_read, totalReads_cons_read]; omega

end ExtLockstep
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.ext_lockstep_suffix_m
