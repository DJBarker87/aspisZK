import F2MorningEscapeSwap
import F2MorningReplayCarrier
import MultiRplLawSpec
import MultiRplB4Openings
import MultiCarrier
import AspisRRTableGlueCarrier
import AspisRRTableInst
import MultiRpl

/-! Zero raw-SHA escape for `MultiTable.provider` under `MultiCampaign.commonCarrier`,
and off-domain call-read parity between `MultiTable.provider` and `MultiRpl.provider`
under `tableFullCarrier`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace AspisE2E.F2Morning.Probe

open Classical HonestCall HonestCall.Rev2 V1Close
open AspisRR.RealCoupling AspisRR.RealSwap AspisRR.Table AspisRR.TableGlue AspisRR.Seam3.Generic
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.PrefixCandidates ManySpend.TraceFold
open ManySpend.Rpl ManySpend.MultiRpl.Openings ManySpend.FiniteLaw ManySpend.FiniteTree
open PTOP PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

attribute [local irreducible] callDraw callStore tapeExpect Finset.univ Fintype.card
attribute [local irreducible] adapterResult sourceVariant publicTRPositions publicTCReader protocolLayout

private theorem install_reads_eq {Q A : Type} [DecidableEq Q]
    (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    (install owner p s).1.reads = s.reads := by
  induction p generalizing s with
  | nil => rfl
  | cons qa rest ih =>
    simp only [install]
    cases classify s qa.1 <;> exact ih _

private theorem findPatch_install_of_read {Q A : Type} [DecidableEq Q]
    (owner : Nat) (p : Patch Q A) (s : OracleState Q A) {q : Q}
    (hr : findReader s.reads q ≠ none) :
    findPatch (install owner p s).1.patches q = findPatch s.patches q := by
  induction p generalizing s with
  | nil => rfl
  | cons qa rest ih =>
    simp only [install]
    by_cases he : qa.1 = q
    · subst he
      have hcl : classify s qa.1 ≠ .installed := by
        unfold classify
        cases hfr : findReader s.reads qa.1 with
        | none => exact absurd hfr hr
        | some o => simp
      cases hc : classify s qa.1 with
      | installed => exact absurd hc hcl
      | readBefore _ => exact ih s hr
      | patchedBefore _ => exact ih s hr
    · cases classify s qa.1 with
      | installed =>
        dsimp only
        rw [ih { s with patches := (qa.1, qa.2, owner) :: s.patches } hr, findPatch_cons_ne qa.1 q qa.2 owner _ he]
      | readBefore _ => exact ih s hr
      | patchedBefore _ => exact ih s hr

private theorem plift_bind_eq {Public Req Pub Q A Ctx R S : Type}
    (o : Origin) (p : Program Q A R) (k : R → Program Q A S) :
    (plift (Public := Public) (Request := Req) (Publication := Pub) (Ctx := Ctx) o (p.bind k)) =
      (plift o p).bind (fun r => plift o (k r)) := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [Program.bind, plift, lift, embed, PTrace.bind]
    congr 1; funext a; exact ih a

private theorem plift_readTasks_in_dom {Public Req Pub Ctx : Type}
    (dom : Finset Bytes) (o : Origin) (tasks : List Task)
    (htasks : ∀ t ∈ tasks, ∀ tr : TreeReader, t.address tr ∈ dom)
    (H : Bytes → State) :
    ∀ (tr : TreeReader) (s : OracleState Bytes State),
      (¬ escapes dom H (plift (Public := Public) (Request := Req) (Publication := Pub) (Ctx := Ctx) o
          (readTasks tasks tr)) s) ∧
      (((plift (Public := Public) (Request := Req) (Publication := Pub) (Ctx := Ctx) o
          (readTasks tasks tr)).runFrom H s).final.patches = s.patches) ∧
      (∀ q, q ∉ dom →
        findReader (((plift (Public := Public) (Request := Req) (Publication := Pub) (Ctx := Ctx) o
          (readTasks tasks tr)).runFrom H s).final.reads) q = findReader s.reads q) := by
  induction tasks with
  | nil =>
    intro tr s
    exact ⟨by simp [readTasks, plift, lift, embed, escapes, rawReadAddrs], rfl, fun _ _ => rfl⟩
  | cons t rest ih =>
    intro tr s
    have ht : t.address tr ∈ dom := htasks t List.mem_cons_self tr
    have hrest : ∀ t' ∈ rest, ∀ tr', t'.address tr' ∈ dom :=
      fun t' ht' => htasks t' (List.mem_cons_of_mem _ ht')
    have hrec := ih hrest (setLabel tr t.target (effective s.patches H (t.address tr)))
      { s with reads := (t.address tr, o) :: s.reads }
    refine ⟨?_, ?_, ?_⟩
    · intro hEsc
      rcases hEsc with ⟨q, hq, hqd⟩
      simp only [readTasks, plift, lift, embed, rawReadAddrs] at hq
      cases hp : findPatch s.patches (t.address tr) with
      | some p =>
        simp only [hp, effective] at hq hrec
        exact hrec.1 ⟨q, hq, hqd⟩
      | none =>
        simp only [hp, effective, List.mem_cons] at hq hrec
        rcases hq with rfl | hq'
        · exact hqd ht
        · exact hrec.1 ⟨q, hq', hqd⟩
    · exact hrec.2.1
    · intro q hq
      change findReader ((plift (Public := Public) (Request := Req) (Publication := Pub) (Ctx := Ctx) o
        (readTasks rest (setLabel tr t.target (effective s.patches H (t.address tr))))).runFrom H
        { s with reads := (t.address tr, o) :: s.reads }).final.reads q = findReader s.reads q
      rw [hrec.2.2 q hq]
      have hne : t.address tr ≠ q := fun he => hq (he ▸ ht)
      simp [findReader, hne]

section Concrete
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore)
variable (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
variable (serialize : PVSim.Causal.Serializer8)
variable (exposed : ManySpend2.AspisPublication.Publication → List Bytes)

local notation "P_all" => MultiTable.protocols rows
local notation "Wire" => ManySpend2.AspisPublication.Publication

/-- Every supported draw of `MultiRpl.lawInd` has zero raw-SHA escape on
`MultiTable.provider` once `dom` contains `MultiCampaign.commonCarrier`. -/
theorem rp_no_escape_of_commonCarrier
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (n : Nat) (rest : MultiCampaign.Rest (P_all)) (wallet : Law PC50)
    (U : Fin (n + 1) → (Fin n → MultiTable.Seed rows) → Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (dom : Finset Bytes)
    (hcommon : MultiCampaign.commonCarrier (P_all)
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
      env n rest wallet U C ⊆ dom)
    (d : Draw Unit Bytes State (MultiTable.Seed rows))
    (hd : d ∈ (MultiRpl.lawInd (P_all) dom n rest wallet).weights.map Prod.fst) :
    ¬ campaignEscapes
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
      env () C dom d := by
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  obtain ⟨s, hs, h1, h2, h3⟩ := lawInd_support_simCoins_ownCoins (P_all) n rest wallet dom d hd
  obtain ⟨sim, hsim, rfl⟩ := List.mem_map.mp hs
  let d0 := MultiCampaign.drawOracle (P_all) n rest sim rest.outside
  rintro ⟨q, hq, hqd⟩
  have htrace : pscheduled RP env (fun _ => World.simulated) d C () RP.base.initial RP.base.simInitial 0 0 0 =
      pscheduled RP env (fun _ => World.simulated) d0 C () RP.base.initial RP.base.simInitial 0 0 0 :=
    pscheduled_sim_congr RP env d d0 (Subsingleton.elim _ _) h1 h2 h3 C () RP.base.initial RP.base.simInitial 0 0 0
  rw [htrace] at hq
  have hmem : q ∈ addresses (fold (pscheduled RP env (fun _ => World.simulated) d0 C ()
      RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty) :=
    rawReadAddrs_mem_fold _ d.oracle OracleState.empty hq
  have hcut : ManySpend.CampaignCarrier.program RP env (fun _ => fun i => cutoff (0 : Fin (n + 1)).val i)
      (fun other => MultiCampaign.drawOracle (P_all) n rest other rest.outside) C () sim =
      fold (pscheduled RP env (fun _ => World.simulated) d0 C () RP.base.initial RP.base.simInitial 0 0 0)
        OracleState.empty := by
    have hmode : (fun i => cutoff (0 : Fin (n + 1)).val i) = (fun _ => World.simulated) := by
      funext i; simp [cutoff]
    simp only [ManySpend.CampaignCarrier.program, hmode, d0]
    congr 1; exact Subsingleton.elim _ _
  have hcc : q ∈ MultiCampaign.commonCarrier (P_all) RP env n rest wallet U C :=
    ManySpend.CampaignCarrier.hybridCarrier_queries RP env
      (tapeLaw (Multi.tableSeedLaw (P_all) wallet) n) U (fun j => cutoff j.val)
      (fun other => MultiCampaign.drawOracle (P_all) n rest other rest.outside) C ()
      sim (by unfold ManySpend.FiniteLaw.support; exact (@List.mem_toFinset _ (Classical.decEq _) _ _).mpr hsim)
      0 (by rwa [hcut])
  exact hqd (hcommon hcc)

theorem rp_escape_mass_zero
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (n : Nat) (rest : MultiCampaign.Rest (P_all)) (wallet : Law PC50)
    (U : Fin (n + 1) → (Fin n → MultiTable.Seed rows) → Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (dom : Finset Bytes)
    (hcommon : MultiCampaign.commonCarrier (P_all)
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
      env n rest wallet U C ⊆ dom) :
    (MultiRpl.lawInd (P_all) dom n rest wallet).mass
      (campaignEscapes
        (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
        env () C dom) = 0 := by
  have hzero := HonestCall.Rev2.mass_congr_support
    (MultiRpl.lawInd (P_all) dom n rest wallet)
    (campaignEscapes
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
      env () C dom)
    (fun _ => False)
    (fun d hd => ⟨fun h => rp_no_escape_of_commonCarrier rows fallback entry side initial simInitial
      cost charges serialize exposed env n rest wallet U C dom hcommon d hd h, False.elim⟩)
  rw [hzero]
  simp [HonestCall.Law.mass]

private theorem treeTasks_mem_dom
    (extra dom : Finset Bytes)
    (hdom : tableFullCarrier (AspisRR.Table.multiRowParams rows serialize) extra ⊆ dom)
    (j : Fin m) (v : PublicView) (pc : PC50) (dig : State)
    (tape : Multi.TapeFor (P_all) j)
    (k : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (hobs : callDraw pivot (P_all j).g (P_all j).base (P_all j).words (protocolLayout (P_all j))
      (P_all j).tower (P_all j).ext (P_all j).terminal (P_all j).queryPoint (P_all j).foldPoint
      (P_all j).earlyGuard (P_all j).traceGuard (P_all j).guard4 v pc dig id tape =
      .inr (some (k, pub, replay))) :
    ∀ t ∈ treeTasks pub, ∀ tr : TreeReader, t.address tr ∈ dom := by
  intro t ht tr
  unfold treeTasks at ht
  rcases List.mem_append.mp ht with hleaf | hnode
  · unfold leafTasks at hleaf
    rcases List.mem_flatMap.mp hleaf with ⟨q, hq, ht'⟩
    rcases List.mem_map.mp ht' with ⟨idx, _, rfl⟩
    have hcov := attemptAddressCarrier_subset_of_tableFullCarrier
      (AspisRR.Table.multiRowParams rows serialize) extra dom hdom j
    have hmem := row_leafAddrsInAttemptCarrier (P_all) j v pc dig tape k pub replay hobs q hq idx
    exact hcov hmem
  · rcases List.mem_flatMap.mp hnode with ⟨l, _, hlev⟩
    unfold levelTasks at hlev
    rcases List.mem_flatMap.mp hlev with ⟨q, _, ht'⟩
    rcases List.mem_map.mp ht' with ⟨idx, _, rfl⟩
    exact hD_nodes_of_tableFullCarrier (AspisRR.Table.multiRowParams rows serialize) extra dom hdom _ _

/-- Every extra read of `MultiRpl.provider` lies in `tableFullCarrier`, so
`MultiTable.provider` and `MultiRpl.provider` satisfy `CallReadsOffDomSame`. -/
theorem multiRpl_callReadsOffDomSame
    (extra dom : Finset Bytes) (n : Nat)
    (hdom : tableFullCarrier (AspisRR.Table.multiRowParams rows serialize) extra ⊆ dom) :
    CallReadsOffDomSame
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
      (MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed)
      dom n := by
  intro i _ c r x ss s u v
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  let s1 := { s with reads := (x.pubBytes, .simulator i .code) :: s.reads }
  let dig1 := effective s.patches u.1 x.pubBytes
  let dig2 := effective s.patches v.1 x.pubBytes
  let pRP := simPhaseCall RP i c r x ss u.2.1 u.2.2
  let pRPL := simPhaseCall RPL i c r x ss v.2.1 v.2.2
  have hRP_eq : pRP =
      .mark (.samplerStarts i) (.mark (.codeStarts i)
        (.read (.simulator i .code) x.pubBytes fun dig =>
          let z := adapterResult pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
            (fun x _ => row.ready x) serialize x ss u.2.1.simCoins (u.2.1.tapes j) dig
          .program i z.1.2 (.done (z.1.1, z.2)))) := rfl
  have hRPL_eq : pRPL =
      .mark (.samplerStarts i) (.mark (.codeStarts i)
        (.read (.simulator i .code) x.pubBytes fun dig =>
          (plift (.simulator i .code) (adapterProgram pivot P.g P.base P.words (protocolLayout P)
            P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            serialize (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
            (fun x _ => row.ready x) x ss v.2.1.simCoins (v.2.1.tapes j) dig)).bind
            fun z => .program i z.1.2 (.done (z.1.1, z.2)))) := rfl
  have hAdap : ∀ dig,
      (¬ escapes dom v.1 (plift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.simulator i .code)
          (adapterProgram pivot P.g P.base P.words (protocolLayout P)
            P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            serialize (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
            (fun x _ => row.ready x) x ss v.2.1.simCoins (v.2.1.tapes j) dig)) s1) ∧
      (((plift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.simulator i .code)
          (adapterProgram pivot P.g P.base P.words (protocolLayout P)
            P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            serialize (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
            (fun x _ => row.ready x) x ss v.2.1.simCoins (v.2.1.tapes j) dig)).runFrom v.1 s1).final.patches =
          s1.patches) ∧
      (∀ q, q ∉ dom →
        findReader (((plift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.simulator i .code)
          (adapterProgram pivot P.g P.base P.words (protocolLayout P)
            P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            serialize (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
            (fun x _ => row.ready x) x ss v.2.1.simCoins (v.2.1.tapes j) dig)).runFrom v.1 s1).final.reads) q =
          findReader s1.reads q) := by
    intro dig
    unfold adapterProgram
    dsimp only
    cases hobs : callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
        (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
          (fun x _ => row.ready x) x ss) v.2.1.simCoins dig id (v.2.1.tapes j) with
    | inl _ => exact ⟨by simp [plift, lift, embed, escapes, rawReadAddrs], rfl, fun _ _ => rfl⟩
    | inr opt =>
      cases opt with
      | none => exact ⟨by simp [plift, lift, embed, escapes, rawReadAddrs], rfl, fun _ _ => rfl⟩
      | some tri =>
        rcases tri with ⟨k, pub, replay⟩
        rw [plift_bind_eq]
        have htr := fun tr0 => plift_readTasks_in_dom (Public := AspisRR.Public) (Req := ManySpend.Request)
          (Pub := Wire) (Ctx := Unit) dom (.simulator i .code) (treeTasks pub)
          (treeTasks_mem_dom rows serialize extra dom hdom j _ _ _ _ k pub replay hobs) v.1 tr0 s1
        refine ⟨?_, ?_, ?_⟩
        · rw [escapes_bind]
          rintro (h1 | h2)
          · exact (htr _).1 h1
          · simp [plift, lift, embed, escapes, rawReadAddrs] at h2
        · rw [runFrom_bind]
          simpa [plift, lift, embed, PTrace.runFrom] using (htr _).2.1
        · intro q hq
          rw [runFrom_bind]
          simpa [plift, lift, embed, PTrace.runFrom] using (htr _).2.2 q hq
  constructor
  · change escapes dom u.1 pRP s ↔ escapes dom v.1 pRPL s
    have hL : escapes dom u.1 pRP s ↔ (findPatch s.patches x.pubBytes = none ∧ x.pubBytes ∉ dom) := by
      rw [hRP_eq]
      unfold escapes
      simp only [rawReadAddrs]
      cases hp : findPatch s.patches x.pubBytes <;> simp
    have hR : escapes dom v.1 pRPL s ↔ (findPatch s.patches x.pubBytes = none ∧ x.pubBytes ∉ dom) := by
      rw [hRPL_eq]
      have hTail : ∀ dig, ¬ escapes dom v.1
          ((plift (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := Wire) (Ctx := Unit) (.simulator i .code)
            (adapterProgram pivot P.g P.base P.words (protocolLayout P)
              P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
              serialize (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
              (fun x _ => row.ready x) x ss v.2.1.simCoins (v.2.1.tapes j) dig)).bind
            fun z => .program i z.1.2 (.done (z.1.1, z.2))) s1 := by
        intro dig
        rw [escapes_bind]
        rintro (h1 | h2)
        · exact (hAdap dig).1 h1
        · simp [escapes, rawReadAddrs] at h2
      unfold escapes at hTail ⊢
      simp only [rawReadAddrs]
      cases hp : findPatch s.patches x.pubBytes with
      | some p =>
        simp only [effective, hp]
        exact ⟨fun h => (hTail p.1 h).elim, fun h => by simp at h⟩
      | none =>
        simp only [effective, hp, List.mem_cons]
        constructor
        · rintro ⟨q, rfl | hm, hqd⟩
          · exact ⟨trivial, hqd⟩
          · exact (hTail (v.1 x.pubBytes) ⟨q, hm, hqd⟩).elim
        · rintro ⟨_, hqd⟩
          exact ⟨x.pubBytes, Or.inl rfl, hqd⟩
    exact hL.trans hR.symm
  · intro q hq
    change (findReader (pRP.runFrom u.1 s).final.reads q = none ∧
        findReader (pRPL.runFrom v.1 s).final.reads q = none) ∨
      (findPatch (pRP.runFrom u.1 s).final.patches q = findPatch s.patches q ∧
        findPatch (pRPL.runFrom v.1 s).final.patches q = findPatch s.patches q)
    by_cases hfr : findReader s1.reads q = none
    · left
      have hr1 : findReader (pRP.runFrom u.1 s).final.reads q = none := by
        rw [hRP_eq]; simp only [PTrace.runFrom, install_reads_eq]; exact hfr
      have hr2 : findReader (pRPL.runFrom v.1 s).final.reads q = none := by
        rw [hRPL_eq]; simp only [PTrace.runFrom, runFrom_bind, install_reads_eq]
        rw [(hAdap dig2).2.2 q hq]; exact hfr
      exact ⟨hr1, hr2⟩
    · right
      have hp1 : findPatch (pRP.runFrom u.1 s).final.patches q = findPatch s.patches q := by
        rw [hRP_eq]; simp only [PTrace.runFrom]
        exact findPatch_install_of_read i _ s1 hfr
      have hp2 : findPatch (pRPL.runFrom v.1 s).final.patches q = findPatch s.patches q := by
        rw [hRPL_eq]; simp only [PTrace.runFrom, runFrom_bind]
        have hfr2 : findReader (((plift (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := Wire) (Ctx := Unit) (.simulator i .code)
            (adapterProgram pivot P.g P.base P.words (protocolLayout P)
              P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
              serialize (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
              (fun x _ => row.ready x) x ss v.2.1.simCoins (v.2.1.tapes j) dig2)).runFrom v.1 s1).final.reads) q ≠ none := by
          rw [(hAdap dig2).2.2 q hq]; exact hfr
        rw [findPatch_install_of_read i _ _ hfr2, (hAdap dig2).2.1]
      exact ⟨hp1, hp2⟩

end Concrete

#print axioms rp_no_escape_of_commonCarrier
#print axioms rp_escape_mass_zero
#print axioms multiRpl_callReadsOffDomSame
end AspisE2E.F2Morning.Probe
