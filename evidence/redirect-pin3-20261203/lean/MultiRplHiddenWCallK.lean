import MultiRplHiddenWLockstep

/-! Call-`k` bridge (`callK_allowed_withheld`) for `ManySpend.MultiRpl.provider`:
at withheld allowed call `i = k`, dispatches to row `jr := Multi.lookup rows fallback x`
and reduces to `MultiCleanHitAt` via `suffix_lockstep`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRpl.HiddenW

open scoped BigOperators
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

section CallK
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)

local notation "P_all" => MultiTable.protocols rows
local notation "Wire" => ManySpend2.AspisPublication.Publication
local notation "TSeed" => MultiTable.Seed rows

set_option hygiene false in
local notation "RPL_m" => MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed

/-- Clean-hit event for `MultiRpl.provider` at withheld call `k`: the statement `x` in
`cr.callKInfo` determines the row `jr := Multi.lookup rows fallback x` and its tape `sc.tapes jr`. -/
def MultiCleanHitAt (H : Bytes → State) (sc : TSeed) (cr : CleanRec) : Prop :=
  ∃ x ss_k s_k dig_k,
    cr.callKInfo = some (x, ss_k, s_k, dig_k) ∧
    let jr := Multi.lookup rows fallback x
    let row := rows jr
    let P := row.protocol
    ∃ j_sel pub replay,
      callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
        (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
          (fun x _ => row.ready x) x ss_k)
        sc.simCoins dig_k id (sc.tapes jr) = .inr (some (j_sel, pub, replay)) ∧
      ∃ q ∈ forbiddenList cr,
        (∃ a, (q, a) ∈ (evalProgram (effective s_k.patches H)
          (adapterProgram pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
            (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
            (fun x _ => row.ready x) x ss_k sc.simCoins (sc.tapes jr) dig_k)).1.2) ∨
        q ∈ progQueryList (effective s_k.patches H)
          (readTasks (treeTasks pub)
            (finiteReader (publicTRPositions (decodePublic40 (publicTCReader ((sc.tapes jr) j_sel).tc)).queries)
              ((sc.tapes jr) j_sel).tr))

theorem callK_allowed_withheld
    (i b_calls : Nat)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (d : HonestCall.Draw Unit Bytes State TSeed)
    (req : ManySpend.Request) (next : Option (Option Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (j o cap : Nat) (s : OracleState Bytes State)
    (hnext : ∀ y, CallsOK (fun m => m < b_calls) (next y) (i + 1))
    (hs : ∀ e ∈ s.patches, e.2.2 < i)
    (hdec : @decide ((RPL_m).base.allowed c req) ((RPL_m).base.allowedDecidable c req) = true)
    (hnoclash : ∀ m, i < m → m < b_calls →
      ¬ ∃ w, SelectedKeys (d.simSamplerCoins i).simCoins w ∧ SelectedKeys (d.simSamplerCoins m).simCoins w)
    (hcap : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d (.call req false next) c st ss i j o).runFrom d.oracle s).journal) ≤ cap)
    (hread : ∃ o' q, Aux.patchedRead o' q i ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d (.call req false next) c st ss i j o).runFrom d.oracle s).journal) :
    MultiCleanHitAt rows fallback serialize d.oracle (d.simSamplerCoins i)
      (runCleanCap cap d.oracle
        (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
          i Env d (.call req false next) c st ss i j o) s) := by
  let x := (RPL_m).base.publicOf d.family c req
  let sc := d.simSamplerCoins i
  let jr := Multi.lookup rows fallback x
  let row := rows jr
  let P := row.protocol
  let dig := effective s.patches d.oracle x.pubBytes
  let s_dig : OracleState Bytes State := { s with reads := (x.pubBytes, .simulator i .code) :: s.reads }
  let s_dig_clean : OracleState Bytes State := { s with reads := (x.pubBytes, .requester) :: s.reads }
  let p_adap := adapterProgram pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x _ => row.ready x) x ss sc.simCoins (sc.tapes jr) dig
  let r_adap := (plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
    (.simulator i .code) p_adap).runFrom d.oracle s_dig
  have hstep_code :
      (plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
        (.simulator i .code) ((RPL_m).simulateP.code i c req x (sc.simCoins, sc.tapes) ss (d.simCodeCoins i))).runFrom d.oracle s =
      (PTrace.read (.simulator i .code) x.pubBytes (fun a =>
        plift (.simulator i .code) (adapterProgram pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
          (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
          (fun x _ => row.ready x) x ss sc.simCoins (sc.tapes jr) a))).runFrom d.oracle s := rfl
  have hmr : ∀ {P0 Req Pub Q A Ctx R : Type} [DecidableEq Q] (H : Q → A) e (t : PTrace P0 Req Pub Q A Ctx R) s0,
      ((PTrace.mark e t).runFrom H s0).result = (t.runFrom H s0).result := fun _ _ _ _ => rfl
  have hmf : ∀ {P0 Req Pub Q A Ctx R : Type} [DecidableEq Q] (H : Q → A) e (t : PTrace P0 Req Pub Q A Ctx R) s0,
      ((PTrace.mark e t).runFrom H s0).final = (t.runFrom H s0).final := fun _ _ _ _ => rfl
  have hdr : ∀ {P0 Req Pub Q A Ctx R : Type} [DecidableEq Q] (H : Q → A) (v : R) (s0 : OracleState Q A),
      ((PTrace.done (Public := P0) (Request := Req) (Publication := Pub) (Ctx := Ctx) v).runFrom H s0).result = v := fun _ _ _ => rfl
  have hdf : ∀ {P0 Req Pub Q A Ctx R : Type} [DecidableEq Q] (H : Q → A) (v : R) (s0 : OracleState Q A),
      ((PTrace.done (Public := P0) (Request := Req) (Publication := Pub) (Ctx := Ctx) v).runFrom H s0).final = s0 := fun _ _ _ => rfl
  have hcap_ge1 : 1 + totalReads (entries r_adap.journal) +
      totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next none) c st r_adap.result.2 (i + 1) j o).runFrom d.oracle
        (install i r_adap.result.1.2 r_adap.final).1).journal) ≤ cap := by
    simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, hdec, ite_true, Bool.false_eq_true, ite_false,
      runFrom_mark, hmr, hmf, hdr, hdf, simPhaseCall_rpl_runFrom] at hcap
    rw [hstep_code] at hcap
    simp only [entries_runFrom_read, PTrace.runFrom, HonestCall.Rev2.entries_append, entries_inl,
      ManySpend.RplHiddenW.entries_map_inr, entries_nil, List.append_nil, List.nil_append,
      List.cons_append, totalReads_append, totalReads_cons_event, totalReads_cons_read] at hcap
    dsimp only [r_adap, p_adap, s_dig, dig, P, row, jr, sc, x] at hcap ⊢
    omega
  have hread_suf : ∃ o' q, Aux.patchedRead o' q i ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d
      (next none) c st r_adap.result.2 (i + 1) j o).runFrom d.oracle
      (install i r_adap.result.1.2 r_adap.final).1).journal := by
    rcases hread with ⟨o', q, hm⟩
    simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, hdec, ite_true, Bool.false_eq_true, ite_false,
      runFrom_mark, hmr, hmf, hdr, hdf, simPhaseCall_rpl_runFrom] at hm
    rw [hstep_code] at hm
    simp only [PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, RplHiddenW.auxOf_map_inr, auxOf,
      List.append_nil, List.nil_append, List.mem_append] at hm
    rcases hm with (((hhit | hadap) | hinst) | hrest)
    · cases hfp : findPatch s.patches x.pubBytes with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        have hlt := findPatch_owner_lt_of_all s.patches i hs x.pubBytes pt hfp
        cases hhit; omega
    · have hlt := plift_no_patchedRead_of_owner_lt d.oracle (.simulator i .code) p_adap s_dig i hs o' q i hadap
      omega
    · exact (install_aux_no_patchedRead i _ _ o' q i hinst).elim
    · exact ⟨o', q, by dsimp only [r_adap, p_adap, s_dig, dig, P, row, jr, sc, x] at hrest ⊢; exact hrest⟩
  have hfail : r_adap.result.1.2 = [] → r_adap.final = s_dig → False := by
    intro h1 h2
    rcases hread_suf with ⟨o', q, hrest⟩
    rw [h1, h2] at hrest
    exact no_patchedRead_of_ne_k rows fallback entry side initial simInitial cost charges serialize exposed
      Env d (next none) c st _ (i + 1) j o s_dig i (Nat.lt_succ_self i)
      (fun e he => Nat.ne_of_lt (hs e he)) o' q hrest
  cases cap with
  | zero => omega
  | succ cap' =>
    have hclean_eq :
        runCleanCap (cap' + 1) d.oracle
          (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
            i Env d (.call req false next) c st ss i j o) s =
        ⟨x.pubBytes :: (runCleanCap cap' d.oracle
            (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
              i Env d (next none) c st (retainReads ss [(x.pubBytes, dig)]) (i + 1) j o) s_dig_clean).reads,
          (runCleanCap cap' d.oracle
            (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
              i Env d (next none) c st (retainReads ss [(x.pubBytes, dig)]) (i + 1) j o) s_dig_clean).patched,
          some (x, ss, s, dig)⟩ := by
      simp only [cleanCampaign, ite_true, hdec, Bool.false_eq_true, ite_false, runCleanCap]
      rfl
    cases hdraw : callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
        (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
          (fun x _ => row.ready x) x ss)
        sc.simCoins dig id (sc.tapes jr) with
    | inl _ =>
      exfalso
      apply hfail <;> simp only [r_adap, p_adap, adapterProgram, adapterResult, outputReads62, hdraw, plift, lift, embed, PTrace.runFrom]
    | inr opt =>
      cases opt with
      | none =>
        exfalso
        apply hfail <;> simp only [r_adap, p_adap, adapterProgram, adapterResult, outputReads62, hdraw, plift, lift, embed, PTrace.runFrom]
      | some triple =>
        rcases triple with ⟨j_sel, pub, replay⟩
        refine ⟨x, ss, s, dig, ?_, j_sel, pub, replay, hdraw, ?_⟩
        · rw [hclean_eq]
        · by_contra hnohit
          push_neg at hnohit
          let patch_k := (evalProgram (effective s.patches d.oracle) p_adap).1.2
          let treeReads_k := progQueryList (effective s.patches d.oracle)
            (readTasks (treeTasks pub)
              (finiteReader (publicTRPositions (decodePublic40 (publicTCReader ((sc.tapes jr) j_sel).tc)).queries)
                ((sc.tapes jr) j_sel).tr))
          let extra : Bytes → Prop := fun q => (∃ a, (q, a) ∈ patch_k) ∨ q ∈ treeReads_k
          have hmiss_all : ∀ q ∈ forbiddenList (runCleanCap (cap' + 1) d.oracle
              (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
                i Env d (.call req false next) c st ss i j o) s), ¬ extra q := by
            intro q hq he
            rcases he with ⟨a, ha⟩ | ht
            · exact (hnohit q hq).1 a ha
            · exact (hnohit q hq).2 ht
          have hmiss_suf : ∀ q ∈ forbiddenList (runCleanCap cap' d.oracle
              (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
                i Env d (next none) c st (retainReads ss [(x.pubBytes, dig)]) (i + 1) j o) s_dig_clean), ¬ extra q := by
            intro q hq
            apply hmiss_all q
            rw [hclean_eq]
            simp only [forbiddenList] at hq ⊢
            rw [List.cons_append]
            exact List.mem_cons_of_mem x.pubBytes hq
          have hres_adap := plift_runFrom_result_eq
            (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
            d.oracle (.simulator i .code) p_adap s_dig
          have hpat_eq : r_adap.result.1.2 = patch_k := congrArg (fun z => z.1.2) hres_adap.1
          have hql_eq : progQueryList (effective s_dig.patches d.oracle) p_adap = treeReads_k := by
            dsimp only [p_adap, adapterProgram]
            rw [hdraw]
            have hbind_ql : ∀ {R1 R2 : Type} (H0 : Bytes → State) (p1 : Program Bytes State R1) (f : R1 → Program Bytes State R2),
                progQueryList H0 (Program.bind p1 f) = progQueryList H0 p1 ++ progQueryList H0 (f (evalProgram H0 p1)) := by
              intro R1 R2 H0 p1 f
              induction p1 with
              | done v => rfl
              | ask q0 nxt ihp => simp [Program.bind, progQueryList, evalProgram, ihp]
            rw [hbind_ql]
            simp [progQueryList, treeReads_k, s_dig]
          have hrel_post : OracleRel i extra (install i r_adap.result.1.2 r_adap.final).1 s_dig_clean := by
            intro q hq
            have hnot_pat : ∀ e ∈ r_adap.result.1.2, e.1 ≠ q := by
              intro e he heq
              rw [hpat_eq] at he
              exact hq (Or.inl ⟨e.2, heq ▸ he⟩)
            have hfp_eq : findPatch (install i r_adap.result.1.2 r_adap.final).1.patches q = findPatch s_dig_clean.patches q := by
              rw [findPatch_install_of_not_mem i _ _ q hnot_pat, hres_adap.2.1]
            refine ⟨hfp_eq, ?_, ?_⟩
            · rw [install_reads_eq, hres_adap.2.2 q, hql_eq]
              have hnot_tr : q ∉ treeReads_k := fun hm => hq (Or.inr hm)
              simp only [hnot_tr, not_false_eq_true, true_and, s_dig, s_dig_clean, findReader]
              by_cases hxq : x.pubBytes = q <;> simp [hxq]
            · intro pt hfp howner
              rw [hfp_eq] at hfp
              have hlt := findPatch_owner_lt_of_all s.patches i hs q pt hfp
              omega
          have hsr_post : StoreRel (fun w => ¬ SelectedKeys sc.simCoins w) r_adap.result.2 (retainReads ss [(x.pubBytes, dig)]) :=
            adapterProgram_self_frame pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
              P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
              (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
              (fun x => row.ready x) d.oracle (.simulator i .code) s_dig x ss sc.simCoins (sc.tapes jr) dig
          have hcap_suf : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
              (next none) c st r_adap.result.2 (i + 1) j o).runFrom d.oracle
              (install i r_adap.result.1.2 r_adap.final).1).journal) ≤ cap' := by omega
          have hno_suf := suffix_lockstep rows fallback entry side initial simInitial cost charges serialize exposed
            i b_calls extra sc.simCoins Env d (next none) c st r_adap.result.2 (retainReads ss [(x.pubBytes, dig)])
            (i + 1) j o cap' (install i r_adap.result.1.2 r_adap.final).1 s_dig_clean
            (Nat.lt_succ_self i) (hnext none)
            (fun m hm1 hm2 w hwm hwk => hnoclash m (by omega) hm2 ⟨w, hwk, hwm⟩)
            hrel_post hsr_post hcap_suf hmiss_suf
          rcases hread_suf with ⟨o', q, hrest⟩
          exact hno_suf o' q hrest

end CallK
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.callK_allowed_withheld
