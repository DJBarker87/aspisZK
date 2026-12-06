import AspisRRTablePrefixDefs

/-! Abstract table-provider prefix length bounds (`tbl7`, Part 4):
`table_hCallsBelow`, `table_hPatchLen`, and `table_hPriorLen`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TablePrefix

open HonestCall HonestCall.Rev2
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.T1AssemblyPivot PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll7 AspisRR.FixB.Swap
open AspisRR.Seam.Generic AspisRR.Seam3.Generic
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.Table AspisRR.TableB4

attribute [local irreducible] callDraw execute treeTasks

section PrefixLen
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)

/-- `hCallsBelow`: every delivered successful call ordinal in `simJournal` is `< calls`. -/
theorem table_hCallsBelow
    (Env : EnvP F TSeed) (C : CampP F) (calls : Nat) (hCalls : CallsBelow calls C) :
    ∀ d owner, ShownByD (simJournal T Env () C d) owner → owner < calls :=
  callsBelow_of_shownByD T Env () calls C hCalls

/-- `hPatchLen`: `tableEarlierPatchesOf` has length `≤ calls * P` under `ProviderPatchCapBelow T calls P`. -/
theorem table_hPatchLen
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat} (P : Nat)
    (td : TableDraw D calls TSeed)
    (hcap : AspisRR.FixC.Swap.ProviderPatchCapBelow T calls P) :
    ∀ (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed),
      (tableEarlierPatchesOf T Env C td owner table real sim).length ≤ calls * P := by
  intro owner table real sim
  unfold tableEarlierPatchesOf
  rw [List.length_map]
  exact (callPrefixRun_patches_length_le T Env () C calls owner.val P
    (Nat.le_of_lt owner.isLt) hcap _).2

/-- `hPriorLen`: `tablePriorReadsOf` (including the prepended anchor `x.pubBytes` when reached
and allowed) has length `≤ b.work + S + I + b.submissions * 1111` under the journal budget premises. -/
theorem table_hPriorLen
    (rd : RowDispatch prm T)
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (b : HonestCall.Budget) (S I : Nat)
    (td : TableDraw D calls TSeed)
    (hBudget : ∀ (table : ↥D → State) (real sim : Fin calls → TSeed),
      Budgeted b (entries (simJournal T Env () C (td.draw table real sim))))
    (hReads : ∀ (table : ↥D → State) (real sim : Fin calls → TSeed),
      readsFrom (entries (simJournal T Env () C (td.draw table real sim))) simSide ≤ S ∧
      readsFrom (entries (simJournal T Env () C (td.draw table real sim))) verOrigin ≤ I) :
    ∀ (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed),
      (tablePriorReadsOf T Env C td owner table real sim).length ≤
        b.work + S + I + b.submissions * 1111 := by
  intro owner table real sim
  let d0 := td.draw table real sim
  have htot : readsFrom (entries (simJournal T Env () C d0)) (fun _ => true) ≤
      b.work + S + I + b.submissions * 1111 := by
    have h1 := readsFrom_all_le_split (entries (simJournal T Env () C d0))
    have h2 := Nat.add_le_add (Nat.add_le_add (hBudget table real sim).1 (hReads table real sim).1)
      (hReads table real sim).2
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_add_right _ _))
  unfold tablePriorReadsOf
  dsimp only
  cases hres : (callPrefixRun T Env () C owner.val d0).result with
  | inl _ =>
    exact (callPrefixRun_reads_length_le_budget T Env () C b S I owner.val d0
      (hBudget table real sim) (hReads table real sim)).2.2.2
  | inr h =>
    dsimp only
    cases hal : @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (callPrefixRun_reads_length_le_budget T Env () C b S I owner.val d0
        (hBudget table real sim) (hReads table real sim)).2.2.2
    | true =>
      simp only [↓reduceIte, List.length_cons]
      have hJ := simJournal_at_call_allowed T Env () C owner.val d0 h hres hal
      let z := callPrefixRun T Env () C owner.val d0
      let x := T.base.publicOf d0.family h.c h.r
      let zPre := (preTrace T owner.val h.c h.r x h.ss (d0.simSamplerCoins owner.val)
        (d0.simCodeCoins owner.val)).runFrom d0.oracle z.final
      have hraw_le : (callPrefixRawReads T Env () C owner.val d0).length ≤
          readsFrom (entries z.journal) (fun _ => true) :=
        rawReadAddrs_length_le_readsFrom d0.oracle _ OracleState.empty
      have hzPre_ge : 1 ≤ readsFrom (entries zPre.journal) (fun _ => true) := by
        have hread_pos : ∀ {R : Type} (H : Bytes → State) (o : Origin) (q : Bytes)
            (next : State → PTrace AspisRR.Public ManySpend.Request RplWire Bytes State Unit R)
            (s : OracleState Bytes State),
            1 ≤ readsFrom (entries ((PTrace.read o q next).runFrom H s).journal) (fun _ => true) := by
          intro R H o q next s
          simp only [PTrace.runFrom, entries_inl, readsFrom, List.filter_cons]
          exact Nat.succ_pos _
        have hmark : ∀ {R : Type} (e : Event AspisRR.Public ManySpend.Request RplWire Unit)
            (Tr : PTrace AspisRR.Public ManySpend.Request RplWire Bytes State Unit R),
            readsFrom (entries ((PTrace.mark e Tr).runFrom d0.oracle z.final).journal) (fun _ => true) =
            readsFrom (entries (Tr.runFrom d0.oracle z.final).journal) (fun _ => true) := by
          intro R e Tr
          simp [PTrace.runFrom, entries_inl, readsFrom]
        dsimp only [zPre, preTrace]
        rw [rd.sampler_eq]
        dsimp only [plift, embed, lift, PTrace.bind]
        rw [rd.code_eq]
        change 1 ≤ readsFrom (entries (
          (PTrace.mark (.samplerStarts owner.val)
            (PTrace.mark (.codeStarts owner.val)
              (PTrace.read (.simulator owner.val .code) x.pubBytes _))).runFrom d0.oracle z.final).journal)
            (fun _ => true)
        rw [hmark, hmark]
        exact hread_pos d0.oracle (.simulator owner.val .code) x.pubBytes _ z.final
      have hrf_append : ∀ (l1 l2 : Log (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := RplWire) (Q := Bytes) (A := State) (Ctx := Unit)),
          readsFrom (l1 ++ l2) (fun _ => true) =
            readsFrom l1 (fun _ => true) + readsFrom l2 (fun _ => true) := by
        intro l1 l2; simp [readsFrom, List.filter_append, List.length_append]
      have hsum_le : readsFrom (entries z.journal) (fun _ => true) +
          readsFrom (entries zPre.journal) (fun _ => true) ≤
          readsFrom (entries (simJournal T Env () C d0)) (fun _ => true) := by
        dsimp only [z, zPre, x]
        rw [hJ]
        simp only [entries_append, hrf_append]
        omega
      change (callPrefixRawReads T Env () C owner.val d0).length + 1 ≤ _
      exact Nat.le_trans (Nat.add_le_add hraw_le hzPre_ge) (Nat.le_trans hsum_le htot)

end PrefixLen

end AspisRR.TablePrefix

#check @AspisRR.TablePrefix.table_hCallsBelow
#check @AspisRR.TablePrefix.table_hPatchLen
#check @AspisRR.TablePrefix.table_hPriorLen
#print axioms AspisRR.TablePrefix.table_hCallsBelow
#print axioms AspisRR.TablePrefix.table_hPatchLen
#print axioms AspisRR.TablePrefix.table_hPriorLen
