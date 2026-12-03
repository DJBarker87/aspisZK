import AspisRRTableAbsLabels

/-! Abstract table-provider seam (`tbl3`, Item 2b: `DeliveredTranscriptPred`):
importing `RplPremFixBPred` alongside `AspisRRTableAbsLabels` exceeded `-M5000` during
elaboration (`tbl3-022`/`023`, `exit=134`), so per brief we state the exact one-row
per-call statement `RowDeliveredTranscriptPred` as a named hypothesis and prove
`AspisRR.FixB.DeliveredTranscriptPred T toIn StmtOK n (absLabels prm T disp) extra`
for ANY provider `T` with `RowDispatch prm T` and ANY `toIn` (zero `RplPremFixBPred` import). -/

set_option autoImplicit false
set_option linter.all false
noncomputable section
open Classical

namespace AspisRR.Table

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2aW3 AspisRR.BlitzB2d AspisRR.RealReuseKS AspisRR.FixB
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
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c
open ManySpend.RplPrem.Labels

private theorem allOutLog_mono_pred {Q A R : Type} {P₁ P₂ : List (Q × A) → R → Prop}
    (h : ∀ a r, P₁ a r → P₂ a r) :
    ∀ (prog : HonestCall.Program Q A R) (acc : List (Q × A)),
      AspisRR.FixB.AllOutLog P₁ prog acc → AspisRR.FixB.AllOutLog P₂ prog acc
  | .done _, _, h1 => h _ _ h1
  | .ask q next, acc, h1 => fun a => allOutLog_mono_pred h (next a) ((q, a) :: acc) (h1 a)

section AbsPred

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (prm : Fin m → RowParams pivot F E)

/-- Named per-row hypothesis for `DeliveredTranscriptPred`: exact one-row statement
proved by `ManySpend.RplPrem.FixB.deliveredTranscriptPred` (at `toIn := ManySpend.RplPrem.toInput parse`). -/
def RowDeliveredTranscriptPred
    (toIn : RplWire → AspisR1.OraclePortStoredExperimentC4.Input)
    (StmtOK : AspisRR.Public → Prop) (n : Nat) : Prop :=
  ∀ (j : Fin m) (i : Nat), i < n → ∀ (c : Unit) (r : ManySpend.Request) (x : AspisRR.Public),
    StmtOK x → ∀ (ss : WalletStore) (sc cc : RowSeed (prm j)),
      let p := prm j
      AspisRR.FixB.AllOutLog (fun acc2 w =>
        match w.1.1 with
        | some pub => ∀ qa ∈ w.1.2,
            TranscriptFrame40 (toIn pub).statement qa.1 →
            ¬ HeadShape BindingShape qa.1 →
            ¬ (∃ root, qa.1 = AspisRR.Fixed.semanticStartAddress (toIn pub).statement root) →
            ∀ s, duplexPred qa.1 = some s →
              s ∈ allAttemptLabels pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
                  p.queryPoint p.foldPoint sc.publicTape ∨
              ∃ root, (AspisRR.Fixed.semanticStartAddress (toIn pub).statement root, s) ∈ acc2
        | none => True)
        (p.phases.code i c r x (sc.simCoins, sc.publicTape) ss cc) []

variable {TSeed Sample TSim : Type}
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (disp : RowDispatch prm T)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- (2b) `DeliveredTranscriptPred` for abstract table provider `T` at `absLabels` (length
`m * 10464`, linear in `m`) and arbitrary `extra`, from the per-row hypothesis
`RowDeliveredTranscriptPred`. -/
theorem abs_deliveredTranscriptPred_of_row
    (toIn : RplWire → AspisR1.OraclePortStoredExperimentC4.Input)
    (StmtOK : AspisRR.Public → Prop) (n : Nat) (extra : List State)
    (hrow : RowDeliveredTranscriptPred prm toIn StmtOK n) :
    AspisRR.FixB.DeliveredTranscriptPred T toIn StmtOK n (absLabels prm T disp) extra := by
  intro i hi c r x hok ss sc cc
  let rIdx := disp.lookup x
  rw [disp.sampler_eq i c r x ss sc]
  dsimp only [AllOutLog]
  rw [disp.code_eq i c r x (disp.simOf sc) ss cc, disp.simProj_simOf rIdx sc]
  refine allOutLog_mono_pred ?_ _ []
    (hrow rIdx i hi c r x hok ss (disp.proj rIdx sc) (disp.proj rIdx cc))
  intro acc2 w h2
  cases hw : w.1.1 with
  | none => trivial
  | some pub =>
    rw [hw] at h2
    intro qa hqa htr hhead hstart s hpred_eq
    rcases h2 qa hqa htr hhead hstart s hpred_eq with hm | hr
    · exact Or.inl (List.mem_append.mpr (Or.inr
        (allAttemptLabels_mem_absLabels prm T disp i sc cc rIdx s hm)))
    · exact Or.inr hr

/-- Specialization of `abs_deliveredTranscriptPred_of_row` at `extra := []`. -/
theorem abs_deliveredTranscriptPred_of_row_nil
    (toIn : RplWire → AspisR1.OraclePortStoredExperimentC4.Input)
    (StmtOK : AspisRR.Public → Prop) (n : Nat)
    (hrow : RowDeliveredTranscriptPred prm toIn StmtOK n) :
    AspisRR.FixB.DeliveredTranscriptPred T toIn StmtOK n (absLabels prm T disp) [] :=
  abs_deliveredTranscriptPred_of_row prm T disp toIn StmtOK n [] hrow

end AbsPred

#check @RowDeliveredTranscriptPred
#check @abs_deliveredTranscriptPred_of_row
#check @abs_deliveredTranscriptPred_of_row_nil

#print axioms abs_deliveredTranscriptPred_of_row
#print axioms abs_deliveredTranscriptPred_of_row_nil

end AspisRR.Table
