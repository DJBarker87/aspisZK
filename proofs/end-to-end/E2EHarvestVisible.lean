import E2EHarvestFeeCampaign
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisRefine.BorrowFix43
open AspisR1 OraclePortStoredExperimentC4 SpendRelation FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.Exhaustiveness
open AspisE2E.OracleRow AspisE2E.FaithfulVaultEffect.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS AspisE2E.PortH.G3
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Logged28 AspisE2E.PortH.Accept AspisE2E.PortH.G4

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {H : Bytes → State} {pool : solana_pubkey.Pubkey} {dc : DataCells} {lc : LamportCells}
  {env : InvocationSyscalls7} {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}
  {runs : List (Submission Bytes State EntryContext Bool)}

open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Combined30 AspisE2E.PortH.Night.Sha

open AspisE2E.CostK
open AspisE2E.DriverReplay (project)
open AspisV8R19.OracleProgramOps


abbrev VisibleCall := (c : ShaCall Unit) ×' (c.Answer × ShaHistory)

/-- Only the selecting program's own reads and the returned ABI result. -/
def visibleTransactions (projectTx : List VisibleCall → List ObservedTransaction13)
    (fs : List (ShaFrame Unit)) := projectTx (fs.map ShaFrame.visible)

theorem visible_transactions_eq {S : Type}
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (projectTx : List VisibleCall → List ObservedTransaction13) :
    visibleTransactions projectTx (eval H (canonicalShaCampaign dc lc select step n state [])).2 =
      visibleTransactions projectTx (eval H (shaCampaign dc lc select step n state [])).2 :=
  congrArg projectTx (canonicalShaCampaign_trace dc lc select step H n state []).1

attribute [local instance] Classical.propDecidable

def committedTerminals (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :=
  ts.flatMap fun t =>
    if t.1.committed then t.1.instructions.filter (fun e => decide (terminalRoot pool e)) else []

def delivered (pool : solana_pubkey.Pubkey) : Execution21 → VisibleCall → Prop
  | .call ix accounts _ _ _ _ _, event =>
    ∃ slot rent out own, event =
      ⟨.terminal (terminalInput pool accounts ix.data.slice slot rent),
        Result.ok ((core.result.Result.Ok (), (), ()), out), own⟩
  | _, _ => False

/-- The selected subsequence preserves multiplicity and chronological order.
Other calls, including successes in subsequently rolled-back transactions,
stay in the complete stream and are still charged. -/
def orderedDelivery (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (stream : List VisibleCall) : Prop :=
  ∃ picked, List.Sublist picked stream ∧
    List.Forall₂ (delivered pool) (committedTerminals pool ts) picked

private theorem atRoot {es : List Execution21} {picked : List VisibleCall} {e : Execution21}
    (paired : List.Forall₂ (delivered pool) es picked) (here : e ∈ es) :
    ∃ event ∈ picked, delivered pool e event := by
  induction paired with
  | nil => contradiction
  | cons hd _ ih =>
    rcases List.mem_cons.mp here with rfl | h
    · exact ⟨_, List.mem_cons_self, hd⟩
    obtain ⟨event, hm, he⟩ := ih h
    exact ⟨event, List.mem_cons_of_mem _ hm, he⟩

theorem ordered_success {ts : List ObservedTransaction13} {fs : List (ShaFrame Unit)}
    {tx : ObservedTransaction13} {e : Execution21}
    (paired : orderedDelivery pool ts (fs.map ShaFrame.visible))
    (ht : tx ∈ ts) (hc : tx.1.committed = true) (he : e ∈ tx.1.instructions)
    (terminal : terminalRoot pool e) : successAt fs pool e := by
  obtain ⟨picked, sub, rel⟩ := paired
  have member : e ∈ committedTerminals pool ts := by
    refine List.mem_flatMap.mpr ⟨tx, ht, ?_⟩
    simp only [hc, ↓reduceIte]
    exact List.mem_filter.mpr ⟨he, decide_eq_true terminal⟩
  obtain ⟨event, hev, matchEvent⟩ := atRoot rel member
  obtain ⟨⟨call, answer, own, hist⟩, mem, eq⟩ := List.mem_map.mp (sub.subset hev)
  subst event
  cases e with
  | atom _ _ => exact False.elim terminal
  | seq _ _ => exact False.elim terminal
  | call ix accounts sg b a ok body =>
    obtain ⟨slot, rent, out, reads, eq⟩ := matchEvent
    unfold ShaFrame.visible at eq
    dsimp only at eq
    cases eq
    exact ⟨slot, rent, out, own, hist, mem⟩

#print axioms visible_transactions_eq
#print axioms ordered_success
end AspisE2E.PortH.RuntimeNP
