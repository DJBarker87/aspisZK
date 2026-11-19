import AspisRR174Phases
import AspisRR170Partition

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisRR.Round174
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round102.install Round163Core.indexedValue
  Round163Core.indexedLog Round168.Fixed.campaign Round168.campaign Round104.materialize

def hiddenCall (j : Fin B) : Fin 2 := ⟨j.val / perCall,by have := j.isLt; dsimp [B,perCall] at *; omega⟩
def hiddenPosition (j : Fin B) : Fin Round168.Fixed.L :=
  ⟨j.val % perCall + 2,by dsimp [perCall,Round168.Fixed.L]; omega⟩

theorem hiddenIndex_inverse (a : Fin 2) (p : Fin Round168.Fixed.L) (h : 2 ≤ p.val) :
    hiddenCall (hiddenIndex a p h) = a ∧ hiddenPosition (hiddenIndex a p h) = p := by
  have := a.isLt
  have := p.isLt
  constructor <;> apply Fin.ext
  all_goals dsimp [hiddenCall,hiddenPosition,hiddenIndex,perCall,Round168.Fixed.L] at *; omega

/-- The sampled hidden coordinate is the label of the actual saved leaf. -/
theorem actual_hidden_label (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin B → State)
    (good : Function.Injective salt) (H : Bytes → State) (j : Fin B) :
    let K := complete (stagedTable coins salt labels) H
    let t := Round168.expand (Round168.decodeCoins coins)
    (Round173.leafAt t K (hiddenCall j) (hiddenPosition j)).label = labels j := by
  intro K t
  change K (Round168.Fixed.indexedAddress t (Round156.base (hiddenCall j).val) K
    (hiddenPosition j).val) = labels j
  have addr := actual_hidden_address coins salt labels good H j
  dsimp only at addr
  rw [(hiddenCoord_parts j).1,(hiddenCoord_parts j).2] at addr
  change Round168.Fixed.indexedAddress t (Round156.base (hiddenCall j).val) K
    (hiddenPosition j).val = hiddenAddress salt j at addr
  rw [addr]
  exact (staged_values coins salt labels good H).2 j

/-- This stopping event retains the actual terminal oracle and its caches.
It has not yet been replaced by a label-independent reference execution. -/
def terminalFirstBad (labels : Fin B → State) (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) : Prop :=
  (eval (Round56.oracle z)
    (Round167.firstUnsafe (fun input => ∃ j, Round56.SuppliedLabel input (labels j))
      (AspisRR.experiment D AspisR33.dV_aspisR33 (.done z.2.1.1)))).2.isSome = true

theorem terminal_first_bad_iff (labels : Fin B → State) (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) :
    terminalFirstBad labels D z ↔
      ∃ input answer, (input,answer) ∈ (Round64.terminal D z).1 ∧
        ∃ j, Round56.SuppliedLabel input (labels j) :=
  Round167.firstUnsafe_hit _ _ _

/-- The original charged terminal event reaches the first eligible-window
input before its answer is given. No submitted-byte or query premise occurs. -/
theorem charged_terminal_first_bad (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (iv : State)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin B → State)
    (good : Function.Injective salt) (H : Bytes → State)
    (charged : Round170.chargedTerminal D iv Round168.Fixed.Q
      (run (complete (stagedTable coins salt labels) H) (Round168.campaign coins f D))) :
    terminalFirstBad labels D
      (run (complete (stagedTable coins salt labels) H) (Round168.campaign coins f D)) := by
  let K := complete (stagedTable coins salt labels) H
  let t := Round168.expand (Round168.decodeCoins coins)
  have charge : Round170.chargedTerminal D iv Round173.queryCap
      (run K (Round168.Fixed.campaign t f D)) := by
    simpa only [Round168.campaign_eq,Round173.queryCap_eq] using charged
  obtain ⟨a,p,input,answer,eligible,read,window⟩ :=
    Round173.terminal_eligible_window t f D K charge.1
  have h := (eligible_iff_unopened t f D iv K charge.2 a p).mp eligible
  let j := hiddenIndex a p h
  have same := hiddenIndex_inverse a p h
  have label := actual_hidden_label coins salt labels good H j
  change (Round173.leafAt t K (hiddenCall j) (hiddenPosition j)).label = labels j at label
  rw [same.1,same.2] at label
  apply (terminal_first_bad_iff labels D _).mpr
  rw [Round168.campaign_eq]
  exact ⟨input,answer,read,j,by simpa only [label] using window⟩

/-- Unnormalized domination on the END experiment. Collision indicators are
kept through pre-sampling; only a nonnegative first-bad score is enlarged. -/
theorem charged_terminal_domination (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.mass (Round168.campaign coins f D)
        (Round170.chargedTerminal D iv Round168.Fixed.Q) ≤
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin B → State =>
          lazyMean (Round104.materialize (Round168.campaign coins f D))
            (stagedTable coins salt labels)
            (fun r => if terminalFirstBad labels D r.2 then (1:ℚ) else 0))
        else 0) := by
  rw [charged_terminal_law]
  apply mean_mono
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    apply mean_mono
    intro labels
    apply Round164.table_score_mono
    intro H
    rw [Round104.materialize_eval]
    by_cases hit : Round170.chargedTerminal D iv Round168.Fixed.Q
        (run (complete (stagedTable coins salt labels) H) (Round168.campaign coins f D))
    · rw [if_pos hit,if_pos (charged_terminal_first_bad coins f D iv salt labels good H hit)]
    · rw [if_neg hit]
      split <;> norm_num
  · simp only [if_neg good,le_refl]

#print axioms hiddenIndex_inverse
#print axioms actual_hidden_label
#print axioms terminal_first_bad_iff
#print axioms charged_terminal_first_bad
#print axioms charged_terminal_domination
end AspisRR.Round174
end
