import AspisRR182ReferenceBudget
import AspisRR182PublicPhase

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round182
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round174.twoCallProgram Round181.actualRoots

def publicSuffix {O : Type} (post : Reply → Reply → Program Bytes State O)
    (roots : Fin 2 → State) : Program Bytes State O :=
  post (some (Round155.proofInput Round155.fixedPublic (roots 0)))
    (some (Round155.proofInput Round155.fixedPublic (roots 1)))

/-- The suffix budgets are the original END first-read and distinct-window
budgets, including every verifier read and all initially installed inputs. -/
theorem campaign_suffix_budgets {O : Type} (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    firstReads emptyTable (eval H
      (publicSuffix post (Round181.actualRoots (Round168.decodeCoins coins) H))).1 ≤ Q ∧
    Round178.distinctW (eval H
      (publicSuffix post (Round181.actualRoots (Round168.decodeCoins coins) H))).1 ≤ W := by
  have q := Round181.captured_suffix_queries (Round168.expand (Round168.decodeCoins coins)) post H
  rw [Round179.two_call_public_eval,Round87.capture_eval] at q
  have w := windows H
  rw [Round179.two_call_public_eval,Round87.capture_eval] at w
  constructor
  · simpa only [publicSuffix,Round181.actualRoots,Fin.val_zero,Fin.val_one] using q.trans (queries H)
  · simpa only [publicSuffix,Round181.actualRoots,Fin.val_zero,Fin.val_one] using w

/-- The independent public reference's cap preserves the actual campaign's
entire suffix at every completion, including a pre-sampled completion. -/
theorem campaign_reference_preserves {O : Type} (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    let p := publicSuffix post (Round181.actualRoots (Round168.decodeCoins coins) H)
    eval H (budgetReference Q W [] p) = ((eval H p).1,some (eval H p).2) := by
  exact reference_preserves_budgeted_suffix Q W _ H
    (campaign_suffix_budgets coins post Q W queries windows H)

/-- The concrete reference uses only roots and its own public transcript.
Its first-read kernel has exactly three terms, with the original caps. -/
theorem public_reference_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (post : Reply → Reply → Program Bytes State O) :
    mean (fun roots : Fin 2 → State => lazyMean (publicProgram roots) emptyTable (fun pub =>
      mean (fun values : Fin M → State =>
        lazyMean (budgetReference Q W [] (publicSuffix post roots))
          (Round167.cacheWrites pub.1 emptyTable) (fun r =>
            if ∃ input answer, (input,answer) ∈ r.1 ∧
              Round177.danger labels seeds guards seedDecode guardDecode values input
            then (1:ℚ) else 0)))) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  apply le_trans (mean_mono (fun roots => ?_)) (le_of_eq (mean_const _))
  apply Round102.lazyMean_bound
  intro H
  exact budget_reference_three_term M B S G W Q labels seeds guards seedDecode guardDecode
    (publicSuffix post roots) _

#print axioms campaign_suffix_budgets
#print axioms campaign_reference_preserves
#print axioms public_reference_three_term
end AspisRR.Round182
end
