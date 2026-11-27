import AspisRR182Stopped
import AspisRR180Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round183
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round174.twoCallProgram Round174.honestPair Round174.pairLog
  Round174.stagedTable Round181.actualRoots mean phaseProgram

/-- Capture changes only the observation, not the oracle law. -/
theorem capture_lazy {O : Type} (p : Program Bytes State O) (t : Table Bytes State)
    (score : View Bytes State (View Bytes State O) → ℚ) :
    lazyMean (Round87.capture p) t score = lazyMean p t (fun r => score (r.1,r)) := by
  apply cached_eval_transport
  intro H
  rw [Round87.capture_eval]

/-- The full-guard hit probability of the capped public reference at the
oracle `K = complete t H`; this is the right side of round 182's terminal
domination, as a function of the pre-sampled completion. -/
def referenceAt {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat) (H : Bytes → State) : ℚ :=
  let t := Round174.stagedTable coins salt labels
  let K := complete t H
  let seeds := Round168.decodeCoins coins
  lazyMean (Round182.budgetReference Q W [] (Round182.publicSuffix post (Round181.actualRoots seeds K)))
    (Round181.publicBackground K (Round181.actualRoots seeds K))
    (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
      Round181.fullDanger seeds K labels input then (1:ℚ) else 0)

/-- The honest-pair view is scored by the reference at any completion that
realizes it. Round 182 gives the bound at each realizing completion; this
definition makes no claim that the realizing completion is unique. -/
def viewReference {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (v : View Bytes State (Reply × Reply)) : ℚ :=
  if h : ∃ H, eval (complete (Round174.stagedTable coins salt labels) H)
      (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) = v
  then referenceAt coins salt labels post Q W h.choose else 0

/-- The terminal score of the original suffix, run after the honest pair view
`v`, with the cache that view leaves behind. -/
def suffixScore {O : Type} (coins : Fin Round168.coinCount)
    (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (iv : State) (Q : Nat)
    (t : Table Bytes State) (v : View Bytes State (Reply × Reply)) : ℚ :=
  lazyMean (post v.2.1 v.2.2) (Round167.cacheWrites v.1 t)
    (Round181.cleanTerminalScore labels iv Q v.1)

theorem suffix_score_at {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State O) (iv : State) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    let t := Round174.stagedTable coins salt labels
    suffixScore coins labels post iv Q t
      (eval (complete t H) (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))) ≤
      referenceAt coins salt labels post Q W H := by
  intro t
  have step := Round182.staged_terminal_capped_reference coins salt labels good post iv Q W
    queries windows H
  dsimp only at step
  have eq : eval (complete t H) (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) =
      (Round174.pairLog (Round168.expand (Round168.decodeCoins coins)) (complete t H),
        (some (Round155.proofInput Round155.fixedPublic
          (Round181.actualRoots (Round168.decodeCoins coins) (complete t H) 0)),
         some (Round155.proofInput Round155.fixedPublic
          (Round181.actualRoots (Round168.decodeCoins coins) (complete t H) 1)))) := by
    rw [Round174.honest_pair_eval,(Round179.pair_replies _ _).1,(Round179.pair_replies _ _).2]
    simp only [Round181.actualRoots,Fin.val_zero,Fin.val_one]
  rw [eq]
  unfold suffixScore referenceAt
  simp only [Round182.publicSuffix] at step ⊢
  exact step

/-- The terminal clean score of the original END-shaped experiment, for every
suffix, is dominated by the capped public reference scored at the honest-pair
view. Collision stays inside the original score; no good branch is normalized.
This is round 182's pointwise domination integrated over the honest pair. -/
theorem terminal_le_view_reference {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State O) (iv : State) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    lazyMean (phaseProgram coins salt (fun l r => Round87.capture (post l r)))
      (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q) ≤
    lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
      (Round174.stagedTable coins salt labels) (viewReference coins salt labels post Q W) := by
  rw [← staged_phase_law coins salt labels good _ (cleanSuffixScore labels iv Q)]
  have split : Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
      (fun l r => Round87.capture (post l r)) =
      bind (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
        (fun r => Round87.capture (post r.1 r.2)) := by
    unfold Round174.twoCallProgram
    rfl
  rw [split,lazy_bind]
  apply Round164.table_score_mono
  intro H
  have inner : ∀ v : View Bytes State (Reply × Reply),
      lazyMean (Round87.capture (post v.2.1 v.2.2)) (Round167.cacheWrites v.1
        (Round174.stagedTable coins salt labels))
        (fun s => cleanSuffixScore labels iv Q (v.1 ++ s.1,s.2)) =
      suffixScore coins labels post iv Q (Round174.stagedTable coins salt labels) v := by
    intro v
    rw [capture_lazy]
    rfl
  rw [inner]
  unfold viewReference
  have realized : ∃ H', eval (complete (Round174.stagedTable coins salt labels) H')
      (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) =
      eval (complete (Round174.stagedTable coins salt labels) H)
      (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) := ⟨H,rfl⟩
  rw [dif_pos realized]  -- dif_pos
  have key := suffix_score_at coins salt labels good post iv Q W queries windows realized.choose
  have same := realized.choose_spec
  dsimp only at key
  rw [same] at key
  exact key

#print axioms capture_lazy
#print axioms suffix_score_at
/-- The exact remaining statement after `terminal_le_view_reference`: the
averaged honest-pair lazy law of the view reference is within the three-term
bound. It is a Prop, assumed nowhere in this round. The sum is unnormalized and
keeps the injective-salt indicator outside the label mean. -/
def ViewReferenceTarget {O : Type} (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat) : Prop :=
  mean (fun coins : Fin Round168.coinCount =>
    mean (fun salt : Fin Round168.Fixed.N → State =>
      if Function.Injective salt then
        mean (fun labels : Fin Round174.B → State =>
          lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
            (Round174.stagedTable coins salt labels) (viewReference coins salt labels post Q W))
      else 0)) ≤ threeTerm W Q

/-- `InterleavedKernelTarget` follows from the view-reference target for every
suffix within the two original budgets. The suffix stays universally
quantified; Collision, the injective-salt indicator and the budgets are those of
the original statement. -/
theorem interleaved_kernel_of_view_target (O : Type) (iv : State) (W Q : Nat)
    (target : ∀ post : Reply → Reply → Program Bytes State O, ViewReferenceTarget post W Q) :
    InterleavedKernelTarget O iv W Q := by
  intro post queries windows
  refine le_trans ?_ (target post)
  apply mean_mono
  intro coins
  apply mean_mono
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    apply mean_mono
    intro labels
    exact terminal_le_view_reference coins salt labels good post iv Q W (queries coins) (windows coins)
  · simp only [if_neg good,le_refl]

#print axioms terminal_le_view_reference
#print axioms interleaved_kernel_of_view_target
end AspisRR.Round183
end
