import AspisRR203Honest
import AspisRR202Terminal
import AspisRR202Staged
import AspisRR196_195Plug

/-! Round 203, item 1 (discharge): the consumer's first-read budget of `staged_split`,
`alias_in_collision`, `salt_noninj_collision` and `charged_terminal_domination_N` is replaced by
the adversary's query-count budget `AdvReads` / `AdvBudgetN` (the premise `advBudget` of round
196's `RR_end_collision_partition_N_average`), at `Q = QN n Q_H = Q_H + traceLenN n + 1111`
(`genN_budget`). `RR_end_collision_partition_N_average_adv` is round 196's average bound with
the `budget` and `honest` premises removed (`genN_budget`, `honest_runsN`).
Nothing constrains what the adversary submits or queries; `Q_H` bounds only its read count. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round203
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
open Round154
attribute [local instance] Classical.propDecidable

/-- The adversary's own reads on oracle `K` number at most `Q_H`. -/
def AdvReads {n : Nat} (tape : Nat → State) (C : CampN n) (K : Bytes → State) (Q_H : Nat) : Prop :=
  ((run K (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
    Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
      (fun o => o = VisitTrace.Origin.adversary)).length ≤ Q_H

/-- The same on every oracle, for every tape with distinct seeds. -/
def AdvBudgetN {n : Nat} (C : CampN n) (Q_H : Nat) : Prop :=
  ∀ (t : Fin n → State), Function.Injective t → ∀ (H : Bytes → State),
    AdvReads (extTape t) C H Q_H

/-- The first-read budget of the `N`-call experiment. -/
def QN (n Q_H : Nat) : Nat := Q_H + traceLenN n + 1111

theorem budget_of_adv {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (Q_H : Nat)
    (h : AdvReads tape C K Q_H) :
    firstReads emptyTable (eval K (erase (genN tape C D))).1 ≤ QN n Q_H :=
  genN_budget tape C D K Q_H h

theorem budgetN_of_adv {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (h : AdvBudgetN C Q_H) :
    ∀ (t : Fin n → State), Function.Injective t → ∀ (H : Bytes → State),
      firstReads emptyTable (eval H (erase (genN (extTape t) C D))).1 ≤ QN n Q_H :=
  fun t ht H => genN_budget (extTape t) C D H Q_H (h t ht H)

theorem alias_in_collision_adv {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (iv : State) (Q_H : Nat)
    (adv : AdvReads tape C K Q_H)
    (S CL : List (Bytes × State)) (v : Invocation SRun)
    (mem : Blk.call S CL v ∈ cb tape K C)
    (salts : ∀ j ∈ (Round176.HashTree.perfect 18 0).leaves,
      ∀ k ∈ (Round176.HashTree.perfect 18 0).leaves,
      saltsN tape v.history (baseN v.history.replies.length) j =
        saltsN tape v.history (baseN v.history.replies.length) k → j = k)
    (dup : ¬ ((Round163Core.indexedLog (saltsN tape v.history) (baseN v.history.replies.length)
      K 18 0).map Prod.fst).Nodup) :
    Round56.Collision iv (QN n Q_H) (run K (genN tape C D)) :=
  AspisRR.Round201.alias_in_collision tape C D K iv (QN n Q_H)
    (budget_of_adv tape C D K Q_H adv) S CL v mem salts dup

theorem salt_noninj_collision_adv {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q_H : Nat) (H : Bytes → State) (τ : Fin n → Coord)
    (hg : GoodTape n (tapeOf τ)) (bad : ¬ Function.Injective (tauEquiv n τ).2)
    (adv : AdvReads (tapeOf τ) C (Ktau H τ) Q_H) :
    Round56.Collision iv (QN n Q_H) (run (Ktau H τ) (genN (tapeOf τ) C D)) :=
  salt_noninj_collision C D iv (QN n Q_H) H τ hg bad
    (budget_of_adv (tapeOf τ) C D (Ktau H τ) Q_H adv)

theorem treeAlias_Ktau_adv {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q_H : Nat) (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (H : Bytes → State) (adv : AdvReads (tapeOf τ) C (Ktau H τ) Q_H)
    (h : AspisRR.Round202.TreeAlias (tapeOf τ) C (Ktau H τ)) :
    Round56.Collision iv (QN n Q_H) (run (Ktau H τ) (genN (tapeOf τ) C D)) :=
  AspisRR.Round202.treeAlias_Ktau C D iv (QN n Q_H) τ hg H
    (budget_of_adv (tapeOf τ) C D (Ktau H τ) Q_H adv) h

theorem staged_split_adv {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (Ev : Round56.Observation → Prop) (iv : State) (Q_H : Nat) (adv : AdvBudgetN C Q_H) :
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then Round154.mass (genN (extTape t) C D) Ev else 0) ≤
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then
        Round154.mass (genN (extTape t) C D) (Round56.Collision iv (QN n Q_H)) else 0) +
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
            (fun r => if Ev r.2 then (1 : ℚ) else 0))
      else 0) :=
  staged_split C D Ev iv (QN n Q_H) (budgetN_of_adv C D Q_H adv)

theorem charged_terminal_domination_N_adv {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat) (adv : AdvBudgetN C Q_H) :
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then
        Round154.mass (genN (extTape t) C D) (Round170.chargedTerminal D iv (QN n Q_H)) else 0) ≤
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
            (fun r => if AspisRR.Round202.terminalFirstBadN labels D r.2 then (1 : ℚ) else 0))
      else 0) :=
  AspisRR.Round202.charged_terminal_domination_N C D iv (QN n Q_H)
    (budgetN_of_adv C D Q_H adv)

/-- Round 196's averaged END bound with the first-read budget and the honest-run
classification discharged; `Q = QN n Q_H`. -/
theorem RR_end_collision_partition_N_average_adv {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (address : (Fin n → State) → Fin (n * 262144) → Bytes)
    (coord : (Fin n → State) → Fin (n * 262144) →
      CommitmentId × PVSim.Round23.Provenance.Tree × Nat)
    (eps_terminal : ℚ) (h_eps : 0 ≤ eps_terminal) (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (inventory : ∀ t : Fin n → State, Function.Injective t →
      Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (address t) (coord t))
    (terminal : ∀ t : Fin n → State, Function.Injective t →
      mass (genN (extTape t) C D) (Round170.chargedTerminal D iv (QN n Q_H)) ≤ eps_terminal) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 :=
  RR_end_collision_partition_N_average C D iv (QN n Q_H) Q_H coins address coord eps_terminal
    h_eps Qv viewBudget (fun t _ H => honest_runsN (extTape t) C D H)
    (budgetN_of_adv C D Q_H advBudget) advBudget inventory terminal

#print axioms budget_of_adv
#print axioms budgetN_of_adv
#print axioms alias_in_collision_adv
#print axioms salt_noninj_collision_adv
#print axioms treeAlias_Ktau_adv
#print axioms staged_split_adv
#print axioms charged_terminal_domination_N_adv
#print axioms RR_end_collision_partition_N_average_adv
end AspisRR.Round203
end
