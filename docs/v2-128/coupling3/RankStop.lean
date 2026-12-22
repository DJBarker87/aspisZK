import RankDecision

noncomputable section
namespace V2.Coupling.Guard
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine4 ZK3 ZK3.Honest ZK3.Campaign.Seeded.Online Universal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable (i : Fin 8) (e : Fin orderF ≃ F) (l : Log) (r : Retry5.Trial)
local notation "C" => (challenges (replies l i))
local notation "T" => (Trial.model e Trial.Domain.node C)

structure Branches : Prop where
  circle : (T).circle = none → r = .ok (.Err .Rejected)
  exhausted : (T).circle ≠ none → (T).scan = none → r = .ok (.Err .Transcript)
  guards : early e C → ∃ d : Data e C,
    (test e C d → (∃ v, r = .ok (.Ok v)) ∧
      (fullBalancedTraceRank (points e C) < 119 → equalRanks (points e C))) ∧
    (¬test e C d → r = .ok (.Err .Rejected))

theorem decision (lib : Prover11.Pinned11) (b : Branches i e l r) :
    Decisions i e l r := by
  have iffPass := model e C i l rfl
  by_cases hc : (T).circle = none
  · have no : ¬early e C := fun h => h.1 hc
    constructor <;> simp [b.circle hc,Scan,hc,iffPass,no,Result.ok.injEq]
  by_cases hs : (T).scan = none
  · have scan : Scan i e l := ⟨hc,hs⟩
    constructor <;> simp [b.exhausted hc hs,scan,Result.ok.injEq]
  have ready : early e C := ⟨hc,hs⟩
  have no : ¬Scan i e l := fun h => hs h.2
  obtain ⟨d,hit,miss⟩ := b.guards ready
  by_cases ok : test e C d
  · obtain ⟨⟨v,hv⟩,lower⟩ := hit ok
    have eq : equalRanks (points e C) := by
      obtain ⟨_,_,_,le,hi⟩ := trace_rank_decomposition (points e C)
      rcases lt_or_eq_of_le (le.trans hi) with lt|full
      · exact lower lt
      · exact fromFull _ full
    have yes := iffPass.mpr ⟨ready,(translated e C d lib).mp ok,eq⟩
    constructor <;> simp [hv,no,yes,Result.ok.injEq]
  · have fail : ¬Pass i e l :=
      fun h => ok ((translated e C d lib).mpr (iffPass.mp h).2.1)
    constructor <;> simp [miss ok,no,fail,Result.ok.injEq]

#print axioms decision
end V2.Coupling.Guard
