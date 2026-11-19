import AspisRR168Derivation

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Two independent private call seeds are coordinates of the honest tape. -/
abbrev SeedTape := Fin 2 → State
abbrev coinCount := Fintype.card SeedTape
def decodeCoins : Fin coinCount ≃ SeedTape := (Fintype.equivFin SeedTape).symm

def expand (t : SeedTape) (a : Nat) : State := t ⟨a % 2,Nat.mod_lt _ (by omega)⟩

def sample (a : Nat) (coins : Fin coinCount) := Fixed.sample (expand (decodeCoins coins)) a 0
def code (coins : Fin coinCount) := Fixed.callCode (expand (decodeCoins coins)) 0

/-- The private tape is an input to the honest code, never to the adversary. -/
theorem provider : ChronologicalProviderFixed coinCount (Round89.cellCount 18+75) code :=
  ⟨Fintype.card_pos,fun coins x h H => (Fixed.call_provider (expand (decodeCoins coins))).2 0 x h H⟩

theorem sourceBudget : Round71.SourceOpeningBudget code :=
  fun coins x h H => Fixed.call_sourceBudget (expand (decodeCoins coins)) 0 x h H

theorem classified : Round89.HonestRunsClassified code := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro coins x h H
    exact (Fixed.call_classified (expand (decodeCoins coins))).1.1.1.1 0 x h H
  · intro coins x h H
    exact (Fixed.call_classified (expand (decodeCoins coins))).1.1.1.2 0 x h H
  · intro coins x h H
    exact (Fixed.call_classified (expand (decodeCoins coins))).1.1.2 0 x h H
  · intro coins x h H
    exact (Fixed.call_classified (expand (decodeCoins coins))).1.2 0 x h H
  · intro coins x h H i a v
    exact (Fixed.call_classified (expand (decodeCoins coins))).2 0 x h H i a v

/-- Symbolic mixture; no enumeration of concrete seed values is evaluated. -/
def mix {O : Type} (family : Fin coinCount → Law O) : Law O :=
  (Finset.univ.toList : List (Fin coinCount)).flatMap fun coins =>
    (family coins).map fun ow => (ow.1,ow.2/(coinCount:ℚ))

theorem mix_score {O : Type} (family : Fin coinCount → Law O) (f : O → ℚ) :
    ((mix family).map (fun ow => ow.2*f ow.1)).sum =
      mean (fun coins => ((family coins).map (fun ow => ow.2*f ow.1)).sum) := by
  rw [mix,Round155.score_flatMap]
  simp_rw [Round155.score_div]
  rw [Finset.sum_map_toList]
  simp only [mean,Fintype.card_fin,Finset.sum_div]

theorem mix_law {O : Type} (family : Fin coinCount → Law O)
    (law : ∀ coins, IsLaw (family coins)) : IsLaw (mix family) := by
  refine ⟨?_,?_⟩
  · intro ow mem
    obtain ⟨coins,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨old,hit,eq⟩ := List.mem_map.mp mem
    subst ow
    exact div_nonneg ((law coins).1 old hit) (Nat.cast_nonneg _)
  · have total := mix_score family (fun _ => (1:ℚ))
    simpa only [mul_one,(law _).2,mean_const] using total

def runs (x : Public) (h : History) : Law SRun :=
  mix (fun coins => Fixed.callRuns (expand (decodeCoins coins)) x h)

theorem simulator_mix (x : Public) (h : History) :
    Round47.simulator runs x h =
      mix (fun coins => Round47.simulator (Fixed.callRuns (expand (decodeCoins coins))) x h) := by
  simp only [Round47.simulator,runs,mix,List.map_flatMap,List.map_map,Function.comp_def]

theorem conditionalLaw : ConditionalTableLawFixed (Round47.simulator runs) coinCount code := by
  refine ⟨Fintype.card_pos,?_,?_⟩
  · intro x h
    rw [simulator_mix]
    exact mix_law _ (fun coins => (Fixed.call_law (expand (decodeCoins coins))).2.1 x h)
  · intro x h f
    rw [simulator_mix,mix_score]
    apply mean_congr
    intro coins
    simpa only [mean,Fin.sum_univ_one,Fintype.card_fin,Nat.cast_one,div_one,code] using
      (Fixed.call_law (expand (decodeCoins coins))).2.2 x h f

theorem coins_law (f : SeedTape → ℚ) :
    mean (fun coins : Fin coinCount => f (decodeCoins coins)) = mean f :=
  mean_equiv decodeCoins f

/-- Uniformity of each private coordinate, with the exact 256-bit carrier. -/
theorem seed_uniform (i : Fin 2) (f : State → ℚ) :
    mean (fun t : SeedTape => f (t i)) = mean f := Round123.mean_coordinate i f

theorem seed_card : Fintype.card State = 2^256 := by
  simp [State,AspisV8R19.DuplexFrames.Byte]

#print axioms coins_law
#print axioms provider
#print axioms sourceBudget
#print axioms classified
#print axioms mix_score
#print axioms mix_law
#print axioms simulator_mix
#print axioms conditionalLaw
#print axioms seed_uniform
#print axioms seed_card
end AspisRR.Round168
end
