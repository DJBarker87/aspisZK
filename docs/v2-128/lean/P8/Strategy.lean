import P8.Adaptive
import P8.Total

noncomputable section
namespace V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
variable (D : Geometry M F G) (s : Statement) (C₀ : Codes D)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "A" => completeAir s D
variable (P : Prover D m)

def truthAt : Truth D := fun h i j r =>
  let w := extend D .masked h
  let v := (candidates D C₀ (run D m P w)).choose j
  partialPoly (individual s (data D v) (w .copy) (w .theta) (w .equality) (w .mu) (w .eta)) i r

def strategy := adaptiveStrategy D s C₀ P booleanRows (truthAt D s C₀ P)

set_option maxRecDepth 4096
variable (w : Coins D m)
local notation "T" => run D m P w

theorem sameList :
    (candidates D C₀ (run D m P (extend D .masked (before S .masked w)))).choose =
    (candidates D C₀ T).choose := by
  let chooseAt := fun h => (candidates D C₀ { T with helpers := P.helpers h }).choose
  exact congrArg chooseAt (earlierHistory D w .theta .masked (by decide))

theorem semanticChain (v : Tuple F) (h : listed D T v) :
    ∃ j, Chain (fun i => (truthAt D s C₀ P (before S .masked w) i j (prefixAt i (w .masked))).val)
      (w .masked) (trueTotal D A m w booleanRows v) (terminal D A m w (trueAnswers D A m w v)) := by
  obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v h
  refine ⟨j,?_⟩
  rw [answersAt,← booleanTotal]
  simp (disch := decide) only [truthAt,sameList D C₀ P w,earlierCoin]
  exact partialChain (individual s (data D ((candidates D C₀ T).choose j)) (w .copy)
    (w .theta) (w .equality) (w .mu) (w .eta)) (w .masked)

theorem registration :
    Tables D A m T w (strategy D s C₀ P) booleanRows (links s) :=
  adaptiveTables D s C₀ P booleanRows (truthAt D s C₀ P) w
    (fun v h _ => semanticChain D s C₀ P w v h)

#print axioms semanticChain
#print axioms registration
end V2.Sound.IOP.Payment
