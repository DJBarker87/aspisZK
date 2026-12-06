import GuardModelRoundCore
import GuardModelRoundSplit

/-! Isolate the pure coefficient equations before specializing model maps. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyRoundUpper
open PTOP.GuardSufficiencyTailCoordinates PTOP.GuardSufficiencyPQCoefficientMap
variable {E : Type*} [Field E]

theorem coefficient_final (a0 a1 : E) (w q : Vec E 1024)
    (raw : Fin 7 → Vec E 1024) (cx lx : Fin 22 → E) :
    (coefficientMap (n:=64) a0 a1 w raw cx lx q).1.1 = fold a1 (fold a0 q) := rfl

theorem roundSum_value (r : Round E) : roundSum r = r 0 + r 4 := rfl

theorem roundResidual_value (initial : Round E →ₗ[E] E) (finalDot : Output E →ₗ[E] E)
    (a0 a1 : E) (p : Output E) (r0 r1 r2 : Round E) :
    roundResidual initial finalDot a0 a1 (p,r0,r1,r2) =
      (roundSum r1 - initial r0,roundSum r2 - (4:E)⁻¹ * roundEval a0 r1,
        finalDot p - roundEval a1 r2) := rfl

theorem coefficient_round_identities (kappa a0 a1 : E) (w : Vec E 1024)
    (raw : Fin 7 → Vec E 1024) (cx lx : Fin 22 → E)
    (WeightEntries : ∀ j, w j = ∑ i : Fin 7, kappa^i.val * raw i j) (q : Vec E 1024) :
    roundResidual (roundInitial kappa) (roundFinal w a0 a1) a0 a1
      ((coefficientMap (n:=64) a0 a1 w raw cx lx q).1,
        splitTail (coefficientMap (n:=64) a0 a1 w raw cx lx q).2) = 0 := by
  rw [coefficient_tail_split,roundResidual_value]
  have h0 : roundSum (PTOP.ProtocolRecords.round (n:=256) w q) =
      roundInitial kappa (fun i => ∑ j, q j * raw i j) := by
    have hw : w = fun j => ∑ i : Fin 7, kappa^i.val * raw i j := funext WeightEntries
    rw [hw]
    exact materialized_round_boundary (n:=256) kappa raw q
  have h1 : roundSum (PTOP.ProtocolRecords.round (n:=64) (dual (n:=256) a0 w) (fold (n:=256) a0 q)) =
      (4:E)⁻¹ * roundEval a0 (PTOP.ProtocolRecords.round (n:=256) w q) := by
    rw [roundSum_value,roundEval_poly]
    exact row30_boundary (n:=64) w q a0
  have h2 : roundFinal w a0 a1 (coefficientMap (n:=64) a0 a1 w raw cx lx q).1 =
      roundEval a1 (PTOP.ProtocolRecords.round (n:=64) (dual (n:=256) a0 w) (fold (n:=256) a0 q)) := by
    rw [roundFinal_apply,roundEval_poly,coefficient_final]
    exact (second_round_consistency (n:=64) w q a0 a1).symm
  rw [h0,h1,h2]
  simp only [sub_self]
  rfl

#print axioms coefficient_round_identities
end PTOP.GuardModel
