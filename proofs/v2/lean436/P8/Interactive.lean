import P8.Strategy
import P4.Exact

noncomputable section
namespace V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
local notation "m" => Record.excluded

attribute [-instance] Fintype.decidablePiFintype in
theorem interactive (D : Geometry M F G) (s : Statement) (C₀ : Codes D)
    (P : Prover D m) (scan : Scan) (bch : BCH25_Theorem_4_6 G) :
    prob (event fun w : Coins D m =>
      Unexplained D (completeAir s D) m (run D m P w) w scan perm (relation s D)) ≤ R ∧
    R < unit133 :=
  Concrete.exact_registered D (completeAir s D) (strategy D s C₀ P) P scan perm
    (relation s D) C₀ (layout s D (completeAir s D)) (registration D s C₀ P) bch

#print axioms interactive
end V2.Sound.IOP.Payment
