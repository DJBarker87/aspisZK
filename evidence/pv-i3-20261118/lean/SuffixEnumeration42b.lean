import SuffixEnumeration42a
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem suffix_enumeration42 (platform : I1.PlatformWord64) (alpha : Fin 10 → QM31Exact)
    (round : U32) (hr : round.val < 10) (x : QM31Exact) :
    SuffixEnumeration41 (oracleCount41 round) (9-round.val)
      (fun a => sampledPoint42 alpha round a x) (oraclePrefix41 alpha round hr) x := by
  intro f
  calc
    _ = ∑ a ∈ Finset.range (oracleCount41 round),
        f (oraclePrefix41 alpha round hr ++ x :: bitList42 (9-round.val) a) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact congrArg f (sampledPoint42_shape platform alpha round hr a (Finset.mem_range.mp ha) x)
    _ = _ := by
      rw [oracleCount42 platform round hr]
      exact sum_bitList42 (9-round.val) (fun suffix => f (oraclePrefix41 alpha round hr ++ x :: suffix))

#print axioms suffix_enumeration42
end I3
