import CoordinateEncoding42
import BinaryEnumeration42b
import I3BooleanSuffixQuery
import I3RoundAssignmentCount
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem oracleCount42 (platform : I1.PlatformWord64) (round : U32) (hr : round.val < 10) :
    oracleCount41 round = 2^(9-round.val) := round_assignment_count platform round hr

theorem sampledPoint42_query (platform : I1.PlatformWord64) (alpha : Fin 10 → QM31Exact)
    (round : U32) (hr : round.val < 10) (a : Nat) (ha : a < oracleCount41 round) (x : QM31Exact) :
    sampledPoint42 alpha round a x =
      List.ofFn (fun i : Fin 10 => booleanSuffixQuery (oracleBase41 alpha) round.val a x i.val) := by
  have hp : 2^(9-round.val) ≤ (512:Nat) :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 9-round.val ≤ 9)).trans (by decide)
  have ha' : a < 512 := by rw [oracleCount42 platform round hr] at ha; omega
  apply congrArg List.ofFn
  funext i
  unfold oracleCoord41
  rw [suffix_line_boolean_query platform _ round _ _ (round_remaining_shape round hr), I2.usizen9_val a (by omega)]

theorem sampledPoint42_shape (platform : I1.PlatformWord64) (alpha : Fin 10 → QM31Exact)
    (round : U32) (hr : round.val < 10) (a : Nat) (ha : a < oracleCount41 round) (x : QM31Exact) :
    sampledPoint42 alpha round a x = oraclePrefix41 alpha round hr ++ x :: bitList42 (9-round.val) a := by
  rw [sampledPoint42_query platform alpha round hr a ha x]
  apply List.ext_getElem
  · simp only [List.length_ofFn, oraclePrefix41, bitList42, List.length_append, List.length_cons]
    omega
  · intro i hi hj
    have hi10 : i < 10 := by simpa only [List.length_ofFn] using hi
    rw [List.getElem_ofFn]
    by_cases hiR : i < round.val
    · simp [List.getElem_ofFn, oraclePrefix41, bitList42, List.getElem_append, hiR,
        booleanSuffixQuery, oracleBase41, show i ≠ round.val by omega, show ¬round.val < i by omega, hi10]
    · by_cases he : i = round.val
      · subst i
        simp [List.getElem_ofFn, oraclePrefix41, List.getElem_append, booleanSuffixQuery]
      · have hs : round.val < i := by omega
        have heR : (9-round.val)-1-(i-round.val-1)=9-i := by omega
        simp [List.getElem_ofFn, oraclePrefix41, bitList42, List.getElem_append, hiR,
          booleanSuffixQuery, he, hs, hi10, heR]

#print axioms oracleCount42
#print axioms sampledPoint42_query
#print axioms sampledPoint42_shape
end I3
