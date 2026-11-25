import AspisRRKSC3Domain
import AspisRRKSC2Split

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC3
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisRR.RoundKSC1 AspisRR.RoundKSC2 AspisCharge40
attribute [local instance] Classical.propDecidable

def routeWeightDec (dec : AspisRows40.Starts.BDec) : Table Bytes State → List Tagged → ℚ
  | _, [] => 0
  | T, (ask, (a, v)) :: xs =>
    (if ask = false ∧ (T a = none ∧ dec a T ≠ none) then charge40 a T else 0) +
      routeWeightDec dec (put T a v) xs

def segmentRouteDec (dec : AspisRows40.Starts.BDec) : Table Bytes State → Segments → ℚ
  | _, [] => 0
  | T, (xs,vtr)::rest => routeWeightDec dec T xs +
      segmentRouteDec dec (applyTrace (applyTrace T (xs.map Prod.snd)) vtr) rest

def routeMassDec (dec : AspisRows40.Starts.BDec) (D : LiteralByteProtocol.Decoder)
    (A : OriginAdv) (k : Nat) : ℚ :=
  lazyMean (campOrigins D A k [] []) emptyTable (fun v => segmentRouteDec dec emptyTable v.2.2)

theorem routeWeight_eqDec (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (T : Table Bytes State) (xs : List Tagged) : routeWeightDec dec T xs = routeWeight T xs := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨ask,a,v⟩
    simp only [routeWeightDec,routeWeight,ne_eq,domain a T,ih]

theorem segmentRoute_eqDec (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (T : Table Bytes State) (xs : Segments) : segmentRouteDec dec T xs = segmentRoute T xs := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨tr,vs⟩
    simp only [segmentRouteDec,segmentRoute,routeWeight_eqDec dec domain,ih]

theorem routeMass_eqDec (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k : Nat) :
    routeMassDec dec D A k = routeMass D A k := by
  unfold routeMassDec routeMass
  apply lazyMean_congr
  intro v
  exact segmentRoute_eqDec dec domain _ _

#print axioms routeWeight_eqDec
#print axioms segmentRoute_eqDec
#print axioms routeMass_eqDec
end AspisRR.RoundKSC3
end
