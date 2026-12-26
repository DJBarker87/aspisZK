import d1inst.Privacy
noncomputable section
namespace V2Model.D1Inst
open V2.Redirect V2.Redirect2 V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2Model.Bridge
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

def trace : Bool → Witness M
  | false => W.wTraceLog
  | true => T.wTraceLog

def valAt : Bool → ℕ → ℕ → ℕ
  | false => W.value
  | true => T.value

theorem absorb (b : Bool) {r c : ℕ} (hr : r < 912) (u : r%16 = 12) (hc : c < 24) :
    cellM (trace b) r c = (valAt b r c : M) := by
  apply liftM24_injective
  rw [← cell_ordered_eq_lift Geom.v2Geometry]
  have bound : boundary r := .inr (.inr (.inr u))
  cases b
  · exact W.readCell W.allCertified W.normalCovers (by omega) bound hc
  · exact T.readCell T.allCertified T.normalCovers (by omega) bound hc

def inputSalt : Key := fun i => (T.value (if i.val < 4 then 28 else 44)
  (if i.val < 4 then 10+i.val else i.val-4) : M)

theorem traceData (b : Bool) :
    rowDigest (trace b) 12 0 = x 0 ∧ noteSalt (trace b) 28 = inputSalt := by
  constructor
  · have tab : ∀ i : Fin 10, (valAt b 12 (0+i.val) : M) = x 0 i := by cases b <;> decide
    funext i
    exact (absorb b (r:=12) (c:=0+i.val) (by decide) (by decide) (by omega)).trans (tab i)
  · have tab : ∀ i : Fin 10, (valAt b (if i.val < 4 then 28 else 44)
        (if i.val < 4 then 10+i.val else i.val-4) : M) = inputSalt i := by cases b <;> decide
    funext i
    have eq := tab i
    unfold noteSalt
    split
    · rename_i lt
      rw [ite_eq_left lt,ite_eq_left lt] at eq
      exact (absorb b (r:=28) (c:=10+i.val) (by decide) (by decide) (by omega)).trans eq
    · rename_i ge
      rw [ite_eq_right ge,ite_eq_right ge] at eq
      exact (absorb b (r:=44) (c:=i.val-4) (by decide) (by decide) (by omega)).trans eq

theorem air (b : Bool) : D1AirRelation (family b).data.toStatement Geom.v2Geometry (trace b) := by
  cases b
  · exact Pin3.extractTrace W.normalValid
  · exact Pin3.extractTrace T.normalValid

theorem openingEq (b : Bool) :
    opening (trace b) = joinInput (x 0) inputSalt := by
  rw [openedWords (air b).1,(traceData b).1,(traceData b).2]

theorem deliverySalt :
    noteSalt T.wTraceLog 444 = FG.d1 true (x 0) inputSalt := by
  have eq := (derivedSalts (air true)).2 rfl
  rw [(traceData true).1,(traceData true).2] at eq
  exact eq

theorem depositMismatch : inputSalt ≠ v2FaerieSaltSpec.depositSalt 3 0 := by
  rw [Chain.depEq]
  intro e
  exact (by decide : (1611721312 : M) ≠ 375784727) (congrFun e 0)

#print axioms openingEq
#print axioms deliverySalt
#print axioms depositMismatch
end V2Model.D1Inst
