import Transition12
import Withdrawal7

namespace V2.Prover12
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK3.P15 V2.Prover7
open V2.Prover7.Withdrawal (data recovered)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev baseTrace := Payment.base (realTrace (witness (clean recovered)) 0 0)
def scalarAt (r i : ℕ) : M :=
  clean recovered ⟨i%27,by omega⟩ ⟨r%1024,by omega⟩

attribute [local irreducible] clean recovered witness

theorem at_cell (r : ℕ) : cell baseTrace r = liftState (scalarAt r) := by
  funext i
  unfold cell baseTrace Payment.base realTrace
  rw [dite_eq_left (show (baseCol _).val < 27 from Nat.mod_lt _ (by decide))]
  simp only [map_zero,zero_add,baseCol,Fin.eta,witness,liftState,scalarAt]
  exact congrArg (fun j => algebraMap M F (clean recovered ⟨i%27,by omega⟩ j))
    (rowOrder.symm_apply_apply ⟨r%1024,by omega⟩)

def raw (r i : ℕ) := if isFreeCell r i then 0 else
  ((data[i]?.getD [])[r / 32]?.getD [])[r % 32]?.getD 0

def row (r : ℕ) := List.ofFn fun i : Fin 24 => raw r i.val

theorem raw_cell {r i : ℕ} (hr : r < 1023) (hi : i < 27) :
    cell baseTrace r i = algebraMap M F (raw r i : M) := by
  rw [at_cell,liftState,scalarAt,clean]
  simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show r < 1024 by omega),hr,ite_true,
    raw,recovered,apply_ite Nat.cast,Nat.cast_zero]

theorem fits_row {r : ℕ} (hr : r < 1023) : Fits (cell baseTrace r) (row r) := by
  intro i hi
  rw [raw_cell hr (by omega),liftState,value,row,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left hi]
  rfl

def checkStep (r : ℕ) :=
  let t := transition (r%16) (row r) (row (r ^^^ 12))
  t.1 == row (r+1) && (List.range t.2.length).all fun i =>
    decide (24+i < 27) && raw r (24+i) == t.2.getD i 0

theorem smallFlip : ∀ r : Fin 912, r.val ^^^ 12 < 912 := by decide +kernel

theorem step_valid (r : ℕ) (hr : r < 912) (ok : checkStep r = true) (g : ℕ) (hg : g < 7) :
    poseidon r (cell baseTrace r) (cell baseTrace (r+1)) (cell baseTrace (r ^^^ 12)) g = 0 := by
  simp only [checkStep,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at ok
  have h := fits_row (r := r) (by omega)
  have hf := fits_row (r := r ^^^ 12) (lt_trans (smallFlip ⟨r,hr⟩) (by decide))
  have aux : Extra (cell baseTrace r) (transition (r%16) (row r) (row (r ^^^ 12))).2 := by
    intro i hi
    obtain ⟨le,eq⟩ := ok.2 i hi
    rw [raw_cell (by omega) le,eq]; rfl
  obtain ⟨out,zero⟩ := transition_ok (r%16) h (b := row (r ^^^ 12))
    (x := cell baseTrace (r ^^^ 12)) (fun i hi => hf i (by omega)) aux
  rw [ok.1] at out
  unfold poseidon
  split
  · dsimp only
    split
    · apply pack_zero_of_eq
      intro i
      exact (fits_row (r := r+1) (by omega) _ (by omega)).trans (out _ (by omega)).symm
    · exact pack_zero_of_zero zero
  · rfl

def block (b : ℕ) := (List.range 11).all fun i => checkStep (16*b+i)

#print axioms at_cell
#print axioms step_valid
end
end V2.Prover12
