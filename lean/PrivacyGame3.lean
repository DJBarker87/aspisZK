import PrivacyGame

/-! Third pass: the proposed exact G3--G4 hop is false.
This file records only the requested stop-on-counterexample branch.
One prover read, two addresses, bit answers, constant publication, no shared
slots, no determined slots, and no aliases. D1 and D2 each query `false`.
G3 fresh-fills the hidden address independently of D1's retained answer;
G4 uses the SAME H in both phases because det is empty.
All random coordinates below are independent uniform bits. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.PrivacyGame.ChainObstruction

/-- H(false), H(true); private seed; prover answer tape; fresh replacement. -/
abbrev Space := (Bool × Bool) × Bool × Bool × Bool

def oracle (x : Space) (a : Bool) : Bool := if a then x.1.2 else x.1.1
def seed (x : Space) : Bool := x.2.1
def tape (x : Space) : Bool := x.2.2.1
def replacement (x : Space) : Bool := x.2.2.2
def publication (_ : Space) : Unit := ()
def det (_ : Unit) (_ : Bool) : Option Bool := none
def readAddress (x : Space) : Bool := seed x

/-- G2's only prover slot is fresh; the observer table is overwritten there. -/
def g2Table (x : Space) (a : Bool) : Bool :=
  if a = readAddress x then tape x else oracle x a

/-- Literal independently fresh replacement specified for G3. -/
def g3Table (x : Space) (a : Bool) : Bool :=
  if a = readAddress x then replacement x else oracle x a

def g3View (x : Space) : Bool × Bool := (oracle x false, g3Table x false)
def g4View (x : Space) : Bool × Bool := (oracle x false, oracle x false)
def distinguish (v : Bool × Bool) : Prop := v.1 ≠ v.2

/-- T1 holds for every witness: publication is literally constant. -/
theorem t1 (w w' : Unit) (x : Space) :
    (fun _ : Unit => publication x) w = (fun _ : Unit => publication x) w' := rfl

/-- B1, address coverage in both directions. There are no determined slots. -/
theorem b1 (x : Space) (a : Bool) (b : Bool) :
    det (publication x) a = some b ↔
      a = readAddress x ∧ det (publication x) (readAddress x) = some b ∧ tape x = b := by
  simp [det]

/-- B2 in the stronger pointwise form: the entire view ignores the hidden
answer tape, even with H, seed, and replacement fixed. -/
theorem b2 (h : Bool × Bool) (c f t t' : Bool) :
    g3View (h, c, t, f) = g3View (h, c, t', f) := rfl

/-- The address contains its uniform private coin injectively; no publicly
predictable slot is being passed off as a fresh hidden slot. -/
theorem carrier_injective : Function.Injective (fun c : Bool => c) := fun _ _ h => h

theorem g3_disagreement :
    mass (uniform (X := Space)) (fun x => distinguish (g3View x)) = 1 / 4 := by
  norm_num [mass, uniform, Fintype.sum_prod_type, Fintype.sum_bool,
    distinguish, g3View, g3Table, readAddress, seed, replacement, oracle]

theorem g4_disagreement :
    mass (uniform (X := Space)) (fun x => distinguish (g4View x)) = 0 := by
  simp [mass, distinguish, g4View]

/-- A two-query observer separates G3 and G4; their joint view laws differ. -/
theorem exact_hop_34_false :
    ¬SameLaw (uniform (X := Space)) g3View (uniform (X := Space)) g4View := by
  intro h
  have he := law_event h distinguish
  rw [g3_disagreement, g4_disagreement] at he
  norm_num at he

/-- Keeping the SAME baseline H at the removed hidden coordinate repairs
this particular obstruction. It is fresh relative to the prover answer tape,
but deliberately retains D1's answer. No general repaired hop is claimed. -/
theorem baseline_repair (x : Space) :
    (oracle x false, oracle x false) = g4View x := rfl

#print axioms b1
#print axioms b2
#print axioms carrier_injective
#print axioms g3_disagreement
#print axioms g4_disagreement
#print axioms exact_hop_34_false
end PTOP.PrivacyGame.ChainObstruction
