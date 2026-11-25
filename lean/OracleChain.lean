import Std

/-! Authored finite countermodel, not a source attachment or Split/G law.
All probability claims below are integer counts under uniform finite tapes.
No cryptographic axioms, rational arithmetic, or generated files are used.

M = 2, k = 2. A tape draws s, r, t independently and uniformly. The
prover calls root(s), receiving r, then child(r), receiving t, and publishes
only r.first. Tagged operands are distinct, so these are exactly two fresh
lazy-oracle draws. Repeats reuse the stored answer. The observer's independent
Split table is immaterial to its first post-publication address guess.
The child carrier is the full r, which publication does not determine.
-/
namespace PTOP.OracleChain

abbrev Bits := Bool × Bool
abbrev World := Bool × Bits × Bits

inductive Address where
  | root : Bool → Address
  | child : Bits → Address
  deriving DecidableEq

def bits : List Bits :=
  [(false, false), (false, true), (true, false), (true, true)]

def worlds : List World :=
  [false, true].flatMap fun s =>
    bits.flatMap fun r => bits.map fun t => (s, r, t)

def rootOperand (w : World) : Address := .root w.1
def childOperand (w : World) : Address := .child w.2.1
def publication (w : World) : Bool := w.2.1.1
def guess (y : Bool) : Address := .child (y, false)

/-- The two-cell cache is a consistent oracle on every reached operand. -/
def cache (w : World) (a : Address) : Option Bits :=
  if a = rootOperand w then some w.2.1
  else if a = childOperand w then some w.2.2 else none

theorem root_read (w : World) :
    cache w (rootOperand w) = some w.2.1 := by
  simp [cache]

theorem child_read (w : World) :
    cache w (childOperand w) = some w.2.2 := by
  simp [cache, rootOperand, childOperand]

theorem child_carrier_injective :
    Function.Injective Address.child := by
  intro x y h
  cases h
  rfl

theorem unpublished :
    ¬ ∃ recover : Bool → Bits, ∀ r : Bits, recover r.1 = r := by
  intro ⟨recover, h⟩
  have h0 := h (false, false)
  have h1 := h (false, true)
  have he := h0.symm.trans h1
  cases he

def hits : List World := worlds.filter fun w =>
  decide (guess (publication w) = childOperand w)

/-- Uniform tapes: actual joint Hit mass 16/32, proposed atom 1/4.
Every completed run seals the child, so there is no selection denominator,
no earlier query, no Alias, and no pre-query in this counterexample. -/
theorem joint_atom_fails :
    worlds.length = 32 ∧ hits.length = 16 ∧
      4 * hits.length > worlds.length := by decide

def fibre (y : Bool) : List World :=
  worlds.filter fun w => publication w == y

def fibreHits (y : Bool) : List World :=
  hits.filter fun w => publication w == y

theorem each_public_view_fails :
    ∀ y : Bool, (fibre y).length = 16 ∧
      (fibreHits y).length = 8 ∧
      4 * (fibreHits y).length > (fibre y).length := by decide

/-- The same guess is a competing prover operand made from public y.
It does not retain an injective image of the full answer carrier. Thus the
same joint counts refute the proposed Alias bound for this competing site;
intentional repeated reads of one cache cell are not being charged. -/
theorem competitor_loses_carrier :
    ¬ Function.Injective (fun r : Bits => guess r.1) := by
  intro h
  have he := h (show guess (false, false).1 = guess (false, true).1 from rfl)
  cases he

/- Completed-run selection can be blind neither to the carrier nor its
partial projections. Publish an opening on first-bit true, otherwise refuse
with no answer. On refusal r has two possibilities and is still unpublished.
The first guess child(false,false) has joint selected mass 8/32, exceeding
(1/4) times selection mass 16/32. The weaker UNSELECTED mass bound 8/32 ≤ 1/4
survives; this distinction matters for first-bad union bounds. -/
def selected : List World := worlds.filter fun w => !publication w
def selectedHits : List World := selected.filter fun w =>
  decide (childOperand w = Address.child (false, false))

theorem selection_atom_fails :
    selected.length = 16 ∧ selectedHits.length = 8 ∧
      4 * selectedHits.length > selected.length ∧
      4 * selectedHits.length ≤ worlds.length := by decide

/- Even with constant publication, conditioning on previous misses depletes
a root carrier. s is uniform on Bits (M = 4). Query 00 then 01. On no first
Hit there are three roots; the second conditional Hit mass is 1/3 > 1/4.
Its ORIGINAL first-Hit mass is still 1/4. Fresh observer answers can be
independent extra tape coordinates and do not alter these counts. -/
def survivors : List Bits := bits.filter fun s => s != (false, false)
def secondHits : List Bits := survivors.filter fun s => s == (false, true)

theorem no_hit_conditioning_fails :
    bits.length = 4 ∧ survivors.length = 3 ∧ secondHits.length = 1 ∧
      4 * secondHits.length > survivors.length ∧
      4 * secondHits.length ≤ bits.length := by decide

/- Repair required for a positive chain theorem:
At each candidate exposure, the carrier must be uniform independently of
the enlarged public/competitor fibre BEFORE deleting earlier Hit/Alias.
A structural sufficient route is a measure-preserving carrier-resampling
symmetry of that fibre, including publication, refusal, opening selection,
sampler control and competing operands. Mere non-reconstruction is weaker.
Then charge first-bad events in original mass: deletion only reduces mass.
Do not assert the same normalized atom after deletion, or normalize by a
completed-run selection probability. Independence of publication alone does
not establish competitor independence or remove no-Hit depletion.
This file refutes the requested generality; it does not assume that repair
or claim an induction connecting arbitrary chains to OracleSplit.
-/

#print axioms root_read
#print axioms child_read
#print axioms child_carrier_injective
#print axioms unpublished
#print axioms joint_atom_fails
#print axioms each_public_view_fails
#print axioms competitor_loses_carrier
#print axioms selection_atom_fails
#print axioms no_hit_conditioning_fails
end PTOP.OracleChain
