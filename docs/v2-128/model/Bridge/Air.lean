import model.Bridge.LogUp
import P8.Strategy
import model.SpendRelation

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

def edges : List Edge := Payment.edges ++
  [⟨0,0,⟨427,0,14,4⟩,⟨492,0,10,4⟩⟩,
   ⟨0,0,⟨427,1,18,6⟩,⟨508,0,0,6⟩⟩,
   ⟨1,0,⟨492,0,10,4⟩,⟨444,0,10,4⟩⟩,
   ⟨1,0,⟨508,1,0,6⟩,⟨460,0,0,6⟩⟩,
   ⟨0,0,⟨43,1,9,1⟩,⟨1019,0,0,1⟩⟩,
   ⟨0,0,⟨540,0,9,1⟩,⟨1019,1,2,1⟩⟩]

theorem length_edges : edges.length = 139 := by
  rw [edges, List.length_append, Payment.length_edges]
  rfl

def edge (i : Link3) := edges[i.val]'(by rw [length_edges]; exact i.isLt)

def inactive (j : ℕ) : Bool :=
  let r := V2.ZK.Concrete.row j
  V2.ZK.Concrete.inactive j && !(r == 427 || r == 444 || r == 492 || r == 1019)

def offset (i : Link3) (e : Endpoint) (k : ℕ) : F :=
  if i.val = 135 ∧ e.r = 492 then algebraMap M F (V2Model.recipientSaltOffset24 ⟨k%10,by omega⟩)
  else if i.val = 136 ∧ e.r = 508 then
    algebraMap M F (V2Model.recipientSaltOffset24 ⟨(4+k)%10,by omega⟩)
  else 0

variable (s : Statement)

def sentinel (z : State) (k : ℕ) : F :=
  if k = 14 then z 0 * z 1 - 1 else if k = 15 then z 2 * z 3 - 1 else 0

def payment (r : ℕ) (z y x : State) (k : ℕ) : F :=
  if r = 1019 then sentinel z k else Payment.payment s r z y x k

def lanes (a : Fin 27 → Row → F) (i : Row) (j : Fin 31) :=
  let r := (number i).val
  let z := cell a r
  let y := cell a (r+1)
  let x := cell a (r ^^^ 12)
  if j.val < 7 then poseidon r z y x j.val else pack (payment s r z y x) (j.val-7)

def enabled (i : Link3) : Bool :=
  let a := edge i
  match a.kind with
  | 0 => true
  | 1 => s.transfer
  | 2 => !s.transfer
  | 3 => !(s.appendIndex.testBit a.level)
  | _ => s.appendIndex.testBit a.level

def tag (i : Link3) := algebraMap M F ((0x44000000 + i.val : ℕ) : M)

theorem distinct : Function.Injective tag := by
  intro i j eq
  have h := congrArg ZMod.val ((algebraMap M F).injective eq)
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by unfold p; omega),
    Nat.mod_eq_of_lt (by unfold p; omega)] at h
  exact Fin.ext (by omega)

def pattern (a : BaseTrace) (i : Link3) (e : Endpoint) : F[X] :=
  C (tag i) + X * ∑ k ∈ Finset.range e.width, C (cell a e.r (e.start+k) + offset i e k) * X^k

theorem constant (a : BaseTrace) (i : Link3) (e : Endpoint) :
    (pattern a i e).coeff 0 = tag i := by simp [pattern]

def links (a : BaseTrace) : Links3 F where
  enabled := Finset.univ.filter fun i => enabled s i
  src i := pattern a i (edge i).src
  dst i := pattern a i (edge i).dst
  shared i _ := by rw [constant,constant]
  tags i _ j _ h := by rw [constant,constant]; exact distinct.ne h

def difference (a : BaseTrace) (i : Link3) :=
  if i ∈ (links s a).enabled then (links s a).src i - (links s a).dst i else 0

def slots (a : BaseTrace) (r : ℕ) (side : Edge → Endpoint) (j : ℕ)
    (z : F × F) : F × F :=
  let keys := Finset.univ.filter fun i : Link3 =>
    (side (edge i)).r = r ∧ (side (edge i)).slot = j
  (z.2 - ∑ i ∈ keys, (pattern a i (side (edge i))).eval z.1,
   ∑ i ∈ keys, if enabled s i then 1 else 0)

def copyLane (a : BaseTrace) (r : ℕ) (z : F × F) (h : F) : F :=
  let u := slots s a r Edge.src 0 z
  let v := slots s a r Edge.src 1 z
  let x := slots s a r Edge.dst 0 z
  let y := slots s a r Edge.dst 1 z
  let pd := u.1*v.1
  let cd := x.1*y.1
  let pn := u.2*v.1 + v.2*u.1
  let cn := x.2*y.1 + y.2*x.1
  pd*cd*(pd*(h*cd+cn)-cd*pn)

/- The fixed Relation interface has 133 entries. Each records the same
zero test for the entire vector of 139 polynomials. This field is used
only for the extraction predicate, never for the verifier evaluation. -/
attribute [-instance] Fintype.decidablePiFintype in
def allZero (a : BaseTrace) (_ : Link) : F[X] :=
  if ∀ i ∈ (links s a).enabled, (links s a).src i = (links s a).dst i then 0 else 1

def rows (z : Challenges F) (t : Trace F) (i : Row) (j : Fin 33) : F :=
  if h : j.val < 31 then lanes s (base t) (perm.symm i) ⟨j.val,h⟩
  else if inactive (number i) then 0
  else if j.val = 31 then copyLane s (base t) (number (perm.symm i)) z.1 (t 27 i)
  else copyLane s (base t) (number (perm.symm i)) z.2 (t 28 i)

def sums (t : Trace F) (j : Fin 4) : F :=
  ∑ i, if j.val%2 = 0 ∨ inactive (number i) then
    t (if j.val < 2 then 27 else 28) i else 0

def air (opening : Air F G) : Air F G :=
  { opening with rows := rows s, sums := sums, link := allZero s, maskTotal := maskTotal }

variable (D : Geometry M F G)

def relation : Relation M F where
  lanes a := lanes s (ordered D a)
  copies a := allZero s (ordered D a)

attribute [local irreducible] lanes copyLane allZero perm

theorem layout (opening : Air F G) : RowLayout D (air s opening) perm (relation s D) := by
  constructor
  · intro z t a h i j
    have eq : base t = liftTrace D a := funext fun k => funext (h k)
    simp only [relation,order,air,rows,Fin.val_castLE,dite_eq_left j.isLt,eq,
      Equiv.symm_apply_apply]
  · intro a
    simp only [relation,order,air]

attribute [local irreducible] links difference
attribute [-instance] Fintype.decidablePiFintype in
theorem copy_identity (opening : Air F G) (a : BaseTrace)
    (h : ∀ i ∈ (links s a).enabled, (links s a).src i = (links s a).dst i) :
    ∀ j, (air s opening).link a j = 0 := by
  intro j
  change allZero s a j = 0
  unfold allZero
  exact ite_eq_left h

theorem characteristic (n : ℕ) (lo : 0 < n) (hi : n ≤ 139) : (n : F) ≠ 0 := by
  have lt : n < p := by unfold p; omega
  intro eq
  have mapped : algebraMap M F (n : M) = algebraMap M F 0 := by
    rw [map_natCast,map_zero,eq]
  have h := congrArg ZMod.val ((algebraMap M F).injective mapped)
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt,ZMod.val_zero] at h
  exact lo.ne' h

theorem link_degree (i : Link3) (a : BaseTrace) (e : Endpoint) :
    (pattern a i e).natDegree ≤ e.width := by
  apply natDegree_add_le_of_degree_le
  · simp
  rw [Finset.mul_sum]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [← mul_assoc]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have h := natDegree_mul_le (p := (X : F[X])) (q := C (cell a e.r (e.start+k) + offset i e k))
  rw [natDegree_X,natDegree_C,add_zero] at h
  have := Finset.mem_range.mp hk
  omega

#print axioms layout
#print axioms link_degree
#print axioms distinct
end V2.Sound.IOP.Payment.Pin3
