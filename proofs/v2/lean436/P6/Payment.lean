import P6.Lanes

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial

variable (s : Statement)
abbrev BaseTrace := Fin 27 → Row → F

def enabled (i : Link) : Bool :=
  let a := edge i
  match a.kind with
  | 0 => true
  | 1 => s.transfer
  | 2 => !s.transfer
  | 3 => !(s.appendIndex.testBit a.level)
  | _ => s.appendIndex.testBit a.level

def tag (i : Link) := algebraMap M F ((0x44000000 + i.val : ℕ) : M)

theorem distinct : Function.Injective tag := by
  intro i j eq
  have h := congrArg ZMod.val ((algebraMap M F).injective eq)
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by unfold p; omega),
    Nat.mod_eq_of_lt (by unfold p; omega)] at h
  exact Fin.ext (by omega)

def pattern (a : BaseTrace) (i : Link) (e : Endpoint) : F[X] :=
  C (tag i) + X * ∑ k ∈ Finset.range e.width, C (cell a e.r (e.start+k)) * X^k

theorem constant (a : BaseTrace) (i : Link) (e : Endpoint) :
    (pattern a i e).coeff 0 = tag i := by simp [pattern]

def links (a : BaseTrace) : Links F where
  enabled := Finset.univ.filter fun i => enabled s i
  src i := pattern a i (edge i).src
  dst i := pattern a i (edge i).dst
  shared i _ := by rw [constant,constant]
  tags i _ j _ h := by rw [constant,constant]; exact distinct.ne h

def difference (a : BaseTrace) (i : Link) :=
  if i ∈ (links s a).enabled then (links s a).src i - (links s a).dst i else 0

def slots (a : BaseTrace) (r : ℕ) (side : Edge → Endpoint) (j : ℕ)
    (z : F × F) : F × F :=
  let keys := Finset.univ.filter fun i : Link =>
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

def base (t : Trace F) : BaseTrace := fun j => t (baseCol j)

def rows (z : Challenges F) (t : Trace F) (i : Row) (j : Fin 33) : F :=
  if h : j.val < 31 then lanes s (base t) (perm.symm i) ⟨j.val,h⟩
  else if V2.ZK.Concrete.inactive (number i) then 0
  else if j.val = 31 then copyLane s (base t) (number (perm.symm i)) z.1 (t 27 i)
  else copyLane s (base t) (number (perm.symm i)) z.2 (t 28 i)

def sums (t : Trace F) (j : Fin 4) : F :=
  ∑ i, if j.val%2 = 0 ∨ V2.ZK.Concrete.inactive (number i) then
    t (if j.val < 2 then 27 else 28) i else 0

def maskTotal (t : Trace F) : F :=
  512 * ∑ i : Fin 10, ∑ j : Fin 28,
    (if j.val = 0 then 2 else 1) *
      t 29 (number.symm ⟨V2.ZK.Concrete.maskIndex i j % 1024,by omega⟩)

def air (opening : Air F G) : Air F G :=
  { opening with rows := rows s, sums := sums, link := difference s, maskTotal := maskTotal }

variable (D : Geometry M F G)

def ordered (a : Witness M) : BaseTrace := fun j i => D.b (a j (perm.symm i))

def relation : Relation M F where
  lanes a := lanes s (ordered D a)
  copies a := difference s (ordered D a)

theorem order (a : Witness M) : ordered D (unpermute perm a) = liftTrace D a := by
  funext j i
  simp only [ordered,unpermute,Equiv.apply_symm_apply,liftTrace]

attribute [local irreducible] lanes copyLane difference perm

theorem layout (opening : Air F G) : RowLayout D (air s opening) perm (relation s D) := by
  constructor
  · intro z t a h i j
    have eq : base t = liftTrace D a := funext fun k => funext (h k)
    simp only [relation,order,air,rows,Fin.val_castLE,dif_pos j.isLt,eq,
      Equiv.symm_apply_apply]
  · intro a
    simp only [relation,order,air]

theorem copy_identity (opening : Air F G) (a : BaseTrace) (i : Link) :
    (air s opening).link a i = if i ∈ (links s a).enabled then
      (links s a).src i - (links s a).dst i else 0 := by
  unfold air difference
  rfl

theorem characteristic (n : ℕ) (lo : 0 < n) (hi : n ≤ 133) : (n : F) ≠ 0 := by
  have lt : n < p := by unfold p; omega
  intro eq
  have mapped : algebraMap M F (n : M) = algebraMap M F 0 := by
    rw [map_natCast,map_zero,eq]
  have h := congrArg ZMod.val ((algebraMap M F).injective mapped)
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt,ZMod.val_zero] at h
  exact lo.ne' h

theorem link_degree (i : Link) (a : BaseTrace) (e : Endpoint) :
    (pattern a i e).natDegree ≤ e.width := by
  apply natDegree_add_le_of_degree_le
  · simp
  rw [Finset.mul_sum]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [← mul_assoc]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have h := natDegree_mul_le (p := (X : F[X])) (q := C (cell a e.r (e.start+k)))
  rw [natDegree_X,natDegree_C,add_zero] at h
  have := Finset.mem_range.mp hk
  omega

#print axioms characteristic
#print axioms link_degree
#print axioms distinct
#print axioms constant
#print axioms order
#print axioms layout
#print axioms copy_identity
end V2.Sound.IOP.Payment
