import Priv.P8.Upper

noncomputable section
namespace V2.ZK.Concrete.Dependence
open Sound Finset
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

abbrev Y := Fin 254 → G
def read (n : ℕ) : Y →ₗ[G] G := LinearMap.proj ⟨n%254,by omega⟩

variable (p : Points)
theorem lift (f g : Y →ₗ[G] G) (h : ∀ j, f ((unrestricted p).col j) = g ((unrestricted p).col j))
    (y : U p) : f y.val = g y.val := by
  have sub : U p ≤ LinearMap.ker (f-g) := by
    rw [U,Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact sub_eq_zero.mpr (h j)
  exact sub_eq_zero.mp (show f y.val - g y.val = 0 from sub y.property)

local notation "ι" => (algebraMap F G)
local notation "μ" => (algebraMap M F)
local notation "v" => Matrix.col (unrestricted p)

theorem low (j : Fin 1024) (n : ℕ) (hn : n < 92) :
    read n (v j) = ι (W p n j.val) := by
  simp only [read,LinearMap.proj_apply,Matrix.col_apply,unrestricted,
    Nat.mod_eq_of_lt (show n < 254 by omega),if_pos hn]

theorem high (j : Fin 1024) (n : ℕ) (hn : 92 ≤ n) (lt : n < 254) :
    read n (v j) = L p (n-92) j.val := by
  simp only [read,LinearMap.proj_apply,Matrix.col_apply,unrestricted,
    Nat.mod_eq_of_lt lt,if_neg (not_lt.mpr hn)]

theorem splitLine (x : M) (n : ℕ) :
    line x n 8 = line x (n%4) 8 * line x (4*(n/4)) 8 := by
  unfold line
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  have lo := Nat.testBit_mod_two_pow n 2 k
  have hi := Nat.testBit_two_pow_mul (i := 2) (a := n/4) (j := k)
  change (n%4).testBit k = _ at lo
  change (4*(n/4)).testBit k = _ at hi
  rw [lo,hi]
  by_cases h : k < 2
  · simp only [h,decide_true,Bool.true_and,decide_eq_false (not_le.mpr h),Bool.false_and,
      Bool.false_eq_true,if_false,mul_one]
  · have e : (n/4).testBit (k-2) = n.testBit k := by
      rw [show 4 = 2^2 by rfl,Nat.testBit_div_two_pow,Nat.sub_add_cancel (by omega)]
    simp [h,show k ≥ 2 by omega,e]

def basis (q : Fin 21) (i : ℕ) := ι (μ (line (p.node q) i 8))

theorem origin (q : Fin 21) : basis p q 0 = 1 := by
  simp [basis,line]

theorem original (j : Fin 1024) (q : Fin 21) (t : ℕ) (ht : t < 4) :
    read (8+4*q.val+t) (v j) =
      if j.val%4 = t then basis p q (j.val/4) else 0 := by
  rw [low p j _ (by omega), W,if_neg (by omega),if_neg (by omega),leaf]
  have e : (⟨((8+4*q.val+t-8)/4)%21,by omega⟩ : Fin 21) = q := Fin.ext (by simp; omega)
  rw [e,show (8+4*q.val+t-8)%4 = t by omega]
  split <;> simp only [basis,map_zero]

theorem channel (j : Fin 1024) (q : Fin 21) (s : ℕ) (hs : s < 4) :
    read (156+4*q.val+s) (v j) =
      if j.val/4%4 = s then p.alpha^(j.val%4) * basis p q (4*(j.val/16)) else 0 := by
  rw [high p j _ (by omega) (by omega),L,if_neg (by omega),if_pos (by omega)]
  have e : (⟨((156+4*q.val+s-92-64)/4)%21,by omega⟩ : Fin 21) = q := Fin.ext (by simp; omega)
  rw [e,show (156+4*q.val+s-92-64)%4 = s by omega]
  rfl

theorem finalEntry (j : Fin 1024) (i : ℕ) (hi : i < 64) :
    read (92+i) (v j) =
      if j.val/16 = i then p.alpha^(j.val%4) * p.beta^(j.val/4%4) else 0 := by
  rw [high p j _ (by omega) (by omega),Nat.add_sub_cancel_left,L,if_pos hi]

def dot (n : ℕ) (f : ℕ → G) (r : ℕ → ℕ) : Y →ₗ[G] G :=
  ∑ i ∈ range n, f i • read (r i)

theorem applyDot (n : ℕ) (f : ℕ → G) (r : ℕ → ℕ) (y : Y) :
    dot n f r y = ∑ i ∈ range n, f i * read (r i) y := by
  simp only [dot,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem isolated {n a : ℕ} (ha : a < n) (f : ℕ → G) (r : ℕ → ℕ) (y : Y) (x : G)
    (h : ∀ i < n, read (r i) y = if a = i then x else 0) :
    dot n f r y = f a * x := by
  rw [applyDot,sum_eq_single_of_mem a (mem_range.mpr ha)]
  · rw [h a ha,if_pos rfl]
  · intro i hi ne
    rw [h i (mem_range.mp hi),if_neg ne.symm,mul_zero]

def orig (q : Fin 21) (t : ℕ) := 8+4*q.val+t
def chan (q : Fin 21) (s : ℕ) := 156+4*q.val+s
def msg (i : ℕ) := 92+i

theorem firstLine (q : Fin 21) (y : U p) :
    dot 4 (p.alpha ^ ·) (orig q) y.val = dot 4 (basis p q) (chan q) y.val := by
  apply lift
  intro j
  rw [isolated (by omega : j.val%4 < 4) _ (orig q) _ _ (original p j q),
      isolated (by omega : j.val/4%4 < 4) _ (chan q) _ _ (channel p j q)]
  unfold basis
  rw [splitLine _ (j.val/4),Nat.div_div_eq_div_mul,map_mul,map_mul,mul_left_comm]

theorem secondLine (q : Fin 21) (y : U p) :
    dot 4 (p.beta ^ ·) (chan q) y.val =
      dot 64 (fun i => basis p q (4*i)) msg y.val := by
  apply lift
  intro j
  rw [isolated (by omega : j.val/4%4 < 4) _ (chan q) _ _ (channel p j q),
      isolated (by omega : j.val/16 < 64) _ msg _ _ (finalEntry p j)]
  ring

#print axioms firstLine
#print axioms secondLine
end V2.ZK.Concrete.Dependence
