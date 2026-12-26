import Priv.P14.Compare
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


open Concrete
local instance : NeZero Sound.p := ⟨Sound.prime_p.ne_zero⟩

def X (d : Observer.Expansion) : V M 8250 :=
  fun j => (PrivateDraws.baseWord ((Forest.tapes d).2.1 j)).getD 0
def Ydraw (e : Fin orderF ≃ F) (d : Observer.Expansion) : V F 3072 :=
  fun j => (PrivateDraws.pairRead e ((Forest.tapes d).2.2 j)).getD 0

theorem readBack (m : M) :
    ∃ t, PrivateDraws.baseWord t = some m := by
  let a := PrivateDraws.baseEquiv.symm m
  have lt : a.val < 2^31 - 2^31 % Sound.p := by
    exact a.isLt.trans_le (by decide)
  let u : Fin (2^31) := ⟨a.val,lt.trans_le (Nat.sub_le _ _)⟩
  have read : ZK.draw PrivateDraws.baseEquiv u = some m := by
    rw [ZK.draw,if_pos lt]
    have eq : (⟨u.val % Sound.p,Nat.mod_lt _ Sound.prime_p.pos⟩ : Fin Sound.p) = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [eq,Equiv.apply_symm_apply]
  refine ⟨PrivateDraws.unpack.symm (fun _ => u,0),?_⟩
  rw [PrivateDraws.baseWord,Equiv.apply_symm_apply,PrivateDraws.first]
  simp only [read,Option.isSome_some,if_true]

theorem allX : Function.Surjective X := by
  intro x
  choose t ht using fun j => readBack (x j)
  exact ⟨Forest.tapes.symm (0,t,0),by funext j; simp only [X,Equiv.apply_symm_apply,ht,Option.getD_some]⟩

def normal (t : IOP.Witness M) :=
  Concrete.observe (fun j => if Concrete.inactive j then 1 else 0) t = 0

theorem maskBalanced (t : IOP.Witness M) (ht : normal t) (x : V M 8250)
    (p : Points) (c : Fin 27) :
    weighted p (freeMap x + t) c 0 = 0 := by
  have h : normal (freeMap x + t) := by
    unfold normal at *
    rw [map_add,Concrete.balanced,ht,zero_add]
  have eq := congrArg (algebraMap M F) (congrFun h c)
  rw [Concrete.observe,LinearMap.pi_apply,LinearMap.sum_apply,Pi.zero_apply,map_sum,map_zero] at eq
  rw [weighted]
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro j _
  simp only [W,Fin.val_zero,if_true,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,smul_eq_mul,map_mul,apply_ite (algebraMap M F),map_one,map_zero,coeffs]

def baseColumns (t : IOP.Witness M) (a : Arithmetic) :=
  ∀ d (c : Fin 27), a.first d ⟨c.val,by omega⟩ = coeffs (freeMap (X d) + t) c

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
