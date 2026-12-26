import ArithDraws

noncomputable section
namespace V2.Coupling.R3.FieldOrder
open Sound Sound.IOP.Payment ZK3 ZK3.Hybrid.Lazy MultiRho3
open ZK3.Concrete ZK3.Campaign.Seeded.Online Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000
local notation "e₀" => Cost2.v2EquivF_comp
attribute [local irreducible] rolling

-- Every field vector has successful preimages. We may fix the two
-- base tapes independently of the field vector.
theorem realise (y : Fin 3072 → F) :
    ∃ x, usable e₀ (traceOrder x) ∧ Ydraw e₀ x = y := by
  obtain ⟨a,ha⟩ := readBack 0
  choose t ht using fun j => readBackPair e₀ (y j)
  obtain ⟨b,hb⟩ := (rolling 8246).surjective (fun _ => a)
  let x := Forest.tapes.symm (fun _ => a,b,t)
  have htapes : Forest.tapes x = (fun _ => a,b,t) := Forest.tapes.apply_symm_apply _
  have htr : Forest.tapes (traceOrder x) = (fun _ => a,fun _ => a,t) := by
    simp only [traceOrder,Equiv.trans_apply,Forest.tapes.apply_symm_apply,htapes,
      Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,hb]
  refine ⟨x,?_,?_⟩
  · rw [usable,htr]
    exact ⟨fun _ => by rw [ha]; rfl,fun _ => by rw [ha]; rfl,fun j => by rw [ht]; rfl⟩
  · funext j
    rw [Ydraw,htapes,ht]
    rfl

def site (k : Fin 280) := logical (maskCol k)
def shifted (y : Fin 3072 → F) (t : F) (j : Fin 3072) :=
  y j + if j = 2049 then t else 0

theorem site_iff (k : Fin 280) : site k = 2049 ↔ k = 270 := by
  rw [site, show (2049 : Fin 3072) = logical (maskCol 270) from Fin.ext firstConstant.1.symm]
  exact (logical_inj.comp mask_inj).eq_iff

def oldMask (y : Fin 3072 → F) := fun k : Fin 280 => y ⟨2366+k.val,by omega⟩
def physicalMask (y : Fin 3072 → F) := y ∘ site

theorem fixed (y : Fin 3072 → F) (t : F) :
    oldMask (shifted y t) = oldMask y := by
  funext k
  have h : (⟨2366+k.val,by omega⟩ : Fin 3072) ≠ 2049 := by
    intro e
    have : 2366+k.val = 2049 := congrArg Fin.val e
    omega
  simp only [oldMask,shifted,h,ite_false,add_zero]

theorem translated (y : Fin 3072 → F) (t : F) (z : Point) :
    maskFunction (physicalMask (shifted y t)) z =
      maskFunction (physicalMask y) z + t := by
  have h (j : Fin 270) : (⟨j.val,by omega⟩ : Fin 280) ≠ 270 :=
    fun e => j.isLt.ne (congrArg Fin.val e)
  have c (i : Fin 10) : (⟨270+i.val,by omega⟩ : Fin 280) = 270 ↔ i = 0 := by
    rw [Fin.ext_iff,Fin.ext_iff]
    change 270+i.val = 270 ↔ i.val = 0
    omega
  simp only [maskFunction,physicalMask,Function.comp_apply,shifted,site_iff,h,c,
    ite_false,add_zero,Pi.add_apply,Finset.sum_add_distrib]
  have h0 : (∑ i : Fin 10, if i = 0 then t else 0) = t := by
    rw [Finset.sum_eq_single (0 : Fin 10) (fun _ _ h => if_neg h) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
  rw [h0]
  ring

-- For fixed other inputs and a fixed evaluation point there is exactly
-- one offset for which the two masks coincide.
theorem uniqueOffset (y : Fin 3072 → F) (z : Point) :
    ∃! t : F, maskFunction (physicalMask (shifted y t)) z =
      maskFunction (oldMask (shifted y t)) z := by
  simp only [translated,fixed]
  exact ⟨_,add_sub_cancel _ _,fun t eq => by rw [← eq,add_sub_cancel_left]⟩

theorem acceptedConflict (z : Point) :
    ∃ x, usable e₀ (traceOrder x) ∧
      maskFunction (selected (layout x)) z ≠ maskFunction (selected (traceOrder x)) z := by
  obtain ⟨t,_,uniq⟩ := uniqueOffset 0 z
  obtain ⟨x,ok,hx⟩ := realise (shifted 0 (t+1))
  refine ⟨x,ok,fun eq => ?_⟩
  have a : selected (layout x) = physicalMask (Ydraw e₀ x) := funext (ordered x)
  have b : selected (traceOrder x) = oldMask (Ydraw e₀ x) := funext (prior x)
  rw [a,b,hx] at eq
  exact one_ne_zero (add_left_cancel ((uniq _ eq).trans (add_zero t).symm))

#print axioms realise
#print axioms translated
#print axioms uniqueOffset
#print axioms acceptedConflict
end V2.Coupling.R3.FieldOrder
