import UpperRoots
noncomputable section
namespace V2.ClientProof.Path
open Aeneas Aeneas.Std Result AspisV2Client aspis_statement.poseidon24
open f5w24_prover.client_wallet
open V2.ClientProof.Interval (number inc more ended)
open Funds5P.InitState (array_index_usize_eq)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m : Usize}
abbrev It := core.ops.range.Range Usize

def fillStep (x : Group n) (p : It × Group m) : Result (ControlFlow (It × Group m) (Group m)) := do
  let (o,it) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize p.1
  match o with
  | none => ok (.done p.2)
  | some i =>
    let y ← children x i
    let a ← Array.update p.2 i y
    ok (.cont (it,a))

theorem levels (x : Group n) (init : Group m) (twice : n.val = 2*m.val) :
    ∃ u, loop (fillStep x) (⟨0#usize,m⟩,init) = .ok u ∧ u.val = level x.val := by
  let inv := fun b (p : It × Group m) => p.1.«end» = m ∧ p.1.start.val+b = m.val ∧
    ∀ j < p.1.start.val, p.2.val[j]? = some (combine x.val j)
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ m.val _ ⟨rfl,Nat.zero_add _,by simp⟩
  · rintro b ⟨⟨i,k⟩,a⟩ ⟨e,h,g⟩
    dsimp only at e h g
    subst k
    have lt : i.val < m.val := by omega
    have small : i.val < a.val.length := by rw [a.property]; exact lt
    have upd : ∃ u, Array.update a i (combine x.val i.val) = .ok u ∧
        u.val = a.val.set i.val (combine x.val i.val) := by
      simp [Array.update,List.getElem?_eq_getElem small,Array.from_val]
    obtain ⟨u,hu,eu⟩ := upd
    have next := number i m lt
    refine ⟨(⟨inc i,m⟩,u),?_,rfl,by dsimp only; omega,?_⟩
    · simp only [fillStep,more i m lt,uncurry,bind_ok,child _ i (by omega : 2*i.val+1 < n.val),hu]
    dsimp only
    intro j hj
    rw [eu,List.getElem?_set]
    by_cases same : i.val = j
    · subst j; simp [lt]
    simp [same,g j (by omega)]
  rintro ⟨⟨i,k⟩,u⟩ ⟨e,h,g⟩
  dsimp only at e h g
  subst k
  have eq := UScalar.val_eq_imp i m h
  subst i
  refine ⟨u,by simp only [fillStep,ended,uncurry,bind_ok],?_⟩
  apply List.ext_getElem
  · rw [level,List.length_map,List.length_range,x.property,u.property]; omega
  intro j hj _
  simp only [level,List.getElem_map,List.getElem_range]
  exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (g j (by rw [u.property] at hj; exact hj)))

theorem upper (x : Forest.Roots) (i : Usize) (lt : i.val < 8) :
    ∃ p, super_root_siblings_24 x i = .ok p ∧ p.val =
      [get x.val (i.val ^^^ 1),get (level x.val) ((i.val/2) ^^^ 1),
        get (level (level x.val)) ((i.val/4) ^^^ 1)] := by
  let z := Array.repeat 10#usize aspis_core.field.M31.ZERO
  obtain ⟨u,hu,eu⟩ := levels x (Array.repeat 4#usize z) (by decide)
  obtain ⟨v,hv,ev⟩ := levels u (Array.repeat 2#usize z) (by decide)
  have run1 : super_root_siblings_24_loop0 ⟨0#usize,4#usize⟩ x (Array.repeat 4#usize z) = .ok u := by
    unfold super_root_siblings_24_loop0
    convert hu using 2
    funext p
    obtain ⟨it,a⟩ := p
    simp only [super_root_siblings_24_loop0.body,fillStep,children,bind_ok,lift,Aeneas.Std.bind_assoc]
    rfl
  have run2 : super_root_siblings_24_loop1 ⟨0#usize,2#usize⟩ u (Array.repeat 2#usize z) = .ok v := by
    unfold super_root_siblings_24_loop1
    convert hv using 2
    funext p
    obtain ⟨it,a⟩ := p
    simp only [super_root_siblings_24_loop1.body,fillStep,children,bind_ok,lift,Aeneas.Std.bind_assoc]
    rfl
  have div2 : (Usize.wrapping_shr i 1#u32).val = i.val / 2 := by
    have eq : (1#u32).val % UScalarTy.Usize.numBits = 1 := by
      cases System.Platform.numBits_eq <;> simp_all only [UScalarTy.Usize_numBits_eq,UScalar.ofNatCore_val_eq]
    change (i.bv >>> ((1#u32).val % UScalarTy.Usize.numBits)).toNat = i.bv.toNat / 2
    rw [eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have div4 : (Usize.wrapping_shr i 2#u32).val = i.val / 4 := by
    have eq : (2#u32).val % UScalarTy.Usize.numBits = 2 := by
      cases System.Platform.numBits_eq <;> simp_all only [UScalarTy.Usize_numBits_eq,UScalar.ofNatCore_val_eq]
    change (i.bv >>> ((2#u32).val % UScalarTy.Usize.numBits)).toNat = i.bv.toNat / 4
    rw [eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have a := atIndex x (i ^^^ 1#usize) (by simp; exact Nat.xor_lt_two_pow (n := 3) lt (by decide))
  have b := atIndex u (Usize.wrapping_shr i 1#u32 ^^^ 1#usize) (by
    simp [div2]; exact Nat.xor_lt_two_pow (n := 2) (by change i.val/2 < 4; omega) (by decide))
  have c := atIndex v (Usize.wrapping_shr i 2#u32 ^^^ 1#usize) (by
    simp [div4]; exact Nat.le_of_lt_succ (Nat.xor_lt_two_pow (n := 1) (y := 1) (by change i.val/4 < 2; omega) (by decide)))
  unfold z at run1 run2
  simp only [super_root_siblings_24,lift,bind_ok,a,b,c,run1,run2]
  refine ⟨_,rfl,?_⟩
  simp [Array.make,Array.from_val,ev,eu,div2,div4]

#print axioms upper
end V2.ClientProof.Path
