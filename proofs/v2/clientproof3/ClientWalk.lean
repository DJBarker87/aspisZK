import ClientDigests
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)

def orient (x y : Words) (bit : U32) :=
  if bit = 0#u32 then (x,y) else (y,x)

theorem ordered (x y : Words) (b : U32) : ordered_24 x y b = .ok (orient x y b) := by
  simp only [ordered_24,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,bind_ok,
    aspis_core.field.M31.ZERO,decide_eq_true_eq,orient]
  split <;> rfl

theorem compress (t : CTrace) (k : Usize) (l r : Words)
    (ht : Good t) (hk : k.val < 57) (hl : DigestCanonical l) (hr : DigestCanonical r) :
    ∃ u, write_node_24 t k l r = .ok (Path.parent l r,u) ∧ Good u ∧
      DigestCanonical (Path.parent l r) := by
  obtain ⟨d,u,e,g,c,h⟩ := nodeWrite t k l r ht hk (cleanOfCanonical _ hl) (cleanOfCanonical _ hr)
  obtain ⟨_,ca,eq⟩ := (node l r).choose_spec
  exact ⟨u,by rw [e,sameWords c ca (h.trans eq.symm)]; rfl,g,ca⟩

def branchAt (x y : Words) (b : U32) :=
  let z := orient x y b
  Path.parent z.1 z.2

theorem climbOne (t : CTrace) (i k : Usize) (x y : Words) (b : U32)
    (ht : Good t) (hi : i.val < 24) (hk : k.val < 57)
    (hx : DigestCanonical x) (hy : DigestCanonical y) (hb : b.val < P24) :
    ∃ v u, write_path_aux_24 t i b x (orient x y b).1 (orient x y b).2 = .ok v ∧
      write_node_24 v k (orient x y b).1 (orient x y b).2 = .ok (branchAt x y b,u) ∧
      Good u ∧ DigestCanonical (branchAt x y b) := by
  have both : DigestCanonical (orient x y b).1 ∧ DigestCanonical (orient x y b).2 := by
    unfold orient; split
    · exact ⟨hx,hy⟩
    exact ⟨hy,hx⟩
  obtain ⟨v,e,g⟩ := pathAux t i b x _ _ ht hi hb (cleanOfCanonical _ hx)
    (cleanOfCanonical _ both.1) (cleanOfCanonical _ both.2)
  obtain ⟨u,a,f,c⟩ := compress v k _ _ g hk both.1 both.2
  exact ⟨v,u,e,a,f,c⟩

def walk (siblings : List Words) (bit : Usize → U32) : Nat → Usize → Words → Words
  | 0, _, x => x
  | n+1, i, x => walk siblings bit n (inc i)
      (branchAt x (Path.get siblings i.val) (bit i))

def members {n : Usize} (a : Array Words n) := ∀ d ∈ a.val, DigestCanonical d
theorem readSibling {n : Usize} (a : Array Words n) (i : Usize) (m : members a)
    (lt : i.val < n.val) :
    Array.index_usize a i = .ok (Path.get a.val i.val) ∧
      DigestCanonical (Path.get a.val i.val) := by
  have h : i.val < a.val.length := by rw [a.property]; exact lt
  rw [Path.get,List.getElem?_eq_getElem h,Option.getD_some]
  exact ⟨Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem h),
    m _ (List.getElem_mem h)⟩

def localBit (j : U32) (i : Usize) := U32.wrapping_shr j (UScalar.cast .U32 i) &&& 1#u32
def upperBit (j : U8) (i : Usize) :=
  core.convert.num.FromU32U8.from (U8.wrapping_shr j (UScalar.cast .U32 i) &&& 1#u8)

theorem upperSmall (j : U8) (i : Usize) : (upperBit j i).val < P24 := by
  let z := U8.wrapping_shr j (UScalar.cast .U32 i) &&& 1#u8
  change (UScalar.cast .U32 z).val < 2147483647
  have eq : (UScalar.cast .U32 z).val = z.val := by apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  rw [eq]
  scalar_tac

theorem localWalk (a : Array Words 20#usize) (j : U32) (m : members a)
    (n : Nat) (i : Usize) (t : CTrace) (x : Words) (rem : i.val + n = 20)
    (ht : Good t) (hx : DigestCanonical x) :
    ∃ u, build_common_24_loop0 ⟨i,20#usize⟩ t a j x =
      .ok (u,walk a.val (localBit j) n i x) ∧ Good u ∧
      DigestCanonical (walk a.val (localBit j) n i x) := by
  induction n generalizing i t x with
  | zero =>
    have e : i = 20#usize := UScalar.val_eq_imp _ _ rem
    subst i
    refine ⟨t,?_,ht,hx⟩
    unfold build_common_24_loop0
    rw [loop.eq_1]
    simp only [build_common_24_loop0.body,ended,uncurry,bind_ok,walk]
  | succ n ih =>
    have lt : i.val < 20 := by omega
    obtain ⟨read,cy⟩ := readSibling a i m lt
    obtain ⟨v,u,hv,hu,gu,cu⟩ := climbOne t (Usize.wrapping_add 1#usize i)
      (Usize.wrapping_add 5#usize i) x _ (localBit j i) ht
      (by rw [smallAdd (by change 1+i.val ≤ 64; omega)]; change 1+i.val < 24; omega)
      (by rw [smallAdd (by change 5+i.val ≤ 64; omega)]; change 5+i.val < 57; omega)
      hx cy (lowBit _)
    obtain ⟨w,hw,gw,cw⟩ := ih (inc i) u _ (by rw [number i 20#usize lt]; omega) gu cu
    refine ⟨w,?_,gw,cw⟩
    unfold build_common_24_loop0
    rw [loop.eq_1]
    simp only [build_common_24_loop0.body.eq_def a j ⟨i,20#usize⟩ t x,more i 20#usize lt,uncurry,bind_ok,lift,read,ordered x,
      ← localBit.eq_def,hv,hu,walk]
    exact hw

theorem upperWalk (a : Array Words 3#usize) (j : U8) (m : members a)
    (n : Nat) (i : Usize) (t : CTrace) (x : Words) (rem : i.val + n = 3)
    (ht : Good t) (hx : DigestCanonical x) :
    ∃ u, build_common_24_loop1 ⟨i,3#usize⟩ t j a x =
      .ok (u,walk a.val (upperBit j) n i x) ∧ Good u ∧
      DigestCanonical (walk a.val (upperBit j) n i x) := by
  induction n generalizing i t x with
  | zero =>
    have e : i = 3#usize := UScalar.val_eq_imp _ _ rem
    subst i
    refine ⟨t,?_,ht,hx⟩
    unfold build_common_24_loop1
    rw [loop.eq_1]
    simp only [build_common_24_loop1.body,ended,uncurry,bind_ok,walk]
  | succ n ih =>
    have lt : i.val < 3 := by omega
    obtain ⟨read,cy⟩ := readSibling a i m lt
    obtain ⟨v,u,hv,hu,gu,cu⟩ := climbOne t (Usize.wrapping_add 21#usize i)
      (Usize.wrapping_add 54#usize i) x _ (upperBit j i) ht
      (by rw [smallAdd (by change 21+i.val ≤ 64; omega)]; change 21+i.val < 24; omega)
      (by rw [smallAdd (by change 54+i.val ≤ 64; omega)]; change 54+i.val < 57; omega)
      hx cy (upperSmall j i)
    obtain ⟨w,hw,gw,cw⟩ := ih (inc i) u _ (by rw [number i 3#usize lt]; omega) gu cu
    refine ⟨w,?_,gw,cw⟩
    unfold build_common_24_loop1
    rw [loop.eq_1]
    simp only [build_common_24_loop1.body.eq_def j a ⟨i,3#usize⟩ t x,more i 3#usize lt,uncurry,bind_ok,lift,read,ordered x,
      ← upperBit.eq_def,hv,hu,walk]
    exact hw
#print axioms localWalk
#print axioms upperWalk
end V2.ClientProof.Construction
