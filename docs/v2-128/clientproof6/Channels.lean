import Evaluation
noncomputable section
namespace V2.ClientProof.Buffer
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (inc number more ended returned Channels Pack reversals)
open V2.ClientProof.Matrix (pick Range plus)
open Domain (both Shape)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option pp.maxSteps 200

def Sized (x : Channels) :=
  ∀ i : Nat, ∀ hi : i < 4, (x.val[i]'(by rw [x.property]; exact hi)).val.length = 1024

structure Common (k : Nat) (x y : Channels) : Prop where
  left : Sized x
  right : Sized y
  eq : ∀ i < k, x.val[i]? = y.val[i]?

theorem sizedSet (x : Channels) (h : Sized x) (i : Usize) (v : V) (hv : v.val.length = 1024) :
    Sized (x.set i ⟨v⟩) := by
  intro j hj
  by_cases e : i.val = j
  · subst j; simp only [Array.set_val_eq,List.getElem_set_self]; exact hv
  simpa only [Array.set_val_eq,List.getElem_set_ne e] using h _ hj

theorem pickChannel (x : Channels) (h : Sized x) (i : Usize) (lt : i.val < 4) :
    ∃ v, Array.index_mut_usize x i = .ok (v,x.set i) ∧ v.val.length = 1024 := by
  have len : i.val < x.val.length := by rw [x.property]; exact lt
  exact ⟨x.val[i.val],by simp only [Array.index_mut_usize,Funds5P.InitState.array_index_usize_eq _ _ _
    (List.getElem?_eq_getElem len),bind_tc_ok],h _ lt⟩

theorem writeChannel (x y : Channels) (i : Usize) (lt : i.val < 4)
    (h : Common i.val x y) (v : V) (hv : v.val.length = 1024) :
    Common (i.val+1) (x.set i ⟨v⟩) (y.set i ⟨v⟩) := by
  refine ⟨sizedSet _ h.left _ _ hv,sizedSet _ h.right _ _ hv,?_⟩
  intro j hj
  have a : i.val < x.val.length := by rw [x.property]; exact lt
  have b : i.val < y.val.length := by rw [y.property]; exact lt
  by_cases e : i.val = j
  · subst j; simp only [Array.set_val_eq,List.getElem?_set_self a,List.getElem?_set_self b]
  simp [Array.set_val_eq,e,h.eq j (by omega)]

def together (i : Nat) (x y : Channels × V) :=
  Common i x.1 y.1 ∧ x.2.val.length = 1024 ∧ y.2.val.length = 1024 ∧ (0 < i → x.2 = y.2)

def computeGroup {n : Usize} (d : BlockDomainF5) (job : Pack n) (g : Usize)
    (r : Range) (c : Channels) (s : V) :
    Result (ControlFlow (Range × Channels × V) (Channels × V)) := do
  let (o,r') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize r
  match o with
  | none => .ok (.done (c,s))
  | some i =>
    let a ← Array.index_usize job g
    let b ← Array.index_usize a i
    let (v,f) ← Array.index_mut_usize c i
    let (q,back) ← lift (alloc.vec.Vec.deref_mut v)
    let (u,w) ← d.eval_256_m31x4 b q s
    .ok (.cont (r',f (back u),w))

theorem group {n : Usize} (calls : reversals) (d : BlockDomainF5) (hd : Shape d)
    (job : Pack n) (g : Usize) (hg : g.val < n.val)
    (x y : Channels) (s t : V) (hx : Sized x) (hy : Sized y)
    (hs : s.val.length = 1024) (ht : t.val.length = 1024) :
    let run := fun c v => loop (fun (r,a,b) => computeGroup d job g r a b) (⟨0#usize,4#usize⟩,c,v)
    ∃ c v, run x s = .ok (c,v) ∧ run y t = .ok (c,v) ∧ Sized c ∧ v.val.length = 1024 := by
  let body := fun (r,a,b) => computeGroup d job g r a b
  have init : together 0 (x,s) (y,t) := ⟨⟨hx,hy,by simp⟩,hs,ht,by simp⟩
  obtain ⟨⟨c,u⟩,⟨b,v⟩,l,r,h,lu,_,eq⟩ := both 4#usize together id body _ _ init
    (by
      rintro i hi ⟨a,p⟩ ⟨b,q⟩ ⟨rel,hp,hq,_⟩
      obtain ⟨row,hr,_⟩ := pick job g hg
      obtain ⟨coef,hc,_⟩ := pick row i hi
      obtain ⟨e,he,le⟩ := pickChannel a rel.left i hi
      obtain ⟨f,hf,lf⟩ := pickChannel b rel.right i hi
      obtain ⟨m,z,ev,ev',hm,hz⟩ := evaluate calls d hd coef e.slice f.slice p q le lf hp hq
      refine ⟨(a.set i ⟨m⟩,z),(b.set i ⟨m⟩,z),?_,?_,writeChannel a b i hi rel m hm,hz,hz,fun _ => rfl⟩ <;>
        simp only [body,computeGroup,more i 4#usize hi,uncurry,lift,alloc.vec.Vec.deref_mut,bind_ok,hr,hc,he,hf,ev,ev'])
    (by rintro ⟨a,p⟩; simp only [body,computeGroup,ended,uncurry,bind_ok,id])
  have same : c = b := by
    apply (Array.eq_iff _ _).mpr
    apply List.ext_getElem?
    intro j
    by_cases lt : j < (4#usize).val
    · exact h.eq _ lt
    rw [List.getElem?_eq_none (by rw [c.property]; omega),List.getElem?_eq_none (by rw [b.property]; omega)]
  have last : u = v := eq (by decide)
  subst b; subst v
  exact ⟨c,u,l,r,h.left,lu⟩

theorem group1 (calls : reversals) (d : BlockDomainF5) (hd : Shape d)
    (job : Pack 8#usize) (g : Usize) (hg : g.val < 8)
    (x y : Channels) (s t : V) (hx : Sized x) (hy : Sized y)
    (hs : s.val.length = 1024) (ht : t.val.length = 1024) :
    ∃ c v, encode_c1_block_into_loop0_loop0 ⟨0#usize,4#usize⟩ d job x s g = .ok (c,v) ∧
      encode_c1_block_into_loop0_loop0 ⟨0#usize,4#usize⟩ d job y t g = .ok (c,v) ∧
      Sized c ∧ v.val.length = 1024 := by
  exact group calls d hd job g hg x y s t hx hy hs ht

theorem group2 (calls : reversals) (d : BlockDomainF5) (hd : Shape d)
    (job : Pack 3#usize) (g : Usize) (hg : g.val < 3)
    (x y : Channels) (s t : V) (hx : Sized x) (hy : Sized y)
    (hs : s.val.length = 1024) (ht : t.val.length = 1024) :
    ∃ c v, encode_c2_block_into_loop0_loop0 ⟨0#usize,4#usize⟩ d job x s g = .ok (c,v) ∧
      encode_c2_block_into_loop0_loop0 ⟨0#usize,4#usize⟩ d job y t g = .ok (c,v) ∧
      Sized c ∧ v.val.length = 1024 := by
  exact group calls d hd job g hg x y s t hx hy hs ht

#print axioms group1
#print axioms group2
end V2.ClientProof.Buffer
