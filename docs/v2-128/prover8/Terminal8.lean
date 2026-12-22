import Suffix8

namespace V2.Prover8.Term
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Prover7
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_core.field.quintic aspis_statement.pool_v1.f5w24_terminal
open aspis_statement.pool_v1.f5w24_copy aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def At {n : Usize} (v : Array Quintic n) (i : ℕ) (x : F) :=
  ∃ q, v.val[i]? = some q ∧ CanonF q ∧ absF q = x

structure Lanes (f : Fin 33 → F) (x : Payment.Point) (a : Claims)
    (pos : Array Quintic 7#usize) (sem : Array Quintic 24#usize)
    (h1 h2 : Quintic) (c : CopyPairTerminal24) : Prop where
  poseidon : ∀ j : Fin 7, At pos j.val (f ⟨j.val,by omega⟩)
  payment : ∀ j : Fin 24, At sem j.val (f ⟨7+j.val,by omega⟩)
  r1 : CanonF c.residual1 ∧ absF c.residual1 = f 31
  r2 : CanonF c.residual2 ∧ absF c.residual2 = f 32
  active : CanonF c.active ∧ absF c.active = Payment.Pin3.activeAt x
  first : CanonF h1 ∧ absF h1 = a 0 27
  second : CanonF h2 ∧ absF h2 = a 0 28

def coefficients (s : Payment.Statement) (a : Claims) (x : Payment.Point) (w : Wide) :=
  Payment.Pin3.atPoint s (copyCoins w) x (extend a)

theorem suffix_refines (s : Payment.Statement) (a : Claims) (x : Payment.Point) (w : Wide)
    (pt : Array Quintic 10#usize) (wide : Array Quintic 17#usize)
    (hx : ∀ i : Fin 10, At pt i.val (x i)) (hw : ∀ j : Fin 17, At wide j.val (w j))
    (pos : Array Quintic 7#usize) (sem : Array Quintic 24#usize) (h1 h2 : Quintic)
    (c : CopyPairTerminal24) (hl : Lanes (coefficients s a x w) x a pos sem h1 h2 c) :
    ∃ out, suffix pt wide pos sem h1 h2 c = Result.ok (.Ok out) ∧
      CanonF out ∧ absF out = terminal s a x w := by
  let f := coefficients s a x w
  let sf := fun k : ℕ => if h : k < 24 then f ⟨7+k,by omega⟩ else 0
  let pf := fun k : ℕ => if h : k < 7 then f ⟨k,by omega⟩ else 0
  obtain ⟨th,ith,cth,vth⟩ := hw 12
  obtain ⟨b,eb,vb,cb⟩ := build_multiplier th cth
  obtain ⟨r,er,cr,vr⟩ := prepared_mul_add b c.residual2 c.residual1 cb hl.r2.1 hl.r1.1
  obtain ⟨r1,e1,c1,v1⟩ := terminal_loop1_refines sem sf
    (fun k hk => by simp only [sf,dite_eq_left hk]; exact hl.payment ⟨k,hk⟩)
    b cb r cr 24#usize (by decide)
  obtain ⟨r2,e2,c2,v2⟩ := terminal_loop2_refines pos pf
    (fun k hk => by simp only [pf,dite_eq_left hk]; exact hl.poseidon ⟨k,hk⟩)
    b cb r1 c1 7#usize (by decide)
  have comp : absF r2 = (Polynomial.ofFn 33 f).eval (w 12) := by
    rw [v2,v1,vr,hl.r2.2,hl.r1.2,vb,vth,poly_ofFn_33_eval]
    simp only [UScalar.ofNatCore_val_eq,Fin.isLt,ite_true,sf,pf,_root_.dite_true]
    unfold f
    ring
  obtain ⟨z,ez,hz⟩ := z_rand_from_fn_refines wide (equalityPoint w) (fun i => hw ⟨i.val,by omega⟩)
  obtain ⟨eq,eeq,ceq,veq⟩ := equality_value_24_refines z pt (equalityPoint w) x hz hx
  obtain ⟨mu,imu,cmu,vmu⟩ := hw 10
  obtain ⟨sq,esq,csq,vsq⟩ := f_square mu cmu
  obtain ⟨u,eu,cu,vu⟩ := f_sub Quintic.ONE c.active canon_quintic_one hl.active.1
  obtain ⟨v,ev,cv,vv⟩ := f_mul sq u csq cu
  obtain ⟨d,ed,cd,vd⟩ := f_add mu v cmu cv
  obtain ⟨y,ey,cy,vy⟩ := f_mul sq h2 csq hl.second.1
  obtain ⟨t,et,ct,vt⟩ := f_add h1 y hl.first.1 cy
  obtain ⟨p,ep,cp,vp⟩ := f_mul eq r2 ceq c2
  obtain ⟨q,eq',cq,vq⟩ := f_mul d t cd ct
  obtain ⟨out,eo,co,vo⟩ := f_add p q cp cq
  refine ⟨out,?_,co,?_⟩
  · have ls : Slice.len (Array.to_slice sem) = 24#usize := UScalar.val_eq_imp _ _ (by simp [Slice.len,sem.property])
    have lp : Slice.len (Array.to_slice pos) = 7#usize := UScalar.val_eq_imp _ _ (by simp [Slice.len,pos.property])
    simp only [suffix,array_index_of_getElem? wide 12#usize ith,eb,er,bind_lift,ls,e1,lp,e2,
      ez,eeq,array_index_of_getElem? wide 10#usize imu,esq,eu,ev,ed,ey,et,ep,eq',eo,bind_ok]
  · rw [vo,vp,vq,veq,comp,vd,vv,vu,absF_one,hl.active.2,vt,vy,vsq,vmu,hl.first.2,hl.second.2]
    rfl

/-- The prefix ends immediately after evaluate_pair_with_selectors_24.
Quantification over continuations separates the produced lanes from their evaluation. -/
def Front (pub : PairForestTerminalStatement24) (s : Payment.Statement) : Prop :=
  ∀ (claims : Array (Array Quintic 30#usize) 3#usize)
    (pt : Array Quintic 10#usize) (wide : Array Quintic 17#usize)
    (a : Claims) (x : Payment.Point) (w : Wide),
    (∀ i : Fin 3, ∀ j : Fin 30, At (claims.val[i.val]'(by rw [claims.property]; exact i.isLt))
       j.val (a i j)) →
    (∀ i : Fin 10, At pt i.val (x i)) → (∀ j : Fin 17, At wide j.val (w j)) →
    ∃ pos sem h1 h2 c, Lanes (coefficients s a x w) x a pos sem h1 h2 c ∧
      ∀ k, front pub claims pt wide k = k pos sem h1 h2 c

theorem terminal_of_front {pub s} (h : Front pub s) : TerminalF5W24Spec pub (terminal s) := by
  intro claims pt wide hc hp hw
  let a : Claims := fun i j =>
    absF ((claims.val[i.val]'(by rw [claims.property]; exact i.isLt)).val[j.val]'(by
      rw [Aeneas.Std.Array.property]; exact j.isLt))
  let x : Payment.Point := fun i => absF (pt.val[i.val]'(by rw [pt.property]; exact i.isLt))
  let w : Wide := fun j => absF (wide.val[j.val]'(by rw [wide.property]; exact j.isLt))
  have hx : ∀ i : Fin 10, At pt i.val (x i) := fun i =>
    ⟨_,List.getElem?_eq_getElem (by rw [pt.property]; exact i.isLt),hp i,rfl⟩
  have hy : ∀ j : Fin 17, At wide j.val (w j) := fun j =>
    ⟨_,List.getElem?_eq_getElem (by rw [wide.property]; exact j.isLt),hw j,rfl⟩
  obtain ⟨pos,sem,h1,h2,c,lanes,run⟩ := h claims pt wide a x w
    (fun i j => ⟨_,List.getElem?_eq_getElem (by rw [Aeneas.Std.Array.property]; exact j.isLt),hc i j,rfl⟩)
    hx hy
  rw [cut,run]
  exact suffix_refines s a x w pt wide hx hy pos sem h1 h2 c lanes

#print axioms suffix_refines
#print axioms terminal_of_front
end
end V2.Prover8.Term
