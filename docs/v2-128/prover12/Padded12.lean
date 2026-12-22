import Projection12
import Cubic12
import Withdrawal11

namespace V2.Prover12.Poly
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Prover11.Arith
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover11
open V2.Prover7.Withdrawal (stmt)
open aspis_core.field.decic aspis_core.field.quintic f5w24_one_tx alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev first := recorded.pair.val[0]'(by rw [recorded.pair.property]; decide)
abbrev second := recorded.pair.val[1]'(by rw [recorded.pair.property]; decide)

theorem fold0 : absG first = evalG alpha0 := by rfl
theorem fold1 : absG second = evalG alpha1 := by rfl

theorem cubic (x a b c d : Decic) (hx : CanonG x) (ha : CanonG a) (hb : CanonG b)
    (hc : CanonG c) (hd : CanonG d) (t : GNat) (e : absG x = evalG t) :
    ∃ z, cubic_g x (Array.make 4#usize [a,b,c,d]) = Result.ok z ∧ CanonG z ∧
      absG z = evalG (eval t a b c d) := by
  obtain ⟨i,ei,ci,ri⟩ := g_mul_add _ _ _ hd hx hc
  obtain ⟨j,ej,cj,rj⟩ := g_mul_add _ _ _ ci hx hb
  obtain ⟨k,ek,ck,rk⟩ := g_mul_add _ _ _ cj hx ha
  let h := Array.make 4#usize [a,b,c,d]
  have read : Array.index_usize h 0#usize = Result.ok a ∧ Array.index_usize h 1#usize = Result.ok b ∧
      Array.index_usize h 2#usize = Result.ok c ∧ Array.index_usize h 3#usize = Result.ok d :=
    ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨e0,e1,e2,e3⟩ := read
  refine ⟨k,?_,ck,?_⟩
  · change cubic_g x h = _
    simp only [cubic_g,e0,e1,e2,e3,bind_ok,ei,ej,ek]
  simp only [rk,rj,ri,e,eval,evalG_gMul,evalG_gAdd]
  rfl

def geo := Geo.checked.choose
def proj := (Geo.projected geo Geo.checked.choose_spec.2).choose

def Halves :=
  line_sums_half_g openings9 recorded.queries geo Geo.w (Vec.deref proj.line) 0#usize =
    .ok low ∧
  line_sums_half_g openings9 recorded.queries geo Geo.w (Vec.deref proj.line) 1#usize =
    .ok high

attribute [local irreducible] geo proj openings9

theorem combine (half : Halves) :
    ∃ lhs query, line_sums_and_cubic_g openings9 recorded.queries geo Geo.w (Vec.deref proj.line)
      recorded.pair merged = Result.ok (lhs,b4,query) ∧
      core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs b4 = Result.ok false ∧
      CanonG query ∧ absG query = evalG queryClaim := by
  obtain ⟨l,el,cl,vl⟩ := cubic first a0 a1 a2 a3 (can.pair 0) ca0 ca1 ca2 ca3 _ fold0
  obtain ⟨r,er,cr,vr⟩ := cubic second b0 b1 b2 b3 (can.pair 1) cb0 cb1 cb2 cb3 _ fold1
  rw [left] at vl
  rw [right] at vr
  refine ⟨l,r,?_,?_,cr,vr⟩
  · have e0 : Array.index_usize recorded.pair 0#usize = .ok first := rfl
    have e1 : Array.index_usize recorded.pair 1#usize = .ok second := rfl
    rw [line_sums_and_cubic_g,e0,bind_ok,merged,el,bind_ok,half.1,bind_ok,half.2,bind_ok]
    simp only [e1,bind_ok,Decic.new,
      show Array.index_usize low 0#usize = .ok b0.lo from rfl,
      show Array.index_usize high 0#usize = .ok b0.hi from rfl,
      show Array.index_usize low 1#usize = .ok b1.lo from rfl,
      show Array.index_usize high 1#usize = .ok b1.hi from rfl,
      show Array.index_usize low 2#usize = .ok b2.lo from rfl,
      show Array.index_usize high 2#usize = .ok b2.hi from rfl,
      show Array.index_usize low 3#usize = .ok b3.lo from rfl,
      show Array.index_usize high 3#usize = .ok b3.hi from rfl,
      show Array.index_usize low 4#usize = .ok b4.lo from rfl,
      show Array.index_usize high 4#usize = .ok b4.hi from rfl]
    change Aeneas.Std.bind (cubic_g second (Array.make 4#usize [b0,b1,b2,b3]))
      (fun y => Result.ok (l,b4,y)) = _
    rw [er,bind_ok]
  · have eq : absG l = absG b4 := vl
    rw [decic_ne_refines l b4 cl cb4,eq]
    simp

theorem prepared_geometry :
    checked_geometry_f5 recorded.queries (Vec.deref hintVec) = .ok (.Ok geo) ∧
    (∃ len : geo.line_z.val.length = 21,
      (∀ i : Fin 21, CanonM31 (geo.line_z.val[i.val]'(by rw [len]; exact i.isLt))) ∧
      (∀ i : Fin 21, absM31 (geo.line_z.val[i.val]'(by rw [len]; exact i.isLt)) =
        replayLineZ (recorded.queries.val[i.val]'(by rw [recorded.queries.property]; exact i.isLt)).val)) ∧
    projected_f5 Geo.w geo = .ok (.Ok proj) := by
  unfold proj geo
  have hg := Geo.checked.choose_spec
  refine ⟨hg.1,⟨hg.2.2.1,?_,?_⟩,(Geo.projected _ hg.2).choose_spec.1⟩
  · intro i
    obtain ⟨_,x,_,hx,_,cx,_⟩ := hg.2.2.2 i i.isLt
    rw [← Option.some.inj ((List.getElem?_eq_getElem (by rw [hg.2.2.1]; exact i.isLt)).symm.trans hx)] at cx
    exact cx
  · intro i
    obtain ⟨_,x,_,hx,_,_,vx⟩ := hg.2.2.2 i i.isLt
    rw [ord i] at vx
    rw [← Option.some.inj ((List.getElem?_eq_getElem (by rw [hg.2.2.1]; exact i.isLt)).symm.trans hx)] at vx
    exact vx

variable [t : Tape]

def Prepared (g : Array Decic 30#usize) :=
  ∃ v : f5w24_verify.PreparedF5W24,
    f5w24_verify.PreparedF5W24.from_proof alg stmt (Vec.deref paddedVec) ()
      (Array.repeat 30#usize Decic.ZERO) = Result.ok (.Ok v,g) ∧
    v.queries = recorded.queries ∧ v.rho = recorded.rho ∧ v.alpha = recorded.pair ∧
    v.point_alpha = recorded.alpha ∧ v.z = recorded.z ∧ v.kappa = recorded.kappa ∧
    v.state = recorded.state ∧ CanonG v.claim ∧ absG v.claim = evalG claim0

theorem through (g : Array Decic 30#usize) (h : Prepared g)
    (joint : joint_base_g openings9 g proj.circle = .ok (.Ok merged))
    (half : Halves) : ThroughLines recorded := by
  obtain ⟨v,hp,hq,hr,ha,ht,hz,hk,hs,hc,claim⟩ := h
  obtain ⟨l,q,run,eq,cq,vq⟩ := combine half
  obtain ⟨eg,hg,ep⟩ := prepared_geometry
  exact ⟨rho,v,g,hp,hq,hr,ha,ht,hz,hk,hs,hc,geo,proj,merged,l,b4,q,
    eg,hg,ep,joint,run,eq,claim,cq,vq,fold0,fold1⟩

#print axioms combine
#print axioms prepared_geometry
#print axioms through
end
end V2.Prover12.Poly
