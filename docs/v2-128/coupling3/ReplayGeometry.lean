import GeneralProjection
import UniversalReplay

namespace V2.Coupling.Replay
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_core.field.quintic aspis_core.field.decic f5w24_one_tx alloc.vec
open aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

variable (buf : Vec U8) (len : buf.val.length = 65372) (O : Bytes → Block)
  (pub : PairForestTerminalStatement24) (r : ReplayIn) (lines : Fin 21 → Line₁)
local notation "alg" => (pureDigest32 O)

structure Remaining : Prop where
  rho : CanonF r.rho
  prepared : ∃ (v : f5w24_verify.PreparedF5W24) (g : Array Decic 30#usize),
    f5w24_verify.PreparedF5W24.from_proof alg pub (Vec.deref buf) ()
        (Array.repeat 30#usize Decic.ZERO) = Result.ok (.Ok v,g) ∧
    v.queries = r.queries ∧ v.rho = r.rho ∧ v.alpha = r.pair ∧ v.point_alpha = r.alpha ∧
    v.z = r.z ∧ v.kappa = r.kappa ∧ v.state = r.state ∧ CanonG v.claim ∧
    (∀ geo proj, Geo.Valid lines geo →
      Geo.CircleProjOK lines (weights r rho) (ProjectedF5.circle proj) 21 →
      Geo.LineProjOK lines (weights r rho) proj.line 21 →
      ∃ merged lhs rhs query,
        joint_base_g (openings9 buf len) g proj.circle = Result.ok (.Ok merged) ∧
        line_sums_and_cubic_g (openings9 buf len) r.queries geo (weights r rho) (Vec.deref proj.line)
          r.pair merged = Result.ok (lhs,rhs,query) ∧
        core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs rhs = Result.ok false) ∧
    ∃ mid rel,
      finish_relation_round_g (round0 buf len) (r.pair.val[0]'(by rw [r.pair.property]; decide)) v.claim =
        Result.ok (.Ok mid) ∧
      finish_relation_round_g (round1 buf len) (r.pair.val[1]'(by rw [r.pair.property]; decide)) mid =
        Result.ok (.Ok rel)

theorem arithmetic (ord : ∀ j, (Exchange.line (lines j)).val =
      (r.queries.val[j.val]'(by rw [r.queries.property]; exact j.isLt)).val)
    (hints : Vec U8) (inv : bytes hints.val = Geo.inverse lines)
    (h : Remaining buf len O pub r lines) :
    ∃ rel query, Arithmetic buf len O pub hints r rel query := by
  obtain ⟨v,g,hp,hq,hr,ha,ht,hz,hk,hs,hc,rest,mid,rel,e0,e1⟩ := h.prepared
  obtain ⟨geo,eg,valid⟩ := Geo.checked lines r.queries ord hints inv
  have hw : ∀ i < 21, ∃ wi, (weights r h.rho).val[i]? = some wi ∧ CanonF wi := by
    intro i hi
    have can := (powers_f_refines 21#usize (by decide) (by decide) r.rho h.rho).choose_spec.2.1
    exact ⟨_,List.getElem?_eq_getElem (by rw [(weights r h.rho).property]; exact hi),can ⟨i,hi⟩⟩
  obtain ⟨proj,ep,circ,line⟩ := Geo.projected_f5_refines lines _ hw geo valid
  obtain ⟨merged,l,rhs,query,ej,eline,ec⟩ := rest geo proj valid circ line
  refine ⟨rel,query,h.rho,v,g,hp,hq,hr,ha,ht,hz,hk,hs,hc,geo,proj,merged,l,rhs,mid,
    eg,⟨valid.2.1,?_,?_⟩,ep,ej,eline,ec,e0,e1⟩
  all_goals
    intro i
    obtain ⟨row,x,_,ex,_,can,value⟩ := valid.2.2 i i.isLt
    rw [List.getElem?_eq_getElem (by rw [valid.2.1]; exact i.isLt)] at ex
    cases Option.some.inj ex
  · exact can
  · rw [ord] at value
    exact value

#print axioms arithmetic
end
end V2.Coupling.Replay
