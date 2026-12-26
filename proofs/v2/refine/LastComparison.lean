import Stages
import Running
import DecicScalars
import PrepDot
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential


def ProductCheck (p : PreparedF5W24) (msg : Slice U8) (geo : QueryGeometryF5) (w : Weights)
    (qs : DrawArray) (coin : Quintic) (current f a : Decic) (q : Quintic) :=
  ∃ buf digits data view table weights extra combined,
    equality_tables_f5 qs = Result.ok (.Ok (buf,digits)) ∧
    alloc.vec.Vec.as_slice alloc.alloc.Global buf = Result.ok data ∧
    core.array.TryFromSharedArraySlice.try_from 64#usize data = Result.ok view ∧
    core.result.Result.map_err
      (final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError sha)
      view () = Result.ok (.Ok table) ∧
    final_message_at_g msg table = Result.ok f ∧
    f5w24_weights.PointWeightsF5W24.new p.point_alpha p.z = Result.ok (.Ok weights) ∧
    f5w24_weights.PointWeightsF5W24.at_table_g weights p.alpha p.kappa qs table digits = Result.ok a ∧
    query_weight_mle_pairs_f5 geo qs digits w = Result.ok q ∧
    Quintic.mul q coin = Result.ok extra ∧ Decic.add_f a extra = Result.ok combined ∧
    Decic.mul f combined = Result.ok current

theorem last_comparison {p : PreparedF5W24} {msg : Slice U8} {geo : QueryGeometryF5}
    {w : Weights} {qs : DrawArray} {coin : Quintic} {current f a : Decic} {q : Quintic}
    (test : ProductCheck p msg geo w qs coin current f a q)
    (cf : CanonG f) (ca : CanonG a) (cq : CanonF q) (cc : CanonF coin) :
    absG current = absG f * (absG a + algebraMap F G (absF q * absF coin)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ex,ey,ez⟩ := test
  obtain ⟨x,hx,cx,rx⟩ := f_mul q coin cq cc
  rw [ex,Result.ok.injEq] at hx
  subst x
  obtain ⟨y,hy,cy,ry⟩ := add_f a _ ca cx
  rw [ey,Result.ok.injEq] at hy
  subst y
  obtain ⟨z,hz,_,rz⟩ := g_mul f _ cf cy
  rw [ez,Result.ok.injEq] at hz
  subst z
  rw [rz,ry,rx]

#print axioms last_comparison
end
end V2.Refine
