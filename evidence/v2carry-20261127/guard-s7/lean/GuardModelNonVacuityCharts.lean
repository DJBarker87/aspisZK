import GuardModelLinePolynomial
import GuardModelScheduledBasis
import GuardModelNonVacuityPublic

/-! The actual two interpolation chart certificates at the issued candidate,
obtained from polynomial degree and scalar-node separation. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.EndLink
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] candidateIssued candidateTemplate

theorem scheduled_lineBasis {F : Type*} [Field F] {n : Nat}
    (h2 : (2:F)≠0) (x : Fin n → F) (hx : Function.Injective x) :
    scheduledChart (fun d j => lineBasis d.val (x j)) := by
  have h := scheduled_of_polynomial_degrees x hx (fun d => linePolynomial d.val)
    (fun d => linePolynomial_degree h2 d.val)
  simpa only [linePolynomial_eval] using h

theorem candidate_scalar_read (n : Nat) :
    limb (candidateIssued.node n).re 0 = candidateLineNode n := by
  rw [candidate_NodeEmbedding]
  rfl

theorem candidate_interpolation0 (d q : Fin 22) :
    interpolation candidateIssued 0 d.val q = lineBasis d.val (candidateLX q) := by
  simp only [interpolation,ite_true,candidate_queries,candidate_scalar_read,candidate_node_query]

theorem candidate_interpolation1 (d q : Fin 22) :
    interpolation candidateIssued 1 d.val q = lineBasis d.val (candidateCheb2 q) := by
  simp only [interpolation,show (1:Fin 2)≠0 by decide,ite_false,candidate_queries,
    show 4*q.val/4=q.val by omega,candidate_scalar_read,candidate_node_query]
  rw [lineBasis_four_mul]
  rcases candidate_scalar_geometry q with ⟨_,_,_,_,hc1,hc2,_⟩
  rw [←hc1,←hc2]

theorem candidate_chart0 :
    scheduledChart (fun d : Fin 22 => interpolation candidateIssued 0 d.val) := by
  have he : (fun d : Fin 22 => interpolation candidateIssued 0 d.val) =
      (fun d q : Fin 22 => lineBasis d.val (candidateLX q)) :=
    funext (fun d => funext (candidate_interpolation0 d))
  rw [he]
  exact scheduled_lineBasis (by decide) candidateLX candidate_LX_injective

theorem candidate_chart1 :
    scheduledChart (fun d : Fin 22 => interpolation candidateIssued 1 d.val) := by
  have he : (fun d : Fin 22 => interpolation candidateIssued 1 d.val) =
      (fun d q : Fin 22 => lineBasis d.val (candidateCheb2 q)) :=
    funext (fun d => funext (candidate_interpolation1 d))
  rw [he]
  exact scheduled_lineBasis (by decide) candidateCheb2 candidate_Cheb2_injective

theorem candidate_both_charts :
    scheduledChart ((matricesFixed candidateIssued).interpolation 0) ∧
    scheduledChart ((matricesFixed candidateIssued).interpolation 1) := by
  rw [fixed_matrix_interpolation,fixed_matrix_interpolation]
  exact ⟨candidate_chart0,candidate_chart1⟩

#print axioms scheduled_lineBasis
#print axioms candidate_both_charts
end PTOP.GuardModel
