import GuardModelBindingProbe
import GuardModelValueTransport
import GuardModelReducedSources
import GuardModelRoundSource
import GuardModelWideRankCore

/-! Exact projection-level guard/source bindings. The matrix record is
projected before each existing source theorem is used, avoiding reduction of
unrelated record fields. No algebraic premise is added. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyBalancedSource
open PTOP.GuardSufficiencyS2
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

def guardTailDirection0 {Ch : Type} (c : Public Ch) (ch : Fin 3) (d : Fin 234) : Source WideE :=
  reducedSource0 c ch ⟨22+d.val,by omega⟩

def guardTailDirection1 {Ch : Type} (c : Public Ch) (ch : Fin 3) (d : Fin 42) : Source WideE :=
  reducedSource1 c ch ⟨22+d.val,by omega⟩

theorem fixed_guard_tail0_suffix {Ch : Type} (c : Public Ch) (ch : Fin 3) (d : Fin 234) :
    PTOP.GuardSufficiencyTail.suffix ((matricesFixed c).tails0 ch d) = 0 := by
  rw [fixed_matrix_tail0]
  exact fixed_reduced0_suffix c ch (22+d.val) (by omega)

theorem fixed_guard_eval0 {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (NodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (Geometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (d : Fin 22) :
    Eval0 (physicalRow 0) c (interpolationDirection0 d) =
      fun q => algebraMap M31 WideE ((matricesFixed c).interpolation 0 d q) := by
  rw [fixed_matrix_interpolation]
  exact fixed_eval0_entries c lineNode NodeEmbedding Geometry d

theorem fixed_guard_eval1 {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (NodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (Geometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (d : Fin 22) :
    Eval1 c (interpolationDirection1 d) =
      fun q => algebraMap M31 WideE ((matricesFixed c).interpolation 1 d q) := by
  rw [fixed_matrix_interpolation]
  exact fixed_eval1_entries c lineNode NodeEmbedding Geometry d

def fixed_guard_tail0_prefix {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (NodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (Geometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (passed : guard4Fixed c)
    (ch : Fin 3) (d : Fin 234) :=
  identified_value (modelPrefix c)
    (fixed_reduced0_prefix_zero c lineNode NodeEmbedding Geometry passed ch ⟨22+d.val,by omega⟩)
    (guardTailDirection0 c ch d) (0 : Output WideE)
    (by
      simp only [guardTailDirection0,reducedSource0]
      rw [← model_interpolation_inverse_expression c 0]) (by rfl)

def fixed_guard_tail1_prefix {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (NodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (Geometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (passed : guard4Fixed c)
    (ch : Fin 3) (d : Fin 42) :=
  identified_value (modelPrefix c)
    (fixed_reduced1_prefix_zero c lineNode NodeEmbedding Geometry passed ch ⟨22+d.val,by omega⟩)
    (guardTailDirection1 c ch d) (0 : Output WideE)
    (by
      simp only [guardTailDirection1,reducedSource1]
      rw [← model_interpolation_inverse_expression c 1]) (by rfl)

theorem fixed_guard_tail0_entry {Ch : Type} (c : Public Ch)
    (PivotExcluded : physicalRow 0 ∉ c.inactive)
    (Embedding : c.embedding = algebraMap QM31 WideE) (ch : Fin 3) (d : Fin 234) :
    Tail (physicalRow 0) c (guardTailDirection0 c ch d) = (matricesFixed c).tails0 ch d := by
  rw [fixed_matrix_tail0]
  exact fixed_reduced0_tail c PivotExcluded Embedding ch ⟨22+d.val,by omega⟩

def fixed_guard_tail1_entry {Ch : Type} (c : Public Ch)
    (PivotExcluded : physicalRow 0 ∉ c.inactive)
    (Embedding : c.embedding = algebraMap QM31 WideE) (ch : Fin 3) (d : Fin 42) :=
  identified_value (Tail (physicalRow 0) c)
    (fixed_reduced1_tail c PivotExcluded Embedding ch ⟨22+d.val,by omega⟩)
    (guardTailDirection1 c ch d) ((matricesFixed c).tails1 ch d)
    (by simp only [guardTailDirection1]) (by simp only [matricesFixed,matrices])

#print axioms fixed_guard_tail0_suffix
#print axioms fixed_guard_eval0
#print axioms fixed_guard_eval1
#print axioms fixed_guard_tail0_prefix
#print axioms fixed_guard_tail1_prefix
#print axioms fixed_guard_tail0_entry
#print axioms fixed_guard_tail1_entry
end PTOP.GuardModel
