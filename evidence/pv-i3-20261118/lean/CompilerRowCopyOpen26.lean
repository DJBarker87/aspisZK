import CompilerRowCopyRegistry26
import CompilerRowCopyFrameFree26
import CompilerRowColumnsAgree24
import CompilerRowValueOpenSummand23
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The compiler's semantic (merged) c1 bank agrees with the registry bank view `bankWord9` on EVERY row
(`semantic_cell_eq_bank23` covered rows 864..1023 only): rows 544..863 are read from the late bank, the
others from the stable bank, exactly as `registryBankKind` selects. -/
theorem semantic_cell_eq_bank26 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hs : CompilationStorage c) :
    ∀ i, i < 16 → ∀ r, r < 1024 → ((c.semantic_c1.c1[i]!).val[r]!) = bankWord9 c i r := by
  obtain ⟨w,p,pt,st,lt,m,limit,hparts,hi,hloop,hcheck,hmerge,hst,hl,hm⟩ := hs
  intro i hi16 r hr2
  have e1 := columns_read m _ hm i hi16 r hr2
  have e2 := merge_copy_read23 platform st lt m hmerge (i*1024+r) (by omega)
  have e3 := columns_read st _ hst i hi16 r hr2
  have e4 := columns_read lt _ hl i hi16 r hr2
  have hmod : (i*1024+r) % 1024 = r := by omega
  rw [hmod] at e2
  unfold bankWord9 registryBankKind
  by_cases hk : 544 ≤ r ∧ r < 864
  · have hk' : intendedLate r = true := by unfold intendedLate; exact decide_eq_true hk
    rw [if_pos hk] at e2
    rw [hk']
    simp only [↓reduceIte,bankByKind]
    rw [e1,e2,e4]
  · have hk' : intendedLate r = false := by unfold intendedLate; simp; omega
    rw [if_neg hk] at e2
    rw [hk']
    simp only [Bool.false_eq_true,↓reduceIte,bankByKind]
    rw [e1,e2,e3]

#print axioms semantic_cell_eq_bank26
end I2

namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

instance (r c : Nat) : Decidable (CopyUsed26 r c) := by unfold CopyUsed26; infer_instance

def endpointCellsOk26 (e : CopyEndpoint) : Bool :=
  (List.range (patParams25 e.pattern.val).2.1).all fun k =>
    decide (CopyUsed26 e.row.val ((patParams25 e.pattern.val).1 + k))

/-- Every cell that a copy endpoint of the 136 terminal links reads is classified as relation-used
(Poseidon row below the padding start, forest path-aux cell, value or occupancy aux cell). -/
theorem copy_cells_table26 : (List.range 136).all (fun i =>
    endpointCellsOk26 (copyLinks.val.getD i default).producer &&
    endpointCellsOk26 (copyLinks.val.getD i default).consumer) = true := by
  decide +kernel

theorem copy_cells_used26 (i : Nat) (hi : i < 136) :
    (∀ k, k < (patParams25 (copyLinks[i]!).producer.pattern.val).2.1 →
      CopyUsed26 (copyLinks[i]!).producer.row.val ((patParams25 (copyLinks[i]!).producer.pattern.val).1 + k)) ∧
    (∀ k, k < (patParams25 (copyLinks[i]!).consumer.pattern.val).2.1 →
      CopyUsed26 (copyLinks[i]!).consumer.row.val ((patParams25 (copyLinks[i]!).consumer.pattern.val).1 + k)) := by
  have tab := copy_cells_table26
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true] at tab
  obtain ⟨t1,t2⟩ := tab i hi
  have hel : copyLinks.val.length = 136 := by
    have := copyLinks.property
    simpa using this
  have hk' : i < copyLinks.val.length := by omega
  have hegt : copyLinks.val[i]? = some (copyLinks.val[i]'hk') := List.getElem?_eq_getElem hk'
  have he : copyLinks[i]! = copyLinks.val[i]'hk' := by
    rw [Array.getElem!_Nat_eq,List.getElem!_eq_getElem?_getD,hegt]
    rfl
  have hg : copyLinks.val.getD i default = copyLinks.val[i]'hk' := by
    rw [List.getD_eq_getElem?_getD,hegt]
    rfl
  rw [hg] at t1 t2
  rw [he]
  unfold endpointCellsOk26 at t1 t2
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at t1 t2
  exact ⟨t1,t2⟩

/-- Masking frame at the used copy cells (generalising `MaskFrame23` from the value cells). -/
def MaskFrameCopy26 (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (c : I1.Compilation) : Prop :=
  (∀ i, i < 16 → (noised.c1[i]!).val.length = 1024) ∧
  ∀ i r, CopyUsed26 r i → (noised.c1[i]!).val[r]! = (c.semantic_c1.c1[i]!).val[r]!

open aspis_prover.state_only_hiding in
theorem mask_frame_copy26 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (noised_c1 noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone c.semantic_c1 = ok noised_c1)
    (hap : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok applied, noised)) :
    MaskFrameCopy26 noised c := by
  obtain ⟨hsame, hrows⟩ := I2.apply_same24 platform noised_c1 noised material applied hap
  have hc1 := I2.clone_trace24 _ _ hcl
  refine ⟨fun i hi => (hsame.1 i).trans (hrows i hi), ?_⟩
  intro i r hu
  have hn : ¬ I2.Elig24 i r := I2.copy_not_elig26 platform i r hu
  rw [hsame.2 i r hn, hc1]

/-- Column/bank agreement at the used copy cells. -/
def CopyColumnsAgree26 (columns : QColumns) (c : I1.Compilation) : Prop :=
  ∀ i r, CopyUsed26 r i → colCell23 columns i r = baseToQ (absM31 (I2.bankWord9 c i r))

theorem columns_agree_copy26 (platform : I1.PlatformWord64) (c : I1.Compilation) (hst : I2.CompilationStorage c)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci) (noised,mask_only)=ok c1)
    (hl : ∀ i, i<26 → (c1[i]!).val.length ≤ 1024)
    (hsem : host_semantic.semantic_columns c1 h1 g d=ok columns)
    (hframe : MaskFrameCopy26 noised c) :
    CopyColumnsAgree26 columns c := by
  intro i r hu
  have hb : i < 16 ∧ r < 1024 := by unfold I2.CopyUsed26 at hu; omega
  obtain ⟨hi,hr2⟩ := hb
  obtain ⟨hlen,hfr⟩ := hframe
  have e1 := semantic_columns_lane23 c1 h1 g d columns hl hsem i (by omega)
  have e2 := c1_from_fn_lanes23 dg ci noised mask_only c1 hfrom i (by omega)
  have e3 := hfr i r hu
  have e4 := I2.semantic_cell_eq_bank26 platform c hst i hi r hr2
  have hr : r<(noised.c1[i]!).val.length := by rw [hlen i hi]; exact hr2
  have hh := map_lift_get23 (noised.c1[i]!).val r hr
  rw [qm31_inhabited_coherent] at hh
  unfold colCell23
  rw [e1,e2,hh,e3,e4]

/-- Opening readback at the used copy cells (item 2): if the opening lane polynomials are the oracle lane
polynomials of `columns` at the statement point 0 (as for the value lanes), and `columns` agree with the
compiler banks at the used copy cells, then each lane `start + k` read by a copy endpoint on row `r0`
evaluates to the trace cell the registry reads. -/
theorem copy_open26 (c : I1.Compilation) (columns : QColumns) (hag : CopyColumnsAgree26 columns c)
    (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i<10 → (point i).eval x = if (r0/2^(9-i))%2=0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i) :
    CopyOpen25 c.trace z x r0 := by
  intro i hi
  have hu := copy_cells_used26 i hi
  have key : ∀ row ps pc, row = r0 → (∀ k, k < pc → CopyUsed26 row (ps + k)) → ∀ k, k < pc →
      (z (ps+k)).eval x = baseToQ (absM31 (cellAt25 c.trace r0 (ps+k))) := by
    intro row ps pc hrow hcells k hk
    have hcu := hcells k hk
    have hlt : ps + k < 16 := by unfold I2.CopyUsed26 at hcu; omega
    rw [hz (ps+k) hlt,claimAt_eval23 columns point x r0 hr0 hp 0 (ps+k) (by omega) (by omega),statementRow23_zero]
    subst hrow
    exact hag (ps+k) row hcu
  constructor
  · intro ps pc pt hpar hrow k hk
    have h1 := hu.1
    rw [hpar] at h1
    exact key _ ps pc hrow h1 k hk
  · intro ps pc pt hpar hrow k hk
    have h2 := hu.2
    rw [hpar] at h2
    exact key _ ps pc hrow h2 k hk

#print axioms copy_cells_used26
#print axioms mask_frame_copy26
#print axioms columns_agree_copy26
#print axioms copy_open26
end I3
