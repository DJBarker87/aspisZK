import AspisSemanticHighRanges
import AspisSemanticPathKernel
import AspisSemanticPackedWindow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Complete emitted path consumer, with its exact high/low selector and slot 32. -/
theorem add_path_refines (contract : AspisContracts.TrustedStd.rangeClone)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_path_lanes packed o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) + packedWindow
        (R0P.pathLanes (highSum s 57 6 *
          (((absQM31 (arrayAt s.low ⟨1,by scalar_tac⟩)+absQM31 (arrayAt s.low ⟨5,by scalar_tac⟩))+
            absQM31 (arrayAt s.low ⟨9,by scalar_tac⟩))+absQM31 (arrayAt s.low ⟨13,by scalar_tac⟩)))
          ⟨fun k => absQM31 (arrayAt o.z k),fun k => absQM31 (arrayAt o.succ_z k),
            fun k => absQM31 (arrayAt o.xor12_z k)⟩) 32 j.val) := by
  obtain ⟨high,hh,cc,eh⟩ := sum_high_one_refines contract s 57#usize 63#usize (by scalar_tac) ch
  obtain ⟨a,ha,ca,ea⟩ := qm31_add_refines (arrayAt s.low ⟨1,by scalar_tac⟩)
    (arrayAt s.low ⟨5,by scalar_tac⟩) (cl _) (cl _)
  obtain ⟨b,hb,cb,eb⟩ := qm31_add_refines a (arrayAt s.low ⟨9,by scalar_tac⟩) ca (cl _)
  obtain ⟨c,hc,cd,ec⟩ := qm31_add_refines b (arrayAt s.low ⟨13,by scalar_tac⟩) cb (cl _)
  obtain ⟨selector,hs,cs,es⟩ := qm31_mul_refines high c cc cd
  obtain ⟨lanes,hl,clanes,el⟩ := path_factored_refines selector o cs cz cu
  obtain ⟨out,ho,co,eo⟩ := add_preweighted_refines lanes packed 32#usize
    (by scalar_tac) (by scalar_tac) clanes cp
  refine ⟨out,?_,co,?_⟩
  · have ix1 := array_index_at s.low 1#usize (by scalar_tac)
    have ix5 := array_index_at s.low 5#usize (by scalar_tac)
    have ix9 := array_index_at s.low 9#usize (by scalar_tac)
    have ix13 := array_index_at s.low 13#usize (by scalar_tac)
    simp only [show (1#usize).val=1 from by scalar_tac] at ix1
    simp only [show (5#usize).val=5 from by scalar_tac] at ix5
    simp only [show (9#usize).val=9 from by scalar_tac] at ix9
    simp only [show (13#usize).val=13 from by scalar_tac] at ix13
    simp only [add_path_lanes,lift,hh,ix1,ix5,ix9,ix13,ha,hb,hc,hs,hl,ho,bind_ok]
  · intro j
    rw [eo,preweighted_group_window]
    have el' : List.ofFn (fun j : Fin (17#usize).val => absQM31 (arrayAt lanes j)) = _ := el
    rw [el',es,eh,ec,eb,ea]
    simp only [show (32#usize).val=32 from by scalar_tac,
      show (57#usize).val=57 from by scalar_tac,show (63#usize).val=63 from by scalar_tac,Nat.reduceSub]

#print axioms add_path_refines
end AspisRefine.Semantic
