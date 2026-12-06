import AspisPrivacyCertificate63_69ih
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- A designated forest operand attaches to its OWN actual producer
coordinate. Original Good supplies uniqueness; the forest supplies its
domain. No label, answer, exposure or two-run equality is assumed. -/
theorem native_forest_window_producer_address69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (i : Fin 28427056) (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length (forestPointAddress36s p)) ↔
      e.1.2 = forestOperandAddress69 p := by
  have window_added := (forest_window_predecessor69 (nativeHash68 s0 store x u)
    (withCoins50 s0 (jointCoins62 u)) store _ guard_added p).1
  rw [(withCoins_public50 s0 (jointCoins62 u)).1] at window_added
  constructor
  · intro member_added
    rw [window_added,List.mem_singleton] at member_added
    obtain ⟨j,a,index_added,address_added,operand_producer_added,_⟩ :=
      native_whole_producer_address69 s0 store x u guard_added (forestOperandAddress69 p)
        (forest_operand_domain69 p)
    rw [← member_added] at operand_producer_added
    have same_added : i = j := source_producer_unique65 (withCoins50 s0 (jointCoins62 u)) store
      (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
      (good_source_safe65 s0 store publish0 Dc67 x u good_added) _ i j producer_added operand_producer_added
    subst j
    have same_read_added : e = a := Option.some.inj (read_added.symm.trans index_added)
    rw [same_read_added]
    exact address_added
  · intro address_added
    have value_added := native_producer_hash69 s0 store x u i (u (.inl i)) e producer_added read_added
    rw [address_added] at value_added
    rw [window_added,List.mem_singleton]
    exact value_added.symm
#print axioms native_forest_window_producer_address69
end PTOP.AspisPrivacyCertificate62
