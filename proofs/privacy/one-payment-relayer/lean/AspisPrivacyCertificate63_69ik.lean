import AspisPrivacyCertificate63_69ii
import AspisPrivacyCertificate63_69ij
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
/-- The nonleaf designated operand is an original bounded forest point. -/
def forestPredecessor69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) (nonleaf_added : p.level ≠ 0) :
    ForestPoint36s H s store domain := by
  have positive_added : 0 < p.level := Nat.pos_of_ne_zero nonleaf_added
  have height_added : p.level-1 < 18 := by have bound_added := p.levelBound; omega
  have level_added : p.level-1+1 = p.level := by omega
  exact ⟨p.source,p.level-1,by omega,2*p.index,
    (child_bounds35 18 (p.level-1) p.index height_added (by rw [level_added]; exact p.indexBound)).1⟩

theorem forest_predecessor_point69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) (nonleaf_added : p.level ≠ 0) :
    forestPointAddress36s (forestPredecessor69 p nonleaf_added) = forestOperandAddress69 p ∧
    forestPointSite36s (forestPredecessor69 p nonleaf_added) = forestOperandSite69 p := by
  simp only [forestPredecessor69,forestPointAddress36s,forestOperandAddress69,forestPointSite36s,
    forestOperandSite69,if_neg nonleaf_added]
  constructor <;> trivial

/-- Nonleaf forest windows have EXACTLY their original predecessor site
at the actual producer coordinate. The actual source read, hash and answer
are supplied internally; the only added local class is nonleaf. -/
theorem native_nonleaf_forest_window_iff_site69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (nonleaf_added : p.level ≠ 0)
    (i : Fin 28423216) (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length (forestPointAddress36s p)) ↔
      callSite36s e.1.1 = forestOperandSite69 p := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let q := forestPredecessor69 p nonleaf_added
  have qp_added := forest_predecessor_point69 p nonleaf_added
  have safe_added := good_source_safe65 s0 store publish0 Dc67 x u good_added
  constructor
  · intro window_added
    have address_added := (native_forest_window_producer_address69 s0 store publish0 x u guard_added good_added
      p i e read_added producer_added).mp window_added
    exact (native_forest_read_site69 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added safe_added q e
      (List.mem_of_getElem? read_added) (address_added.trans qp_added.1.symm)).trans qp_added.2
  · intro site_added
    obtain ⟨j,a,index_added,address_added,_,_⟩ := native_whole_producer_address69 s0 store x u
      guard_added (forestOperandAddress69 p) (forest_operand_domain69 p)
    have source_site_added := (native_forest_read_site69 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added safe_added q a
      (List.mem_of_getElem? index_added) (address_added.trans qp_added.1.symm)).trans qp_added.2
    have nonbinding_added : (callSite36s e.1.1).2 ≠ .poolBinding := by
      rw [site_added,← qp_added.2]
      simp only [forestPointSite36s,treeSite33]
      split_ifs <;> exact Site33.noConfusion
    have values_added := native_nonbinding_site_value69 s0 store x u guard_added precheck_added c2width_added
      e a (List.mem_of_getElem? read_added) (List.mem_of_getElem? index_added)
      (site_added.trans source_site_added.symm) nonbinding_added
    have hash_added := eval_value63 (nativeLabelHash36s H) (guarded33 s store) a
      (List.mem_of_getElem? index_added)
    change H a.1.2 = a.2 at hash_added
    rw [address_added] at hash_added
    exact singleton_window_member69 _ _ _
      (by simpa only [s,(withCoins_public50 s0 (jointCoins62 u)).1] using
        (forest_window_predecessor69 H s store _ guard_added p).1)
      ((native_producer_value69 s0 store x u i _ e producer_added read_added).symm.trans
        (values_added.trans hash_added.symm))
#print axioms forest_predecessor_point69
#print axioms native_nonleaf_forest_window_iff_site69
end PTOP.AspisPrivacyCertificate62
