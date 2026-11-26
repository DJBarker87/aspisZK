import CausalOneTxNodes12c

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

theorem sibling_lookup_defined12c (p : Publication) (t d i : Nat)
    (widths : ∀ o ∈ openings12c p t, o.siblings.length = 18)
    (hd : d < 18) (existsPath : ∃ o ∈ openings12c p t,
      siblingIndex8 (o.position / 2^d) = i) :
    ∃ v, siblingLookup12c p t d i = some v := by
  unfold siblingLookup12c
  generalize openings12c p t = os at widths existsPath ⊢
  induction os with
  | nil => simp at existsPath
  | cons o os ih =>
    by_cases he : siblingIndex8 (o.position / 2^d) = i
    · have hn : d < o.siblings.length := by rw [widths o (by simp)]; exact hd
      simp only [List.findSome?_cons,if_pos he,List.getElem?_eq_getElem hn]
      exact ⟨_,rfl⟩
    · simp only [List.findSome?_cons,if_neg he]
      apply ih
      · intro a ha; exact widths a (by simp [ha])
      · obtain ⟨a,ha,h⟩ := existsPath
        exact ⟨a,(List.mem_cons.mp ha).resolve_left (by intro eq; subst a; contradiction),h⟩

theorem mergedNodes_defined12c (p : Publication) (t : Nat)
    (widths : ∀ o ∈ openings12c p t, o.siblings.length = 18) :
    ∃ vs, mergedNodes12c p t = some vs := by
  have available : ∀ z ∈ mergedPositions12c p t,
      ∃ v, siblingLookup12c p t z.1 z.2 = some v := by
    intro z hz
    obtain ⟨o,ho,hd,he⟩ := merged_nodes_are_siblings12c p t z hz
    exact sibling_lookup_defined12c p t z.1 z.2 widths hd ⟨o,ho,he.symm⟩
  unfold mergedNodes12c
  generalize mergedPositions12c p t = zs at available ⊢
  induction zs with
  | nil => exact ⟨[],rfl⟩
  | cons z zs ih =>
    obtain ⟨v,hv⟩ := available z (by simp)
    obtain ⟨vs,hvs⟩ := ih (fun a ha => available a (by simp [ha]))
    exact ⟨v::vs,by simp [List.mapM_cons,hv,hvs]⟩

theorem mergedNodes_built12c (p : Publication) (t : Nat)
    (node : Nat → Nat → State) (coverage : OpenedSiblingReadback12c p t node) :
    mergedNodes12c p t = some ((mergedPositions12c p t).map fun z => node z.1 z.2) := by
  have all : ∀ z ∈ mergedPositions12c p t,
      siblingLookup12c p t z.1 z.2 = some (node z.1 z.2) :=
    fun z hz => merged_lookup_built12c p t node coverage z hz
  unfold mergedNodes12c
  generalize mergedPositions12c p t = zs at all ⊢
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.mapM_cons,all z (by simp),List.map_cons]
    rw [ih (fun a ha => all a (by simp [ha]))]
    rfl

#print axioms mergedNodes_defined12c
#print axioms mergedNodes_built12c
end PVSim.Causal
end
