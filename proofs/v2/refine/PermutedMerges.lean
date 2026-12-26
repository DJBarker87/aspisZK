import OnlineReports
import PacketChecks
import OnlineRoots

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

variable {u v : Locations} {d f : Fin 21 → Bytes} {r : Digest} {a : Layers}

theorem active_eq (p : Rows) (locs : ∀ j, v j = u (p j)) (n : ℕ) :
    active v n = active u n := by
  ext i
  simp only [active,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,h⟩ => ⟨p j,by rwa [← locs]⟩,
    fun ⟨j,h⟩ => ⟨p.symm j,by rwa [locs,Equiv.apply_symm_apply]⟩⟩

theorem reindex (p : Rows) (locs : ∀ j, v j = u (p j)) (data : ∀ j, f j = d (p j))
    (h : Merge t u d r a) : Merge t v f r a := by
  refine ⟨fun j => by rw [locs]; exact h.range _,fun j => ?_,?_,h.top⟩
  · rw [locs,data]; exact h.leaves _
  · intro n lt i hi
    rw [active_eq p locs] at hi
    exact h.parents n lt i hi

theorem reindex_area (p : Rows) (locs : ∀ j, v j = u (p j)) {x : Bytes} {start cap : ℕ}
    (h : area x start cap (siblings u a)) : area x start cap (siblings v a) := by
  simp only [siblings,active_eq p locs]
  exact h

variable {D : IOP.Geometry M F G} {b : Aeneas.Std.Slice Aeneas.Std.U8}
    {p : AspisV2.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24} {root : Block}
    {lines : Fin 21 → Line₁} {sorted : Rows} {att : Attempt D Q}

structure RowMatch (D : IOP.Geometry M F G) (att : Attempt D Q) (x : Bytes)
    (lines : Fin 21 → Line₁) (perm : Rows) : Prop where
  order : ∀ j, IOP.index D Record.excluded att.w j = lines (perm j)
  data : ∀ j, let i := lines j
    openingsAt x j = (att.leaves.first i,att.leaves.second i,att.leaves.folded i.1)

theorem node_match (merges : OpeningMerges t b p root lines sorted)
    (roots : ScriptRoots att.script (bytes b.val))
    (r₀ : bytes (rootAt p 0).val = slice (bytes b.val) 16 32)
    (r₁ : bytes (rootAt p 1).val = slice (bytes b.val) 73 32)
    (r₂ : bytes root.val = slice (bytes b.val) 10120 32)
    (perm : Rows) (rows : RowMatch D att (bytes b.val) lines perm)
    (geo : hints (bytes b.val) lines) :
    ∃ l m n, Run.Nodes D t att (bytes b.val) perm l m n := by
  obtain ⟨l,m,n,f,g,h,i,j,k⟩ := merges
  let w := perm.trans sorted.symm
  have eq (z) : sorted (w z) = perm z := sorted.apply_symm_apply _
  have ix (z) : loc D att z = (line (lines (sorted (w z)))).val := by
    rw [loc,rows.order,eq]
  have iy (z) : foldedLoc D att z = (lines (sorted (w z))).1.val := by
    rw [foldedLoc,rows.order,eq]
  have a : (att.script .copy 0).root = value (rootAt p 0) :=
    octets_injective (roots.1.trans (r₀.symm.trans (octets_value _).symm))
  have c : (att.script .theta 0).root = value (rootAt p 1) :=
    octets_injective (roots.2.1.trans (r₁.symm.trans (octets_value _).symm))
  have v : (att.script .fold₁ 0).root = value root :=
    octets_injective (roots.2.2.trans (r₂.symm.trans (octets_value _).symm))
  refine ⟨l,m,n,?_,?_,?_,?_,roots,⟨reindex_area w ix i,reindex_area w ix j,reindex_area w iy k⟩,?_⟩
  · intro z; rw [rows.order]; exact rows.data _
  · rw [a]; exact reindex w ix (fun z => by simp only [Function.comp_apply,eq]; rfl) f
  · rw [c]; exact reindex w ix (fun z => by simp only [Function.comp_apply,eq]; rfl) g
  · rw [v]; exact reindex w iy (fun z => by simp only [Function.comp_apply,eq]; rfl) h
  · have same : Run.rowIndex D att perm = lines := by
      funext z; rw [Run.rowIndex,rows.order,Equiv.apply_symm_apply]
    rwa [same]

#print axioms active_eq
#print axioms reindex
#print axioms reindex_area
#print axioms node_match
end
end V2.Refine.OnlineProof
