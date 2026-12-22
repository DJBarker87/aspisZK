import RankOrder
noncomputable section
namespace V2.Coupling.R3.Lower7
open Sound ZK3 ZK3.Concrete
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 240000
attribute [local irreducible] baseEntry inactive
variable (p : Points)

def headVec (j : Fin 1024) : Fin 35 → M := fun i => baseEntry p i.val j.val
def heads := Submodule.span M (Set.range (headVec p))
abbrev Nodes := Set.range p.node
def dim := Module.finrank M (heads p) + Fintype.card (Nodes p) * 4
def unrestricted := Submodule.span M (Set.range (fun j : Fin 1024 => raw p j.val))

def expand : (heads p × (Nodes p × Fin 4 → M)) →ₗ[M] Obs where
  toFun a i := if hi : i.val < 35 then a.1.val ⟨i.val,hi⟩ else
    let q : Fin 21 := ⟨((i.val-35)/4)%21,by omega⟩
    a.2 (⟨p.node q,q,rfl⟩,⟨(i.val-35)%4,by omega⟩)
  map_add' _ _ := by funext i; simp only [Pi.add_apply]; split <;> rfl
  map_smul' _ _ := by funext i; simp only [Pi.smul_apply]; split <;> rfl

theorem bound : Module.finrank M (unrestricted p) ≤ dim p := by
  have le : unrestricted p ≤ LinearMap.range (expand p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let y : Nodes p × Fin 4 → M := fun q =>
      if j.val%4 = q.2.val then Concrete.line q.1.val (j.val/4) 8 else 0
    refine ⟨(⟨headVec p j,Submodule.subset_span ⟨j,rfl⟩⟩,y),?_⟩
    funext i
    simp only [expand,LinearMap.coe_mk,AddHom.coe_mk,raw]
    split
    · rfl
    next h => rw [baseEntry,ite_eq_right h]; rfl
  refine (Submodule.finrank_mono le).trans ((expand p).finrank_range_le.trans ?_)
  simp only [dim,Module.finrank_prod,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,le_refl]

theorem subset : span p ≤ unrestricted p := by
  have mem (j : Fin 1024) : raw p j.val ∈ unrestricted p := Submodule.subset_span ⟨j,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨r,hr,rfl⟩
  have lt : Concrete.row r < 1024 := by unfold Concrete.row; omega
  apply Submodule.sub_mem _ (mem ⟨_,lt⟩)
  split
  · exact mem 1023
  · exact Submodule.zero_mem _

theorem compressed (h : dim p ≤ Module.finrank M (span p)) :
    span p = unrestricted p ∧ raw p 1023 ∈ span p := by
  have eq := Submodule.eq_of_le_of_finrank_le (subset p) ((bound p).trans h)
  exact ⟨eq,eq.symm ▸ (show raw p 1023 ∈ unrestricted p from Submodule.subset_span
    ⟨(1023 : Fin 1024),rfl⟩)⟩

theorem nodeBound (h : 35 + Fintype.card (Nodes p) * 4 ≤ Module.finrank M (span p)) :
    raw p 1023 ∈ span p := by
  have cap : Module.finrank M (heads p) ≤ 35 := by
    simpa using (heads p).finrank_le
  exact (compressed p ((Nat.add_le_add_right cap _).trans h)).2

-- The obstruction at smaller ranks is a functional recovering the inactive flag.
def indicator := ∃ u : Obs →ₗ[M] M, ∀ j : Fin 1024,
  u (raw p j.val) = if inactive j.val then 1 else 0

theorem criterion : raw p 1023 ∉ span p ↔ indicator p := by
  constructor
  · intro h
    have nz : (span p).mkQ (raw p 1023) ≠ 0 := fun t => h (Submodule.Quotient.mk_eq_zero _ |>.mp t)
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one M nz
    refine ⟨f.comp (span p).mkQ,fun j => ?_⟩
    have e : (span p).mkQ (adjust p j.val) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (every p j)
    rw [adjust,map_sub,sub_eq_zero] at e
    rw [LinearMap.comp_apply,e]
    split
    · exact hf
    · rw [map_zero,map_zero]
  · rintro ⟨u,hu⟩ h
    have one : u (raw p 1023) = 1 := by
      have last : inactive 1023 = true := by unfold inactive; rfl
      exact (hu 1023).trans (ite_eq_left last)
    have le : span p ≤ LinearMap.ker u := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,hr,rfl⟩
      have lt : Concrete.row r < 1024 := by unfold Concrete.row; omega
      have e : u (raw p (Concrete.row r)) = if inactive (Concrete.row r) then 1 else 0 :=
        hu ⟨_,lt⟩
      apply LinearMap.mem_ker.mpr
      rw [adjust,map_sub,e]
      split <;> simp only [one,map_zero,sub_self]
    exact one_ne_zero (one.symm.trans (LinearMap.mem_ker.mp (le h)))

#print axioms bound
#print axioms compressed
#print axioms nodeBound
#print axioms criterion
end V2.Coupling.R3.Lower7
