import Rank9
import Priv3.Priv.P10.Permutation
noncomputable section
namespace V2.Coupling.R3.Lower7
open Sound ZK3 ZK3.Concrete ZK3.Honest ZK3.StrictRank Concrete.Fibre
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000
attribute [local irreducible] Concrete.W Concrete.L Concrete.coord
variable (p : Points) (σ : Equiv.Perm (Fin 21))

-- There are three 92-row groups and two coordinates per folded row.
def changeJoint (i : Fin 600) : Fin 600 :=
  if h : i.val < 276 then
    ⟨92*(i.val/92) + shift σ 8 (i.val%92),by
      have := rowBound σ 8 (i.val%92) 92 (by decide) (by omega)
      omega⟩
  else ⟨276 + 2*shift σ 64 ((i.val-276)/2) + i.val%2,by
    have := rowBound σ 64 ((i.val-276)/2) 162 (by decide) (by omega)
    omega⟩

theorem entries (i : Fin 600) (j : Fin 3072) :
    jointMatrix (permute p σ) i j = jointMatrix p (changeJoint σ i) j := by
  by_cases h : i.val < 276
  · have lt := rowBound σ 8 (i.val%92) 92 (by decide) (by omega)
    let n := 92*(i.val/92) + shift σ 8 (i.val%92)
    have lt' : n < 276 := by dsimp [n]; omega
    have d : n/92 = i.val/92 := by dsimp [n]; omega
    have r : n%92 = shift σ 8 (i.val%92) := by dsimp [n]; omega
    have a : (changeJoint σ i).val = n := by rw [changeJoint,dite_eq_left h]
    have e : W (permute p σ) (i.val%92) (j.val%1024) = W p (shift σ 8 (i.val%92)) (j.val%1024) :=
      moveW σ p _ _ (by omega)
    simp only [jointMatrix,a,h,lt',ite_true,d,r,e]
  · let k := shift σ 64 ((i.val-276)/2)
    let n := 276+2*k+i.val%2
    have a : (changeJoint σ i).val = n := by rw [changeJoint,dite_eq_right h]
    have lt : ¬n < 276 := by dsimp [n]; omega
    have r : n%2 = i.val%2 := by dsimp [n]; omega
    have d : (n-276)/2 = k := by dsimp [n]; omega
    have e : L (permute p σ) ((i.val-276)/2) (j.val%1024) = L p k (j.val%1024) :=
      moveL σ p _ _
    simp only [jointMatrix,a,ite_eq_right h,ite_eq_right lt,r,d,e]
    rfl

def rows : V F 600 →ₗ[F] V F 600 := LinearMap.pi fun i => LinearMap.proj (changeJoint σ i)

theorem restrict {n : ℕ} (cols : Fin n → Fin 3072) :
    (restrictCols (permute p σ) cols).mulVecLin =
      (rows σ).comp (restrictCols p cols).mulVecLin := by
  apply LinearMap.ext
  intro a
  funext i
  change ((restrictCols (permute p σ) cols).mulVecLin a) i =
    ((restrictCols p cols).mulVecLin a) (changeJoint σ i)
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,restrictCols,entries]

local notation "b" => (Concrete.blocks p)
local notation "b'" => (Concrete.blocks (permute p σ))
theorem jointTransport :
    StrictRank.spareD b' = (StrictRank.spareD b).map (rows σ) ∧ allD b' = (allD b).map (rows σ) ∧
    LinearMap.range (b').random = (LinearMap.range (b).random).map (rows σ) ∧
    LinearMap.range (b').whole = (LinearMap.range (b).whole).map (rows σ) := by
  have spare : (b').spare = (rows σ).comp (b).spare := restrict p σ _
  have sel : (b').selected = (rows σ).comp (b).selected := restrict p σ _
  have act : (b').active = (rows σ).comp (b).active := restrict p σ _
  have first : StrictRank.spareD b' = (StrictRank.spareD b).map (rows σ) := by
    rw [StrictRank.spareD,StrictRank.spareD,spare,← LinearMap.range_comp]
    rfl
  have random : (b').random = (rows σ).comp (b).random := by
    apply LinearMap.ext
    intro x
    simp only [Blocks.random,LinearMap.coprod_apply,spare,sel,LinearMap.comp_apply,map_add]
  have whole : (b').whole = (rows σ).comp (b).whole := by
    apply LinearMap.ext
    intro x
    simp only [Blocks.whole,LinearMap.coprod_apply,random,act,LinearMap.comp_apply,map_add]
  refine ⟨first,?_,?_,?_⟩
  · rw [allD,allD,first,sel,Submodule.map_sup,LinearMap.range_comp]
  · rw [random,LinearMap.range_comp]
  · rw [whole,LinearMap.range_comp]

theorem ranksJoint (A : Blocks F → Submodule F (V F 600))
    (comm : ∀ q τ, A (Concrete.blocks (permute q τ)) =
      (A (Concrete.blocks q)).map (rows τ)) :
    Module.finrank F (A b') = Module.finrank F (A b) := by
  have le (q τ) : Module.finrank F (A (Concrete.blocks (permute q τ))) ≤
      Module.finrank F (A (Concrete.blocks q)) := by
    rw [comm]; exact Submodule.finrank_map_le _ _
  have undo : permute (permute p σ) σ.symm = p := by
    simp [permute,Function.comp_def]
  have rev := le (permute p σ) σ.symm
  rw [undo] at rev
  exact le_antisymm (le _ _) rev

theorem jointInvariant : StrictRank.four b' ↔ StrictRank.four b := by
  have s := ranksJoint p σ StrictRank.spareD fun q τ => (jointTransport q τ).1
  have a := ranksJoint p σ allD fun q τ => (jointTransport q τ).2.1
  have r := ranksJoint p σ (fun z => LinearMap.range z.random) fun q τ => (jointTransport q τ).2.2.1
  have t := ranksJoint p σ (fun z => LinearMap.range z.whole) fun q τ => (jointTransport q τ).2.2.2
  rw [StrictRank.four,StrictRank.four,s,a,r,t]

#print axioms entries
#print axioms restrict
#print axioms jointTransport
#print axioms ranksJoint
#print axioms jointInvariant
end V2.Coupling.R3.Lower7
