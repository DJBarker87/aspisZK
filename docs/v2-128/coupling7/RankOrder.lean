import Lower7
import Replay7

noncomputable section
namespace V2.Coupling.R3.Lower7
open Sound Sound.IOP Payment ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

def changeRows (σ : Equiv.Perm (Fin 21)) (i : Fin 119) : Fin 119 :=
  if i.val < 35 then i else
    ⟨35 + 4 * (σ ⟨(i.val-35)/4,by omega⟩).val + (i.val-35)%4,by omega⟩

theorem cancelRows (σ : Equiv.Perm (Fin 21)) (i : Fin 119) :
    changeRows σ.symm (changeRows σ i) = i := by
  by_cases small : i.val < 35
  · simp only [changeRows,small,ite_true]
  let k : Fin 21 := ⟨(i.val-35)/4,by omega⟩
  let j := changeRows σ i
  have val : j.val = 35 + 4 * (σ k).val + (i.val-35)%4 := by
    simp only [j,changeRows,small,ite_false,k]
  have eq : (⟨(j.val-35)/4,by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
  change changeRows σ.symm j = _
  rw [changeRows,ite_eq_right (show ¬j.val < 35 by omega)]
  apply Fin.ext
  dsimp only
  rw [eq,Equiv.symm_apply_apply]
  change 35+4*((i.val-35)/4)+(j.val-35)%4 = i.val
  omega

def reorder (σ : Equiv.Perm (Fin 21)) : Obs ≃ₗ[M] Obs where
  toFun x := x ∘ changeRows σ
  invFun x := x ∘ changeRows σ.symm
  left_inv x := by funext j; exact congrArg x (cancelRows σ.symm j)
  right_inv x := by funext j; exact congrArg x (cancelRows σ j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (p : Points) (σ : Equiv.Perm (Fin 21))
def permute := {p with node := p.node ∘ σ}

theorem rawOrder (r : ℕ) :
    raw (permute p σ) r = reorder σ (raw p r) := by
  funext i
  change baseEntry _ i.val r = baseEntry _ (changeRows σ i).val r
  by_cases small : i.val < 35
  · rw [baseEntry,ite_eq_left small,changeRows,ite_eq_left small,baseEntry,ite_eq_left small]
    rfl
  let k : Fin 21 := ⟨(i.val-35)/4,by omega⟩
  let j := changeRows σ i
  have val : j.val = 35 + 4 * (σ k).val + (i.val-35)%4 := by
    simp only [j,changeRows,small,ite_false,k]
  have k1 : (⟨((i.val-35)/4)%21,by omega⟩ : Fin 21) = k := Fin.ext (by simp only [k]; omega)
  have k2 : (⟨((j.val-35)/4)%21,by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
  change baseEntry _ i.val r = baseEntry _ j.val r
  rw [baseEntry,ite_eq_right small,baseEntry,ite_eq_right (show ¬j.val < 35 by omega)]
  rw [Concrete.leaf,Concrete.leaf,k1,k2,show (j.val-35)%4 = (i.val-35)%4 by omega]
  rfl

theorem adjustOrder (r : ℕ) :
    adjust (permute p σ) r = reorder σ (adjust p r) := by
  unfold adjust
  split <;> simp only [rawOrder,map_sub,map_zero]

def vectors (a : Points) (P : ℕ → Prop) (f : Points → ℕ → Obs) :=
  Submodule.span M {x : Obs | ∃ r, P r ∧ x = f a r}

theorem ranks (P : ℕ → Prop) (f : Points → ℕ → Obs)
    (eq : ∀ r, f (permute p σ) r = reorder σ (f p r)) :
    Module.finrank M (vectors (permute p σ) P f) = Module.finrank M (vectors p P f) := by
  have im : {x : Obs | ∃ r, P r ∧ x = f (permute p σ) r} =
      (reorder σ).toLinearMap '' {x : Obs | ∃ r, P r ∧ x = f p r} := by
    ext x
    constructor
    · rintro ⟨r,h,rfl⟩
      exact ⟨_,⟨r,h,rfl⟩,(eq r).symm⟩
    · rintro ⟨_,⟨r,h,rfl⟩,rfl⟩
      exact ⟨r,h,(eq r).symm⟩
  rw [vectors,im,← Submodule.map_span (reorder σ).toLinearMap]
  exact LinearEquiv.finrank_eq ((reorder σ).submoduleMap _).symm

theorem invariant :
    (passes (permute p σ) ↔ passes p) ∧
    Module.finrank M (span (permute p σ)) = Module.finrank M (span p) ∧
    Module.finrank M (vectors (permute p σ) (· < 1024) raw) =
      Module.finrank M (vectors p (· < 1024) raw) := by
  have h : Module.finrank M (span (permute p σ)) = Module.finrank M (span p) :=
    ranks p σ (· < 1023) (fun a r => adjust a (Concrete.row r)) (fun r => adjustOrder p σ _)
  refine ⟨?_,h,ranks p σ _ raw (rawOrder p σ)⟩
  unfold passes
  refine forall_congr' fun c => ?_
  have hc := ranks p σ (fun r => r < 1023 ∧ 27 - width (r/16) (r%16) ≤ c.val)
    (fun a r => adjust a (Concrete.row r)) (fun r => adjustOrder p σ _)
  have each (a : Points) : allowed a c = vectors a
      (fun r => r < 1023 ∧ 27 - width (r/16) (r%16) ≤ c.val)
      (fun b r => adjust b (Concrete.row r)) := by
    unfold allowed vectors
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,and_assoc]
  rw [h,each,each,hc]

#print axioms rawOrder
#print axioms invariant
end V2.Coupling.R3.Lower7
