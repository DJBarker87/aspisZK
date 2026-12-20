import P6.Minors
import P6.Noise
import P6.Joint
import P6.Trial

noncomputable section
namespace V2.ZK.Concrete
open Sound Sound.IOP LinearMap Module Honest
open scoped Classical V2.Sound.Concrete
variable (p : Points)

def full : Witness M →ₗ[M] Base M :=
  LinearMap.pi fun c => LinearMap.pi fun i : Fin 119 =>
    (LinearMap.proj c).comp (observe fun j => baseEntry p i j)

def balance : V F 600 →ₗ[F] V F 3 :=
  LinearMap.pi fun i : Fin 3 => LinearMap.proj (⟨92*i.val,by omega⟩ : Fin 600)

def attempt (circle : Option (Fin 3 ↪ Outside Record.excluded)) (scan : Option Sample) :
    Trial.Attempt := ⟨circle,scan,full p,freeMap,blocks p,balance⟩

attribute [local irreducible] column freeMap baseEntry

theorem commonColumn (c : Fin 27) (k : Fin 221) :
    Pi.single c ((traceMatrix p).col k) ∈ range ((full p).comp freeMap) := by
  obtain ⟨x,hc,hk⟩ := freeCommon c k
  refine ⟨Pi.single (source x) 1,?_⟩
  rw [comp_apply,basisFree,dir,hc,hk]
  funext d i
  simp only [full,pi_apply,comp_apply,proj_apply,map_sub,observed,hk]
  by_cases he : d = c
  · subst d
    rw [Pi.single_eq_same,if_pos rfl]
    change _ = baseEntry p i (column common k) -
      (if inactive (column common k) then baseEntry p i 1023 else 0)
    split <;> simp [observed]
  · rw [Pi.single_eq_of_ne he,if_neg he]
    split <;> simp [observed,he]

theorem commonRange (x : Fin 27 → V M 221) :
    (fun c => (traceMatrix p).mulVecLin (x c)) ∈ range ((full p).comp freeMap) := by
  let R := range ((full p).comp freeMap)
  have h (c) : (∑ k : Fin 221, x c k • Pi.single c ((traceMatrix p).col k)) ∈ R :=
    R.sum_mem fun k _ => R.smul_mem _ (commonColumn p c k)
  have all := R.sum_mem (t := Finset.univ) (fun c _ => h c)
  convert all using 1
  funext d i
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec,dotProduct]
  rw [Finset.sum_eq_single d]
  · simp [mul_comm]
  · intro c _ ne
    simp [Ne.symm ne]
  · simp

theorem tracePass (rank : (traceMatrix p).rank = 119) :
    range ((full p).comp freeMap) = range (full p) := by
  have onto : Function.Surjective (traceMatrix p).mulVecLin := by
    rw [← range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    change (traceMatrix p).rank = _
    simp [rank]
  refine le_antisymm (range_comp_le_range _ _) ?_
  intro y _
  choose x hx using fun i => onto (y i)
  simpa only [hx] using commonRange p x

attribute [local irreducible] full blocks
theorem traceDim (h : (traceMatrix p).rank = 119) :
    finrank M (range ((full p).comp freeMap)) = finrank M (range (full p)) := by
  rw [tracePass p h]
#print axioms traceDim
theorem publish {c : Option (Fin 3 ↪ Outside Record.excluded)} {s : Option Sample} (hc : c ≠ none) (hs : s ≠ none)
    (rank : (traceMatrix p).rank = 119)
    (lo : 509 ≤ finrank F (range (blocks p).spare))
    (hi : (jointMatrix p).rank ≤ 510) : (attempt p c s).ready := by
  refine ⟨hc,hs,?_,joint_pass p lo hi⟩
  exact traceDim p rank

#print axioms commonColumn
#print axioms commonRange
#print axioms tracePass
#print axioms publish
end V2.ZK.Concrete
