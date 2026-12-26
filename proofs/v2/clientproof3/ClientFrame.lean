import ClientAppend
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)

def read (a : Table 24#usize) (c r : Nat) : Option U32 :=
  (a.val[c]?).bind fun v => v.val[r]?

def Preserved (base : CTrace) (a : Table 24#usize) :=
  ∀ c r, 912 ≤ r → read a c r = read base.state c r

def Fixed (base t : CTrace) := (Fits t.state ∧ Preserved base t.state) ∧ Fits t.aux

theorem unchanged {a : Table 24#usize} {i j : Usize} {x : U32} {v : Col}
    (hv : Array.index_mut_usize a i = .ok (v,a.set i))
    (c r : Nat) (away : i.val ≠ c ∨ j.val ≠ r) :
    read (a.set i (v.set j x)) c r = read a c r := by
  obtain ⟨w,hw,e⟩ := Interval.returned (by
    unfold Array.index_mut_usize at hv
    exact hv : Std.bind (Array.index_usize a i) (fun z => Result.ok (z,a.set i)) = .ok (v,a.set i))
  have h : w = v := congrArg Prod.fst (Result.ok_injective e)
  subst w
  have l : i.val < a.val.length := by
    by_contra! bad
    simp [Array.index_usize,List.getElem?_eq_none bad] at hw
  have found : a.val[i.val]? = some v := by
    rw [List.getElem?_eq_getElem l]
    exact congrArg some (Result.ok_injective
      ((Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem l)).symm.trans hw))
  unfold read
  rw [Array.set_val_eq,List.getElem?_set]
  by_cases eq : i.val = c
  · subst c
    rw [found]
    rw [a.property] at l
    change i.val < 24 at l
    simp [l,alloc.vec.Vec.set_val_eq,away.resolve_left (not_not.mpr rfl)]
  simp [eq]

theorem keep {a : Table 24#usize} {i j : Usize} {x : U32} {v : Col} {base : CTrace}
    (hv : Array.index_mut_usize a i = .ok (v,a.set i)) (lt : j.val < 912)
    (h : Preserved base a) : Preserved base (a.set i (v.set j x)) := by
  intro c r hr
  exact (unchanged hv c r (.inr (by omega))).trans (h _ _ hr)

#print axioms keep
end V2.ClientProof.Construction
