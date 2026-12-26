import d1inst.Blocks

namespace V2.Prover12
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15 V2.ZK3.P15 V2Model
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

-- Refer to the three single-round lemmas underlying blockState_eq_poseidonBlockNat.
open Lean in
run_cmd do
  for n in [`externalNat_matches,`fullNat_matches,`partialNat_matches] do
    let decl := mkPrivateNameCore `model.SpendRelation (`V2Model ++ n)
    unless (← getEnv).contains decl do throwError "missing {decl}"
    modifyEnv fun env => Lean.addAlias env (`V2.Prover12 ++ n) decl

abbrev Words := List ℕ
def value (a : Words) : StateM := fun i => (a.getD i 0 : M)
def Fits (z : Payment.State) (a : Words) := ∀ i < 24, z i = liftState (value a) i

variable {z : Payment.State} {a : Words}

theorem extStep (h : Fits z a) : Fits (external z) (externalNat a) := by
  intro i hi
  rw [ext_congr h i hi, ← externalM_map]
  exact congrArg (algebraMap M F) (externalNat_matches (zL := a)
    (zM := value a) (fun _ _ => rfl) i hi)

theorem fullStep (r : ℕ) (h : Fits z a) : Fits (full r z) (fullNat r a) := by
  intro i hi
  rw [fl_congr r h i hi, ← fullM_map]
  exact congrArg (algebraMap M F) (fullNat_matches r (zL := a)
    (zM := value a) (fun _ _ => rfl) i hi)

theorem innerStep (r : ℕ) (h : Fits z a) :
    Fits (partialRound r z (z 0)) (partialNat r a) := by
  intro i hi
  rw [pr_congr r h (h 0 (by decide)) i hi]
  change partialRound r _ (algebraMap M F (value a 0)) i = _
  rw [← partialRoundM_map]
  exact congrArg (algebraMap M F) (partialNat_matches r (zL := a)
    (zM := value a) (fun _ _ => rfl) i hi)

def absorb (a b : Words) := List.ofFn fun i : Fin 24 =>
  if i.val < 14 then a.getD i.val 0 + b.getD i.val 0 else a.getD i.val 0

theorem startStep {x : Payment.State} {b : Words} (h : Fits z a)
    (hx : ∀ i < 14, x i = liftState (value b) i) :
    Fits (fun i => if i < 14 then z i + x i else z i) (absorb a b) := by
  intro i hi
  have atI : (absorb a b).getD i 0 = if i < 14 then a.getD i 0 + b.getD i 0 else a.getD i 0 := by
    rw [absorb,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left hi]
    rfl
  simp only [liftState,value,atI] at h hx ⊢
  split
  · rw [h _ hi,hx _ ‹_›,Nat.cast_add,map_add]
    rfl
  · exact h _ hi

def four (r : ℕ) (a : Words) :=
  let u := partialNat r a
  let v := partialNat (r+1) u
  let w := partialNat (r+2) v
  (partialNat (r+3) w, [u.getD 0 0,v.getD 0 0,w.getD 0 0])

def transition (l : ℕ) (a b : Words) : Words × Words :=
  if l = 0 then (fullNat 1 (fullNat 0 (externalNat (absorb a b))),[])
  else if l = 1 then (fullNat 3 (fullNat 2 a),[])
  else if l ≤ 5 then four (4*(l-2)) a
  else if l ≤ 8 then
    let r := 16+2*(l-6)
    (partialNat (r+1) (partialNat r a),[])
  else
    let r := 4+2*(l-9)
    (fullNat (r+1) (fullNat r a),[])

def Extra (z : Payment.State) (b : Words) :=
  ∀ i < b.length, z (24+i) = liftState (value b) i

attribute [local irreducible] partialRound partialNat fullNat full

theorem extra_eq {u v w : Words} (hx : Extra z [u.getD 0 0,v.getD 0 0,w.getD 0 0]) :
    z 24 = liftState (value u) 0 ∧ z 25 = liftState (value v) 0 ∧ z 26 = liftState (value w) 0 := by
  exact ⟨hx 0 (by simp),hx 1 (by simp),hx 2 (by simp)⟩

theorem fourStep (r : ℕ) (h : Fits z a) (hx : Extra z (four r a).2) :
    Fits (quad r z).1 (four r a).1 ∧ (∀ i : Fin 4, (quad r z).2 i.val = 0) := by
  simp only [four] at hx ⊢
  obtain ⟨p0,p1,p2⟩ := extra_eq hx
  have hu := innerStep r h
  have e0 : z 24 = partialRound r z (z 0) 0 :=
    p0.trans
      (hu 0 (by decide)).symm
  have hv := innerStep (r+1) hu
  let u := partialRound r z (z 0)
  let v := partialRound (r+1) u (u 0)
  have e1 : z 25 = v 0 :=
    p1.trans
      (hv 0 (by decide)).symm
  have hw := innerStep (r+2) hv
  have e2 : z 26 = partialRound (r+2) v (v 0) 0 :=
    p2.trans
      (hw 0 (by decide)).symm
  unfold v u at e1 e2
  unfold quad
  dsimp only
  rw [e0,e1,e2]
  refine ⟨innerStep (r+3) hw,?_⟩
  intro i
  simp only [sub_self]
  fin_cases i <;> rfl

theorem transition_ok (l : ℕ) {x : Payment.State} {b : Words} (h : Fits z a)
    (hx : ∀ i < 14, x i = liftState (value b) i)
    (aux : Extra z (transition l a b).2) :
    Fits (step l z x).1 (transition l a b).1 ∧ (∀ i : Fin 4, (step l z x).2 i.val = 0) := by
  unfold step
  unfold transition at aux ⊢
  split_ifs at * with h0 h1 h5 h8
  · exact ⟨fullStep 1 (fullStep 0 (extStep (startStep h hx))),fun _ => rfl⟩
  · exact ⟨fullStep 3 (fullStep 2 h),fun _ => rfl⟩
  · exact fourStep _ h aux
  · exact ⟨innerStep _ (innerStep _ h),fun _ => rfl⟩
  · exact ⟨fullStep _ (fullStep _ h),fun _ => rfl⟩

#print axioms transition_ok
end
end V2.Prover12
