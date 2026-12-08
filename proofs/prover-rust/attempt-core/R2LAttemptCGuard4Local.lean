import R2LAttemptCGuard4Aggregate

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev LocalBlock := Array (Array aspis_core.field.M31 112#usize) 11#usize
abbrev LocalMatrix := Array LocalBlock 112#usize
abbrev RawRow := Array aspis_core.field.M31 112#usize
abbrev SemanticVec := Array aspis_core.field.QM31 271#usize

local instance : Inhabited aspis_core.field.QM31 :=
  ⟨aspis_core.field.QM31.ZERO⟩

local instance : Inhabited SemanticVec :=
  ⟨Array.repeat 271#usize aspis_core.field.QM31.ZERO⟩

theorem guard4_shifts_spec :
    prover.guard4.SHIFTS = Array.make 16#usize [
      0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32,
      8#u32, 9#u32, 10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32
    ] := by
  unfold prover.guard4.SHIFTS
  rfl

def localReduceAction (m : LocalMatrix) (v : LocalBlock) (p : Usize) : Result LocalBlock := do
  let a ← Array.index_usize v 0#usize
  let x ← Array.index_usize a p
  let b ← core.cmp.PartialEq.ne.trait_default
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x aspis_core.field.M31.ZERO
  if b then do
    let a1 ← Array.index_usize m p
    let a2 ← Array.index_usize a1 0#usize
    let m1 ← Array.index_usize a2 p
    let b1 ← core.cmp.PartialEq.ne.trait_default
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m1 aspis_core.field.M31.ZERO
    if b1 then prover.guard4.local_reduce_pivot v a1 x p
    else ok v
  else ok v

theorem guard4_local_reduce_body_spec (m : LocalMatrix) (end_ : Usize)
    (v : LocalBlock) (p : Usize) :
    prover.guard4.local_reduce_loop.body m end_ v p =
      indexedStep end_.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (localReduceAction m) v p := by
  by_cases entered : p < end_
  · simp only [prover.guard4.local_reduce_loop.body, indexedStep, localReduceAction,
      entered, show p.val < end_.val from entered, ite_true, lift, bind_ok, Std.bind_assoc]
  · simp only [prover.guard4.local_reduce_loop.body, indexedStep,
      entered, show ¬p.val < end_.val from entered, ite_false]

theorem guard4_local_reduce_loop_spec (platform : I1.PlatformWord64)
    (v : LocalBlock) (m : LocalMatrix) (end_ : Usize) (hend : end_.val ≤ 65535) (p : Usize) :
    prover.guard4.local_reduce_loop v m end_ p =
      indexedModel end_.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (localReduceAction m) (end_.val - p.val) v p := by
  unfold prover.guard4.local_reduce_loop
  simp only [guard4_local_reduce_body_spec]
  exact indexed_loop_spec end_.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (localReduceAction m) (indexed_usize_progress platform end_.val hend) v p

theorem guard4_local_reduce_spec (platform : I1.PlatformWord64)
    (v : LocalBlock) (m : LocalMatrix) (end_ : Usize) (hend : end_.val ≤ 65535) :
    prover.guard4.local_reduce v m end_ =
      indexedModel end_.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (localReduceAction m) end_.val v 0#usize := by
  exact guard4_local_reduce_loop_spec platform v m end_ hend 0#usize

def semanticSetAction (at_ : Usize) (words : Array aspis_core.field.M31 4#usize)
    (v : LocalBlock) (h : Usize) : Result LocalBlock := do
  let m := words[h.val]!
  let i := Usize.wrapping_add at_ h
  let i1 ← i / 112#usize
  let i3 ← i % 112#usize
  let (a, index_mut_back) ← Array.index_mut_usize v i1
  let a1 ← Array.update a i3 m
  ok (index_mut_back a1)

theorem guard4_semantic_set_body_spec (at_ : Usize)
    (words : Array aspis_core.field.M31 4#usize) (v : LocalBlock) (h : Usize) :
    prover.guard4.semantic_set_loop.body at_ words v h =
      indexedStep 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (semanticSetAction at_ words) v h := by
  by_cases entered : h < 4#usize
  · simp only [prover.guard4.semantic_set_loop.body, indexedStep, semanticSetAction,
      entered, show h.val < 4 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
    rw [I2.idx_ok29 words h entered, bind_ok]
    congr 1; funext i1
    congr 1; funext i3
    congr 1; funext p
    rcases p with ⟨a, index_mut_back⟩
    dsimp! only
    simp only [Std.bind_assoc]
    congr 1; funext a1
    rw [bind_ok]
  · simp only [prover.guard4.semantic_set_loop.body, indexedStep,
      entered, show ¬h.val < 4 from entered, ite_false]

theorem guard4_semantic_set_loop_spec (platform : I1.PlatformWord64)
    (v : LocalBlock) (at_ : Usize) (words : Array aspis_core.field.M31 4#usize) (h : Usize) :
    prover.guard4.semantic_set_loop v at_ words h =
      indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (semanticSetAction at_ words) (4 - h.val) v h := by
  unfold prover.guard4.semantic_set_loop
  simp only [guard4_semantic_set_body_spec]
  exact indexed_loop_spec 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (semanticSetAction at_ words) (indexed_usize_progress platform 4 (by decide)) v h

theorem guard4_semantic_set_spec (platform : I1.PlatformWord64)
    (v : LocalBlock) (j : Usize) (x : aspis_core.field.QM31) :
    prover.guard4.semantic_set v j x =
      indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (semanticSetAction (Usize.wrapping_add 112#usize (Usize.wrapping_mul 4#usize j))
          (Array.make 4#usize [ x.c0.a, x.c0.b, x.c1.a, x.c1.b ]))
        4 v 0#usize := by
  unfold prover.guard4.semantic_set
  simp only [lift, bind_ok]
  exact guard4_semantic_set_loop_spec platform v _ _ 0#usize

def ownColumnAction (raw : RawTrace) (v : RawRow) (j : Usize) : Result RawRow := do
  let m2 ← aspis_core.field.M31.sub v[j.val]! (raw[0]!)[j.val]!
  ok (v.set j m2)

theorem guard4_own_column_body_spec (raw : RawTrace) (v : RawRow) (j : Usize) :
    prover.guard4.own_column_loop.body raw v j =
      indexedStep 112 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (ownColumnAction raw) v j := by
  by_cases entered : j < 112#usize
  · simp only [prover.guard4.own_column_loop.body, indexedStep, ownColumnAction,
      entered, show j.val < 112 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
    rw [I2.idx_ok29 v j entered, bind_ok,
      I2.idx_ok29 raw 0#usize (by decide), bind_ok]
    simp only [show (0#usize).val = 0 from rfl]
    rw [I2.idx_ok29 raw[0]! j entered, bind_ok]
    congr 1
    funext m2
    rw [guard_update_ok v j m2 entered, bind_ok]
  · simp only [prover.guard4.own_column_loop.body, indexedStep,
      entered, show ¬j.val < 112 from entered, ite_false]

theorem guard4_own_column_loop_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (v : RawRow) (j : Usize) :
    prover.guard4.own_column_loop raw v j =
      indexedModel 112 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (ownColumnAction raw) (112 - j.val) v j := by
  unfold prover.guard4.own_column_loop
  simp only [guard4_own_column_body_spec]
  exact indexed_loop_spec 112 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (ownColumnAction raw) (indexed_usize_progress platform 112 (by decide)) v j

theorem guard4_own_column_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize) (r : Usize) :
    prover.guard4.own_column raw active r = (do
      let v ← Array.index_usize raw r
      let b ← prover.guard4.inactive active r
      if b then
        indexedModel 112 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (ownColumnAction raw) 112 v 0#usize
      else ok v) := by
  unfold prover.guard4.own_column
  congr 1
  funext v
  congr 1
  funext b
  cases b with
  | false => rfl
  | true => exact guard4_own_column_loop_spec platform raw v 0#usize

def compensatedColumnAction (_platform : I1.PlatformWord64)
    (a b : aspis_core.field.QM31) (m g d : SemanticVec)
    (v : LocalBlock) (j : Usize) : Result LocalBlock := do
  let q2 ← aspis_core.field.QM31.mul a g[j.val]!
  let q3 ← aspis_core.field.QM31.sub m[j.val]! q2
  let q5 ← aspis_core.field.QM31.mul b d[j.val]!
  let q6 ← aspis_core.field.QM31.sub q3 q5
  indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (semanticSetAction (Usize.wrapping_add 112#usize (Usize.wrapping_mul 4#usize j))
      (Array.make 4#usize [ q6.c0.a, q6.c0.b, q6.c1.a, q6.c1.b ]))
    4 v 0#usize

theorem guard4_compensated_column_body_spec (platform : I1.PlatformWord64)
    (a b : aspis_core.field.QM31) (m g d : SemanticVec)
    (v : LocalBlock) (j : Usize) :
    prover.guard4.compensated_column_loop.body a b m g d v j =
      indexedStep 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (compensatedColumnAction platform a b m g d) v j := by
  by_cases entered : j < 271#usize
  · simp only [prover.guard4.compensated_column_loop.body, indexedStep,
      compensatedColumnAction, entered, show j.val < 271 from entered, ite_true,
      lift, bind_ok, Std.bind_assoc]
    rw [I2.idx_ok29 m j entered, bind_ok,
      I2.idx_ok29 g j entered, bind_ok]
    congr 1
    funext q2
    congr 1
    funext q3
    rw [I2.idx_ok29 d j entered, bind_ok]
    congr 1
    funext q5
    congr 1
    funext q6
    rw [guard4_semantic_set_spec platform]
  · simp only [prover.guard4.compensated_column_loop.body, indexedStep,
      entered, show ¬j.val < 271 from entered, ite_false]

theorem guard4_compensated_column_loop_spec (platform : I1.PlatformWord64)
    (a b : aspis_core.field.QM31) (m g d : SemanticVec)
    (v : LocalBlock) (j : Usize) :
    prover.guard4.compensated_column_loop a b m g d v j =
      indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (compensatedColumnAction platform a b m g d) (271 - j.val) v j := by
  unfold prover.guard4.compensated_column_loop
  simp only [guard4_compensated_column_body_spec platform]
  exact indexed_loop_spec 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (compensatedColumnAction platform a b m g d)
    (indexed_usize_progress platform 271 (by decide)) v j

theorem guard4_compensated_column_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane row : Usize)
    (a b : aspis_core.field.QM31) (deps : Array SemanticVec 3#usize) :
    prover.guard4.compensated_column raw alpha active lane row a b deps = (do
      let m ← prover.guard4.semantic_with_dependent alpha active lane row deps[0]!
      let g ← prover.guard4.semantic_with_dependent alpha active 27#usize row deps[1]!
      let d ← prover.guard4.semantic_with_dependent alpha active 28#usize row deps[2]!
      let v := Array.repeat 11#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO)
      let a5 ← prover.guard4.own_column raw active row
      indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (compensatedColumnAction platform a b m g d) 271 (v.set 0#usize a5) 0#usize) := by
  unfold prover.guard4.compensated_column
  rw [I2.idx_ok29 deps 0#usize (by decide), bind_ok]
  congr 1
  funext m
  rw [I2.idx_ok29 deps 1#usize (by decide), bind_ok]
  congr 1
  funext g
  rw [I2.idx_ok29 deps 2#usize (by decide), bind_ok]
  congr 1
  funext d
  dsimp only
  congr 1
  funext a5
  rw [guard_update_ok (Array.repeat 11#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO))
    0#usize a5 (by decide), bind_ok]
  exact guard4_compensated_column_loop_spec platform a b m g d _ 0#usize

#print axioms guard4_shifts_spec
#print axioms guard4_local_reduce_body_spec
#print axioms guard4_local_reduce_loop_spec
#print axioms guard4_local_reduce_spec
#print axioms guard4_semantic_set_body_spec
#print axioms guard4_semantic_set_loop_spec
#print axioms guard4_semantic_set_spec
#print axioms guard4_own_column_body_spec
#print axioms guard4_own_column_loop_spec
#print axioms guard4_own_column_spec
#print axioms guard4_compensated_column_body_spec
#print axioms guard4_compensated_column_loop_spec
#print axioms guard4_compensated_column_spec
end PTOP.R2L.C
end
