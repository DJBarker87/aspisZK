import F2NightPublicSnapshot

/-! Construct a candidate masked schedule from indexed row recipes.
All attempts retain their operation trace, including a failed attempt. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open Aeneas.Std ProverAspis PTOP.R2L ManySpend.Multi ManySpend.RrFix
open aspis_statement.pool_v1.pair_tree_profile
open AspisR1.PublicByteCodec (Bytes)
open AspisE2E.F2CountExt
open AspisE2E.F2Fac (Plan Matches erase mask typed routed render_mask)
open AspisE2E.WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)

structure SnapshotRecipe where
  okRecipient : Bool
  okChange : Bool
  finishRecipient : SealContext → Option RecipientCipher
  finishChange : SealContext → Option ChangeCipher
  pool : Bytes
  domain : Bytes
  snapshot : PoolV1PairLiveSnapshotV1
  fields : FieldInputs20
  template : I3.Payment32

def SnapshotRecipe.delivery (r : SnapshotRecipe) (F : PState → PState)
    (H : List U8 → DeliveryDigest) (pk nf : Key) :=
  buildTypedDelivery20 F H r.okRecipient r.okChange r.finishRecipient r.finishChange
    r.pool r.domain r.snapshot.next_pair_index.val pk nf r.fields r.template

def SnapshotRecipe.build (r : SnapshotRecipe) (F : PState → PState)
    (H : List U8 → DeliveryDigest) (pk nf : Key) :=
  buildSnapshotPublic20 F H r.okRecipient r.okChange r.finishRecipient r.finishChange
    r.pool r.domain r.snapshot pk nf r.fields r.template

inductive ScheduleRecipe where
  | selected (saltIndex : Nat) (r : SnapshotRecipe)
  | other (pk nf : Key) (r : SnapshotRecipe)

def ScheduleRecipe.index : ScheduleRecipe → Option Nat
  | .selected i _ => some i
  | .other _ _ _ => none

abbrev RowAttempt := List DeliveryOperation × Option (TypedPublic × Option Nat)

def ScheduleRecipe.build (r : ScheduleRecipe) (F : PState → PState)
    (H : List U8 → DeliveryDigest) (pk : Key) : RowAttempt :=
  match r with
  | .selected i recipe =>
    let z := recipe.build F H pk 0
    (z.1, z.2.map fun p => (p, some i))
  | .other otherPK nf recipe =>
    let z := recipe.build F H otherPK nf
    (z.1, z.2.map fun p => (p, none))

def assemblePlan {n : Nat} (hn : 0 < n) (rows : Fin n → RowAttempt) : Option Plan := by
  classical
  exact if h : ∀ i, (rows i).2.isSome then
    some ⟨n, hn, fun i => (rows i).2.get (h i)⟩
  else none

def runSchedule {n : Nat} (hn : 0 < n) (rows : Fin n → ScheduleRecipe)
    (F : PState → PState) (H : List U8 → DeliveryDigest) (pk : Key) :
    List DeliveryOperation × Option Plan :=
  let attempts := fun i => (rows i).build F H pk
  ((List.ofFn fun i => (attempts i).1).flatten, assemblePlan hn attempts)

theorem runSchedule_failure {n : Nat} (hn : 0 < n) (rows : Fin n → ScheduleRecipe)
    (F : PState → PState) (H : List U8 → DeliveryDigest) (pk : Key) (i : Fin n)
    (hi : ((rows i).build F H pk).2 = none) :
    runSchedule hn rows F H pk =
      ((List.ofFn fun j => ((rows j).build F H pk).1).flatten, none) := by
  have hf : ¬ ∀ j, ((rows j).build F H pk).2.isSome := by
    intro hall
    have h := hall i
    rw [hi] at h
    exact Bool.noConfusion h
  simp [runSchedule, assemblePlan, hf]

/-- Conditions checked against each compiler entry and the chosen salt
occurrence. The executable recipe does not take the compiled row. -/
def RecipeAgrees (H : List U8 → DeliveryDigest) (pk nk : Key) (salts : List Key)
    (c : CompiledPayment) : ScheduleRecipe → Prop
  | .selected i r =>
      salts[i]? = some r.fields.inputSalt ∧
      (r.delivery poseidonPermutation H pk (nullifierHash nk r.fields.inputSalt)).2 =
        some c.payment ∧ CompileReturnAt c.payment r.snapshot c.compiled
  | .other otherPK nf r =>
      (r.delivery poseidonPermutation H otherPK nf).2 = some c.payment ∧
        CompileReturnAt c.payment r.snapshot c.compiled

theorem recipe_build (H : List U8 → DeliveryDigest) (pk nk : Key) (salts : List Key)
    (r : ScheduleRecipe) (c : CompiledPayment) (h : RecipeAgrees H pk nk salts c r) :
    (r.build poseidonPermutation H pk).2 = some (erase (typed c) r.index, r.index) ∧
    Matches salts nk (typed c) r.index := by
  cases r with
  | selected i r =>
    obtain ⟨hs, hp, hc⟩ := h
    obtain ⟨he, hm, _, _⟩ := buildSnapshotPublic20_selected H r.okRecipient r.okChange
      r.finishRecipient r.finishChange r.pool r.domain r.snapshot pk nk r.fields r.template
      c.payment c.compiled salts i hs hp hc
    change (r.build poseidonPermutation H pk 0).2 = some (erase (typed c) (some i)) at he
    exact ⟨by simp only [ScheduleRecipe.build, ScheduleRecipe.index, he, Option.map_some], hm⟩
  | other otherPK nf r =>
    obtain ⟨hp, hc⟩ := h
    have he := buildSnapshotPublic20_compiler H r.okRecipient r.okChange r.finishRecipient
      r.finishChange r.pool r.domain r.snapshot otherPK nf r.fields r.template
      c.payment c.compiled hp hc
    change (r.build poseidonPermutation H otherPK nf).2 = some (typed c) at he
    exact ⟨by simp only [ScheduleRecipe.build, ScheduleRecipe.index, he, Option.map_some, erase],
      trivial⟩

theorem runSchedule_mask (cs : List CompiledPayment) (hn : 0 < cs.length)
    (rows : Fin cs.length → ScheduleRecipe) (H : List U8 → DeliveryDigest)
    (pk nk : Key) (salts : List Key)
    (h : ∀ i : Fin cs.length, RecipeAgrees H pk nk salts cs[i] (rows i)) :
    (runSchedule hn rows poseidonPermutation H pk).2 =
      some (mask cs hn (fun i => (rows i).index)) ∧
    ∀ i : Fin cs.length, Matches salts nk (typed cs[i]) (rows i).index := by
  classical
  have hr (i : Fin cs.length) := recipe_build H pk nk salts (rows i) cs[i] (h i)
  refine ⟨?_, fun i => (hr i).2⟩
  have hall (i : Fin cs.length) : ((rows i).build poseidonPermutation H pk).2.isSome := by
    rw [(hr i).1]
    rfl
  simp only [runSchedule, assemblePlan, dite_eq_left hall, Option.some.injEq, mask]
  congr 1
  funext i
  exact Option.get_of_eq_some (hall i) (hr i).1

theorem runSchedule_render (cs : List CompiledPayment) (hn : 0 < cs.length)
    (rows : Fin cs.length → ScheduleRecipe) (H : List U8 → DeliveryDigest)
    (pk nk : Key) (salts : List Key)
    (h : ∀ i : Fin cs.length, RecipeAgrees H pk nk salts cs[i] (rows i)) :
    (runSchedule hn rows poseidonPermutation H pk).2.map
      (fun plan => plan.render (salts.map (nullifierHash nk))) = some (routed cs hn) := by
  obtain ⟨hr, hm⟩ := runSchedule_mask cs hn rows H pk nk salts h
  rw [hr, Option.map_some, render_mask cs hn _ salts nk hm]

#print axioms runSchedule_failure
#print axioms recipe_build
#print axioms runSchedule_mask
#print axioms runSchedule_render

end AspisE2E.F2Night
