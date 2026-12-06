import AspisRRSeam3ProviderB
import RplB2cCall

/-! Analysis of `AspisRR.Seam3.Provider.ExecuteReceiptsMatchTreeVal`:
1. `not_executeReceiptsMatchTreeVal`: counterexample showing `ExecuteReceiptsMatchTreeVal`
   is FALSE as stated when `pub` has repeated positions with distinct leaf salts
   (non-`LeafCoherent`).
2. `ExecuteReceiptsMatchTreeValValid` and `rpl_executeReceiptsMatchTreeValValid`:
   weakest true version adding bounded positions (`< 2 ^ treeHeightX`) and `LeafCoherent pub`,
   which suffices for all published calls.
3. `rpl_provider_executeReceiptsMatchTreeVal_callDraw`: umbrella theorem at
   `ManySpend.Rpl.provider`'s own `callDraw`. -/

noncomputable section
open Classical
namespace ManySpend.Rpl.Openings
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.BlitzAll7 AspisRR.Seam3.Provider
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Counterexample

private theorem execute_append (K : Bytes → State) (xs ys : List Task) (tr : TreeReader) :
    (execute K (xs ++ ys) tr).1 = (execute K ys (execute K xs tr).1).1 ∧
    (execute K (xs ++ ys) tr).2 = (execute K xs tr).2 ++ (execute K ys (execute K xs tr).1).2 := by
  induction xs generalizing tr with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    dsimp only [List.cons_append, execute]
    have h := ih (setLabel tr a.target (K (a.address tr)))
    exact ⟨h.1, congrArg (List.cons _) h.2⟩

/-- Counterexample showing `AspisRR.Seam3.Provider.ExecuteReceiptsMatchTreeVal` is FALSE as stated:
a publication with two openings at position `0` carrying distinct leaf salts makes `pubLeafAddrAt`
(via `List.find?`) select the first leaf, whereas sequential `execute` overwrites `treeSlot t 0 0`
with the second leaf, so the level-1 node receipt mismatches every `treeNodeAddr`. -/
theorem not_executeReceiptsMatchTreeVal : ¬ ExecuteReceiptsMatchTreeVal := by
  intro hExec
  let s0 : State := fun _ => 0
  let s1 : State := fun _ => 1
  have hs01 : s0 ≠ s1 := by
    intro h; have := congrFun h 0; simp [s0, s1] at this
  have hBytesInj : Function.Injective (bytes : State → Bytes) :=
    fun _ _ h => AspisRR.ReadScope.bytes_injective h
  let a1 : Bytes := AspisRR.Fixed.saltedLeafAddress 0 [] s0
  let a2 : Bytes := AspisRR.Fixed.saltedLeafAddress 0 [] s1
  have ha12 : a1 ≠ a2 := fun h => hs01 (saltedLeafAddress_salt_inj hBytesInj h)
  let q1 : QueryOpening8 := ⟨0, ⟨.C1, 0, ⟨0, [], s0, s0⟩, []⟩, ⟨.C2, 0, ⟨0, [], s0, s0⟩, []⟩,
    ⟨.folded, 0, ⟨0, [], s0, s0⟩, []⟩⟩
  let q2 : QueryOpening8 := ⟨0, ⟨.C1, 0, ⟨0, [], s1, s0⟩, []⟩, ⟨.C2, 0, ⟨0, [], s1, s0⟩, []⟩,
    ⟨.folded, 0, ⟨0, [], s1, s0⟩, []⟩⟩
  let pub : PVSim.Causal.Publication := ⟨(s0, s0, s0), [], [], [q1, q2]⟩
  let before : TreeReader := fun _ _ => s0
  let K : Bytes → State := fun b => if b = a2 then s1 else s0
  have hK_a1 : K a1 = s0 := ite_eq_right_iff.mpr (fun h => absurd h ha12)
  have hK_a2 : K a2 = s1 := ite_eq_left_iff.mpr (fun h => absurd rfl h)
  have hK_node : ∀ x y : State, K (AspisRR.BlitzB2cW2.node x y) = s0 := by
    intro x y
    exact ite_eq_right_iff.mpr (fun h => absurd h.symm (saltedLeafAddress_ne_node 0 [] s1 x y))
  have hTreeVal : ∀ lvl t pos, treeVal K pub before lvl t pos = s0 := by
    intro lvl
    induction lvl with
    | zero =>
      intro t pos
      unfold treeVal pubLeafAddrAt
      by_cases hp : pos = 0
      · subst hp
        have hpos1 : (opening q1 t).position = 0 := by fin_cases t <;> rfl
        have hfind : pub.openings.find? (fun q => decide ((opening q t).position = 0)) = some q1 := by
          simp [pub, hpos1]
        have hleaf : AspisRR.Fixed.saltedLeafAddress (opening q1 t).leaf.tag
            (opening q1 t).leaf.payload (opening q1 t).leaf.salt = a1 := by
          fin_cases t <;> rfl
        simp only [hfind, hleaf, hK_a1]
      · have hpos1 : (opening q1 t).position ≠ pos := by
          have : (opening q1 t).position = 0 := by fin_cases t <;> rfl
          omega
        have hpos2 : (opening q2 t).position ≠ pos := by
          have : (opening q2 t).position = 0 := by fin_cases t <;> rfl
          omega
        have hfind : pub.openings.find? (fun q => decide ((opening q t).position = pos)) = none := by
          simp [pub, hpos1, hpos2]
        simp only [hfind]; rfl
    | succ lvl ih =>
      intro t pos
      unfold treeVal
      split_ifs
      · rw [ih t (2 * pos), ih t (2 * pos + 1)]
        exact hK_node s0 s0
      · rfl
  -- Compute `(execute K (leafTasks pub) before).1` at `treeSlot 0 0 0` and `treeSlot 0 0 1`
  let tr1 := (execute K (leafTasks pub) before).1
  have hslot_ne_10 : treeSlot 1 0 0 ≠ treeSlot 0 0 0 := by
    intro h
    have := (slot_injective 1 0 0 0 0 0 (by unfold treeHeightX; omega) (by unfold treeHeightX; omega)
      (by unfold PModel.width treeHeightX; omega) (by unfold PModel.width treeHeightX; omega) h).1
    exact absurd this (by decide)
  have hslot_ne_20 : treeSlot 2 0 0 ≠ treeSlot 0 0 0 := by
    intro h
    have := (slot_injective 2 0 0 0 0 0 (by unfold treeHeightX; omega) (by unfold treeHeightX; omega)
      (by unfold PModel.width treeHeightX; omega) (by unfold PModel.width treeHeightX; omega) h).1
    exact absurd this (by decide)
  have htr1_0 : tr1 (treeSlot 0 0 0).1 (treeSlot 0 0 0).2 = s1 := by
    dsimp only [tr1, leafTasks, pub, List.finRange, List.flatMap, List.map, List.append]
    simp only [opening, q1, q2, execute, Task.address, Task.target]
    change (setLabel (setLabel (setLabel (setLabel (setLabel (setLabel before
      (treeSlot 0 0 0) (K a1)) (treeSlot 1 0 0) (K a1)) (treeSlot 2 0 0) (K a1))
      (treeSlot 0 0 0) (K a2)) (treeSlot 1 0 0) (K a2)) (treeSlot 2 0 0) (K a2))
      (treeSlot 0 0 0).1 (treeSlot 0 0 0).2 = s1
    simp only [setLabel, Prod.eta, hslot_ne_20.symm, hslot_ne_10.symm, ↓reduceIte, hK_a2]
  have htr1_1 : tr1 (treeSlot 0 0 1).1 (treeSlot 0 0 1).2 = s0 := by
    apply execute_untouched K (leafTasks pub) before (treeSlot 0 0 1)
    intro task htask heq
    obtain ⟨q, hq, htask⟩ := List.mem_flatMap.mp htask
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp htask
    have hq0 : (opening q t).position = 0 := by
      simp only [pub, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> fin_cases t <;> rfl
    rw [Task.target, hq0] at heq
    have := (slot_injective t 0 0 0 0 1 (by unfold treeHeightX; omega) (by unfold treeHeightX; omega)
      (by unfold PModel.width treeHeightX; omega) (by unfold PModel.width treeHeightX; omega) heq).2.2
    omega
  -- The first level-1 task reads `node s1 s0`
  let restTasks := (List.range (treeHeightX - 1)).flatMap (fun l => levelTasks pub (l + 1))
  have hrest_head : ∃ tl, restTasks =
      Task.node (treeSlot 0 1 0) (treeSlot 0 0 0) (treeSlot 0 0 1) :: tl := by
    have hr : List.range (treeHeightX - 1) = 0 :: (List.range 16).map (· + 1) := by
      unfold treeHeightX; rw [show 18 - 1 = 17 by rfl, List.range_succ_eq_map]
    have hf3 : List.finRange 3 = [0, 1, 2] := by decide
    dsimp only [restTasks]
    rw [hr, List.flatMap_cons]
    simp only [levelTasks, pub, List.flatMap_cons, hf3, List.map_cons, List.cons_append,
      opening, q1, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨tl, htl⟩ := hrest_head
  have hmem_rest : (AspisRR.BlitzB2cW2.node s1 s0, K (AspisRR.BlitzB2cW2.node s1 s0)) ∈
      (execute K restTasks tr1).2.map Prod.snd := by
    rw [htl]
    dsimp only [execute, List.map]
    have haddr : (Task.node (treeSlot 0 1 0) (treeSlot 0 0 0) (treeSlot 0 0 1)).address tr1 =
        AspisRR.BlitzB2cW2.node s1 s0 := by
      change AspisRR.Fixed.nodeAddress (tr1 (treeSlot 0 0 0).1 (treeSlot 0 0 0).2)
        (tr1 (treeSlot 0 0 1).1 (treeSlot 0 0 1).2) = _
      rw [htr1_0, htr1_1]; rfl
    rw [haddr]
    exact List.mem_cons_self
  have hmem_all : (AspisRR.BlitzB2cW2.node s1 s0, K (AspisRR.BlitzB2cW2.node s1 s0)) ∈
      (execute K (treeTasks pub) before).2.map Prod.snd := by
    unfold treeTasks
    rw [(execute_append K (leafTasks pub) restTasks before).2, List.map_append]
    exact List.mem_append_right _ hmem_rest
  obtain ⟨t, q, k, _, hnode_eq⟩ := hExec K before pub s1 s0 hmem_all
  dsimp only [treeNodeAddr] at hnode_eq
  rw [hTreeVal k.val t _, hTreeVal k.val t _] at hnode_eq
  exact hs01 (node_inj_pair hBytesInj hnode_eq).1.symm

end Counterexample

section ValidBridge

/-- Weakest true version of `ExecuteReceiptsMatchTreeVal` sufficient for all published calls:
requires bounded opening positions (`< 2 ^ treeHeightX`) and `LeafCoherent pub`. -/
def ExecuteReceiptsMatchTreeValValid : Prop :=
  ∀ (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication) (l r : State),
    (∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX) →
    LeafCoherent pub →
    (AspisRR.BlitzB2cW2.node l r, K (AspisRR.BlitzB2cW2.node l r)) ∈
      (execute K (treeTasks pub) before).2.map Prod.snd →
    ∃ (t : Fin 3) (q : PVSim.Causal.QueryOpening8) (k : Fin levelsPerCall),
      q ∈ pub.openings ∧
      AspisRR.BlitzB2cW2.node l r =
        treeNodeAddr K pub before (k.val + 1) t ((opening q t).position / 2 ^ (k.val + 1))

private theorem after_treeSlot_eq_treeVal
    (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (hBounded : ∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX)
    (hCoh : LeafCoherent pub) :
    ∀ (lvl : Nat) (_hl : lvl < treeHeightX) (t : Fin 3) (pos : Nat)
      (_hpos : pos < PModel.width treeHeightX lvl),
      (execute K (treeTasks pub) before).1 (treeSlot t lvl pos).1 (treeSlot t lvl pos).2 =
        treeVal K pub before lvl t pos := by
  have hord := treeTasks_ordered pub hBounded
  intro lvl
  induction lvl with
  | zero =>
    intro hl t pos hpos
    unfold treeVal
    cases hfind : pubLeafAddrAt pub t pos with
    | none =>
      apply execute_untouched K (treeTasks pub) before (treeSlot t 0 pos)
      intro task htask heq
      unfold treeTasks at htask
      rcases List.mem_append.mp htask with hleaf | hnode
      · obtain ⟨q, hq, hleaf⟩ := List.mem_flatMap.mp hleaf
        obtain ⟨t', _, rfl⟩ := List.mem_map.mp hleaf
        have hp' : (opening q t').position < PModel.width treeHeightX 0 := by
          unfold PModel.width; simp only [Nat.sub_zero]
          exact hBounded t' _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
        have hinj := slot_injective t' t 0 0 (opening q t').position pos
          (by omega) (by omega) hp' hpos heq
        rcases hinj with ⟨rfl, _, hpeq⟩
        unfold pubLeafAddrAt at hfind
        cases hf : pub.openings.find? (fun q => decide ((opening q t').position = pos)) with
        | some q' => simp [hf] at hfind
        | none =>
          have hno := List.find?_eq_none.mp hf q hq
          simp [hpeq] at hno
      · obtain ⟨m, hm, hnode⟩ := List.mem_flatMap.mp hnode
        have hm' : m < treeHeightX - 1 := List.mem_range.mp hm
        obtain ⟨q, hq, hnode⟩ := List.mem_flatMap.mp hnode
        obtain ⟨t', _, rfl⟩ := List.mem_map.mp hnode
        have hp' := quotient_width (opening q t').position (m + 1) (by omega)
          (hBounded t' _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
        have hinj := slot_injective t' t (m + 1) 0 ((opening q t').position / 2 ^ (m + 1)) pos
          (by omega) (by omega) hp' hpos heq
        omega
    | some a =>
      unfold pubLeafAddrAt at hfind
      cases hf : pub.openings.find? (fun q => decide ((opening q t).position = pos)) with
      | none => simp [hf] at hfind
      | some q₀ =>
        simp only [hf, Option.some.injEq] at hfind
        have hq₀_mem : q₀ ∈ pub.openings := List.mem_of_find?_eq_some hf
        have hq₀_pos : (opening q₀ t).position = pos := by
          have := List.find?_some hf; simpa using this
        have hused : ∃ task ∈ treeTasks pub, task.target = treeSlot t 0 pos := by
          refine ⟨.leaf (treeSlot t 0 (opening q₀ t).position)
            (opening q₀ t).leaf.tag (opening q₀ t).leaf.payload (opening q₀ t).leaf.salt, ?_, ?_⟩
          · unfold treeTasks
            apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨q₀, hq₀_mem, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩
          · simp [Task.target, hq₀_pos]
        obtain ⟨e, he_mem, he_tgt, he_val⟩ := execute_written K (treeTasks pub) before (treeSlot t 0 pos) hused
        rw [← he_val, execute_consistent K (treeTasks pub) before e he_mem,
          receipt_final_address K (treeTasks pub) hord before e he_mem]
        have htask := execute_task_mem K (treeTasks pub) before e he_mem
        unfold treeTasks at htask
        rcases List.mem_append.mp htask with hleaf | hnode
        · obtain ⟨q', hq', hleaf⟩ := List.mem_flatMap.mp hleaf
          obtain ⟨t', _, hteq⟩ := List.mem_map.mp hleaf
          rw [← hteq] at he_tgt ⊢
          have hp' : (opening q' t').position < PModel.width treeHeightX 0 := by
            unfold PModel.width; simp only [Nat.sub_zero]
            exact hBounded t' _ (List.mem_map.mpr ⟨q', hq', rfl⟩)
          have hinj := slot_injective t' t 0 0 (opening q' t').position pos
            (by omega) (by omega) hp' hpos he_tgt
          rcases hinj with ⟨rfl, _, hpeq⟩
          have hleaf_eq := hCoh q' hq' q₀ hq₀_mem t' (hpeq.trans hq₀_pos.symm)
          rw [← hfind]
          exact congrArg K hleaf_eq
        · obtain ⟨m, hm, hnode⟩ := List.mem_flatMap.mp hnode
          have hm' : m < treeHeightX - 1 := List.mem_range.mp hm
          obtain ⟨q', hq', hnode⟩ := List.mem_flatMap.mp hnode
          obtain ⟨t', _, hteq⟩ := List.mem_map.mp hnode
          rw [← hteq] at he_tgt
          have hp' := quotient_width (opening q' t').position (m + 1) (by omega)
            (hBounded t' _ (List.mem_map.mpr ⟨q', hq', rfl⟩))
          have hinj := slot_injective t' t (m + 1) 0 ((opening q' t').position / 2 ^ (m + 1)) pos
            (by omega) (by omega) hp' hpos he_tgt
          omega
  | succ lvl ih =>
    intro hl t pos hpos
    unfold treeVal
    by_cases hany : pub.openings.any (fun q => decide ((opening q t).position / 2 ^ (lvl + 1) = pos)) = true
    · simp only [hany, ↓reduceIte]
      obtain ⟨q₀, hq₀_mem, hq₀_pos⟩ := List.any_eq_true.mp hany
      have hq₀_eq : (opening q₀ t).position / 2 ^ (lvl + 1) = pos := of_decide_eq_true hq₀_pos
      have hused : ∃ task ∈ treeTasks pub, task.target = treeSlot t (lvl + 1) pos := by
        refine ⟨.node (treeSlot t (lvl + 1) ((opening q₀ t).position / 2 ^ (lvl + 1)))
          (treeSlot t lvl (2 * ((opening q₀ t).position / 2 ^ (lvl + 1))))
          (treeSlot t lvl (2 * ((opening q₀ t).position / 2 ^ (lvl + 1)) + 1)), ?_, ?_⟩
        · unfold treeTasks
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨lvl, List.mem_range.mpr (by omega), ?_⟩
          exact List.mem_flatMap.mpr ⟨q₀, hq₀_mem, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩
        · simp [Task.target, hq₀_eq]
      obtain ⟨e, he_mem, he_tgt, he_val⟩ :=
        execute_written K (treeTasks pub) before (treeSlot t (lvl + 1) pos) hused
      rw [← he_val, execute_consistent K (treeTasks pub) before e he_mem,
        receipt_final_address K (treeTasks pub) hord before e he_mem]
      have htask := execute_task_mem K (treeTasks pub) before e he_mem
      unfold treeTasks at htask
      rcases List.mem_append.mp htask with hleaf | hnode
      · obtain ⟨q', hq', hleaf⟩ := List.mem_flatMap.mp hleaf
        obtain ⟨t', _, hteq⟩ := List.mem_map.mp hleaf
        rw [← hteq] at he_tgt
        have hp' : (opening q' t').position < PModel.width treeHeightX 0 := by
          unfold PModel.width; simp only [Nat.sub_zero]
          exact hBounded t' _ (List.mem_map.mpr ⟨q', hq', rfl⟩)
        have hinj := slot_injective t' t 0 (lvl + 1) (opening q' t').position pos
          (by omega) (by omega) hp' hpos he_tgt
        omega
      · obtain ⟨m, hm, hnode⟩ := List.mem_flatMap.mp hnode
        have hm' : m < treeHeightX - 1 := List.mem_range.mp hm
        obtain ⟨q', hq', hnode⟩ := List.mem_flatMap.mp hnode
        obtain ⟨t', _, hteq⟩ := List.mem_map.mp hnode
        rw [← hteq] at he_tgt ⊢
        have hp' := quotient_width (opening q' t').position (m + 1) (by omega)
          (hBounded t' _ (List.mem_map.mpr ⟨q', hq', rfl⟩))
        have hinj := slot_injective t' t (m + 1) (lvl + 1) ((opening q' t').position / 2 ^ (m + 1)) pos
          (by omega) (by omega) hp' hpos he_tgt
        rcases hinj with ⟨rfl, hml, hpeq⟩
        have hm_eq : m = lvl := by omega
        subst hm_eq
        have hchild := child_width treeHeightX (m + 1) pos (by omega) (by omega) hpos
        change K (AspisRR.BlitzB2cW2.node
          ((execute K (treeTasks pub) before).1
            (treeSlot t' m (2 * ((opening q' t').position / 2 ^ (m + 1)))).1
            (treeSlot t' m (2 * ((opening q' t').position / 2 ^ (m + 1)))).2)
          ((execute K (treeTasks pub) before).1
            (treeSlot t' m (2 * ((opening q' t').position / 2 ^ (m + 1)) + 1)).1
            (treeSlot t' m (2 * ((opening q' t').position / 2 ^ (m + 1)) + 1)).2)) = _
        rw [hpeq, ih (by omega) t' (2 * pos) hchild.1, ih (by omega) t' (2 * pos + 1) hchild.2]
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      apply execute_untouched K (treeTasks pub) before (treeSlot t (lvl + 1) pos)
      intro task htask heq
      unfold treeTasks at htask
      rcases List.mem_append.mp htask with hleaf | hnode
      · obtain ⟨q', hq', hleaf⟩ := List.mem_flatMap.mp hleaf
        obtain ⟨t', _, rfl⟩ := List.mem_map.mp hleaf
        have hp' : (opening q' t').position < PModel.width treeHeightX 0 := by
          unfold PModel.width; simp only [Nat.sub_zero]
          exact hBounded t' _ (List.mem_map.mpr ⟨q', hq', rfl⟩)
        have hinj := slot_injective t' t 0 (lvl + 1) (opening q' t').position pos
          (by omega) (by omega) hp' hpos heq
        omega
      · obtain ⟨m, hm, hnode⟩ := List.mem_flatMap.mp hnode
        have hm' : m < treeHeightX - 1 := List.mem_range.mp hm
        obtain ⟨q', hq', hnode⟩ := List.mem_flatMap.mp hnode
        obtain ⟨t', _, rfl⟩ := List.mem_map.mp hnode
        have hp' := quotient_width (opening q' t').position (m + 1) (by omega)
          (hBounded t' _ (List.mem_map.mpr ⟨q', hq', rfl⟩))
        have hinj := slot_injective t' t (m + 1) (lvl + 1) ((opening q' t').position / 2 ^ (m + 1)) pos
          (by omega) (by omega) hp' hpos heq
        rcases hinj with ⟨rfl, hml, hpeq⟩
        have hm_eq : m = lvl := by omega
        subst hm_eq
        exact hany (List.any_eq_true.mpr ⟨q', hq', decide_eq_true hpeq⟩)

theorem rpl_executeReceiptsMatchTreeValValid : ExecuteReceiptsMatchTreeValValid := by
  intro K before pub l r hBounded hCoh hmem
  obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hmem
  have haddr : AspisRR.BlitzB2cW2.node l r = e.1.address (execute K (treeTasks pub) before).1 := by
    rw [← (Prod.mk.inj he_eq).1]
    exact receipt_final_address K (treeTasks pub) (treeTasks_ordered pub hBounded) before e he_mem
  have htask := execute_task_mem K (treeTasks pub) before e he_mem
  unfold treeTasks at htask
  rcases List.mem_append.mp htask with hleaf | hnode
  · obtain ⟨q, _, hleaf⟩ := List.mem_flatMap.mp hleaf
    obtain ⟨t, _, hteq⟩ := List.mem_map.mp hleaf
    rw [← hteq] at haddr
    exact False.elim (saltedLeafAddress_ne_node _ _ _ l r haddr.symm)
  · obtain ⟨k, hk, hnode⟩ := List.mem_flatMap.mp hnode
    have hk' : k < treeHeightX - 1 := List.mem_range.mp hk
    obtain ⟨q, hq, hnode⟩ := List.mem_flatMap.mp hnode
    obtain ⟨t, _, hteq⟩ := List.mem_map.mp hnode
    rw [← hteq] at haddr
    have hk_lt : k < levelsPerCall := by unfold levelsPerCall; unfold treeHeightX at hk'; omega
    refine ⟨t, q, ⟨k, hk_lt⟩, hq, ?_⟩
    have hp := quotient_width (opening q t).position (k + 1) (by omega)
      (hBounded t _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hchild := child_width treeHeightX (k + 1) ((opening q t).position / 2 ^ (k + 1))
      (by omega) (by omega) hp
    rw [haddr]
    unfold treeNodeAddr
    change AspisRR.BlitzB2cW2.node
      ((execute K (treeTasks pub) before).1
        (treeSlot t k (2 * ((opening q t).position / 2 ^ (k + 1)))).1
        (treeSlot t k (2 * ((opening q t).position / 2 ^ (k + 1)))).2)
      ((execute K (treeTasks pub) before).1
        (treeSlot t k (2 * ((opening q t).position / 2 ^ (k + 1)) + 1)).1
        (treeSlot t k (2 * ((opening q t).position / 2 ^ (k + 1)) + 1)).2) = _
    rw [after_treeSlot_eq_treeVal K before pub hBounded hCoh k (by omega) t _ hchild.1,
      after_treeSlot_eq_treeVal K before pub hBounded hCoh k (by omega) t _ hchild.2]

end ValidBridge

section Umbrella
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- Umbrella theorem for `ExecuteReceiptsMatchTreeVal` specialized to published calls of
`ManySpend.Rpl.provider`'s own `callDraw`. -/
theorem rpl_provider_executeReceiptsMatchTreeVal_callDraw :
    ∀ v pc dig tape j pub replay,
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)) →
      ∀ (K : Bytes → State) (before : TreeReader) (l r : State),
        (AspisRR.BlitzB2cW2.node l r, K (AspisRR.BlitzB2cW2.node l r)) ∈
          (execute K (treeTasks pub) before).2.map Prod.snd →
        ∃ (t : Fin 3) (q : PVSim.Causal.QueryOpening8) (k : Fin levelsPerCall),
          q ∈ pub.openings ∧
          AspisRR.BlitzB2cW2.node l r =
            treeNodeAddr K pub before (k.val + 1) t ((opening q t).position / 2 ^ (k.val + 1)) :=
  fun v pc dig tape j pub replay hdraw K before l r hmem =>
    rpl_executeReceiptsMatchTreeValValid K before pub l r
      (callDraw_bounded pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig tape j pub replay hdraw)
      (callDraw_leaf_coherent pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig tape j pub replay hdraw)
      hmem

end Umbrella
end ManySpend.Rpl.Openings
end
#print axioms ManySpend.Rpl.Openings.not_executeReceiptsMatchTreeVal
#print axioms ManySpend.Rpl.Openings.rpl_executeReceiptsMatchTreeValValid
#print axioms ManySpend.Rpl.Openings.rpl_provider_executeReceiptsMatchTreeVal_callDraw
