import AspisRRTableCoreAdaptive
import RplB2cOrder

/-! # AspisRRPfMassTop — Level-17 staleness and top-3 patch hit/collision bounds

Builds on `AspisRR.TableCore.coreSlotSys` and `ManySpend.Rpl.B4.uniformLaw_fresh_node_hit_cond_le`
to bound the 3 oracle-dependent `topPatches` of one simulated RPL call:
1. `execute_treeSlot_eq_treeValT`: under `hBounded` and `hCoh`, `(execute K (treeTasks pub) before).1`
   at `treeSlot t lvl pos` (`lvl < 18`) equals `treeValT K pub before lvl t pos`.
2. `execute_receipt_addr_mem`: every receipt address of `execute K (treeTasks pub) before` is a
   `treeNodeAddrT` at some level `0 .. 17`.
3. `uniformLaw_offStale_level17Stale_le`: under `¬ SlotStale`, level-17 staleness (`Level17Stale`)
   has `uniformLaw (↥D → State)` mass at most `66 * ((Nr + calls * Pcap + 1188) / 2^256)`.
4. `uniformLaw_allTreeFresh_topBad_le`: under `AllTreeFresh := ¬ SlotStale ∧ ¬ Level17Stale`,
   the event `TopBad` (some top patch hits `priorSeen ++ lowerAddrs 16 ++ level17Addrs`, or two
   distinct top patches collide) has mass at most `3 * ((Nr + calls * Pcap + 1190) / 2^256)`.
5. `topPatches_bad_of_allTreeFresh`: deterministic bridge showing that under `AllTreeFresh`,
   if `K` agrees with `tableLookup defaultState table` outside `earlierPatches`, then any top-patch
   drop (hitting `priorSeen ∪ treeReads` or colliding inside `topPatches`) implies `TopBad`. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRR.PfMass.Top

open Classical
open scoped BigOperators
open HonestCall HonestCall.Rev2
open V1Close
open PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.FiniteLaw ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.TableB4 AspisRR.TableCore

attribute [local irreducible] execute treeTasks

/-! ### 1. Deterministic `execute` ↔ `treeValT` / `treeNodeAddrT` bridge -/

theorem execute_treeSlot_eq_treeValT
    (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (hBounded : ∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX)
    (hCoh : LeafCoherent pub) :
    ∀ (lvl : Nat) (_hl : lvl < treeHeightX) (t : Fin 3) (pos : Nat)
      (_hpos : pos < PModel.width treeHeightX lvl),
      (execute K (treeTasks pub) before).1 (treeSlot t lvl pos).1 (treeSlot t lvl pos).2 =
        treeValT K pub before lvl t pos := by
  have hord := treeTasks_ordered pub hBounded
  intro lvl
  induction lvl with
  | zero =>
    intro _ t pos hpos
    unfold treeValT
    cases hfind : pubLeafAddrAtT pub t pos with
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
          (by unfold treeHeightX; omega) (by unfold treeHeightX; omega) hp' hpos heq
        rcases hinj with ⟨rfl, _, hpeq⟩
        unfold pubLeafAddrAtT at hfind
        cases hf : pub.openings.find? (fun q' => decide ((opening q' t').position = pos)) with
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
          (by unfold treeHeightX at *; omega) (by unfold treeHeightX; omega) hp' hpos heq
        omega
    | some a =>
      unfold pubLeafAddrAtT at hfind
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
            (by unfold treeHeightX; omega) (by unfold treeHeightX; omega) hp' hpos he_tgt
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
            (by unfold treeHeightX at *; omega) (by unfold treeHeightX; omega) hp' hpos he_tgt
          omega
  | succ lvl ih =>
    intro hl t pos hpos
    unfold treeValT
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
          refine List.mem_flatMap.mpr ⟨lvl, List.mem_range.mpr (by unfold treeHeightX at *; omega), ?_⟩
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
          (by unfold treeHeightX; omega) (by unfold treeHeightX at *; omega) hp' hpos he_tgt
        omega
      · obtain ⟨m, hm, hnode⟩ := List.mem_flatMap.mp hnode
        have hm' : m < treeHeightX - 1 := List.mem_range.mp hm
        obtain ⟨q', hq', hnode⟩ := List.mem_flatMap.mp hnode
        obtain ⟨t', _, hteq⟩ := List.mem_map.mp hnode
        rw [← hteq] at he_tgt ⊢
        have hp' := quotient_width (opening q' t').position (m + 1) (by omega)
          (hBounded t' _ (List.mem_map.mpr ⟨q', hq', rfl⟩))
        have hinj := slot_injective t' t (m + 1) (lvl + 1) ((opening q' t').position / 2 ^ (m + 1)) pos
          (by unfold treeHeightX at *; omega) (by unfold treeHeightX at *; omega) hp' hpos he_tgt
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
          (by unfold treeHeightX; omega) (by unfold treeHeightX at *; omega) hp' hpos heq
        omega
      · obtain ⟨m, hm, hnode⟩ := List.mem_flatMap.mp hnode
        have hm' : m < treeHeightX - 1 := List.mem_range.mp hm
        obtain ⟨q', hq', hnode⟩ := List.mem_flatMap.mp hnode
        obtain ⟨t', _, rfl⟩ := List.mem_map.mp hnode
        have hp' := quotient_width (opening q' t').position (m + 1) (by omega)
          (hBounded t' _ (List.mem_map.mpr ⟨q', hq', rfl⟩))
        have hinj := slot_injective t' t (m + 1) (lvl + 1) ((opening q' t').position / 2 ^ (m + 1)) pos
          (by unfold treeHeightX at *; omega) (by unfold treeHeightX at *; omega) hp' hpos heq
        rcases hinj with ⟨rfl, hml, hpeq⟩
        have hm_eq : m = lvl := by omega
        subst hm_eq
        exact hany (List.any_eq_true.mpr ⟨q', hq', decide_eq_true hpeq⟩)

theorem execute_receipt_addr_mem
    (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (hBounded : ∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX)
    (hCoh : LeafCoherent pub)
    (e : Receipt) (he : e ∈ (execute K (treeTasks pub) before).2) :
    (∃ q ∈ pub.openings, ∃ t : Fin 3,
      e.2.1 = AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
        (opening q t).leaf.payload (opening q t).leaf.salt ∧
      e.2.1 = treeNodeAddrT K pub before 0 t ((opening q t).position / 2 ^ 0)) ∨
    (∃ q ∈ pub.openings, ∃ t : Fin 3, ∃ h : Fin levelsPerCall,
      (∃ l r : State, e.2.1 = AspisRR.Fixed.nodeAddress l r) ∧
      e.2.1 = treeNodeAddrT K pub before (h.val + 1) t ((opening q t).position / 2 ^ (h.val + 1))) := by
  have haddr := receipt_final_address K (treeTasks pub) (treeTasks_ordered pub hBounded) before e he
  have htask := execute_task_mem K (treeTasks pub) before e he
  unfold treeTasks at htask
  rcases List.mem_append.mp htask with hleaf | hnode
  · obtain ⟨q, hq, hleaf⟩ := List.mem_flatMap.mp hleaf
    obtain ⟨t, _, hteq⟩ := List.mem_map.mp hleaf
    left
    refine ⟨q, hq, t, ?_, ?_⟩
    · rw [haddr, ← hteq]; rfl
    · rw [haddr, ← hteq]
      simp only [Task.address, treeNodeAddrT, Nat.pow_zero, Nat.div_one]
      rw [pubLeafAddrAtT_eq_of_coherent pub hCoh t q hq]
  · obtain ⟨m, hm, hnode⟩ := List.mem_flatMap.mp hnode
    have hm17 : m < levelsPerCall := by
      have := List.mem_range.mp hm; unfold levelsPerCall treeHeightX at *; omega
    obtain ⟨q, hq, hnode⟩ := List.mem_flatMap.mp hnode
    obtain ⟨t, _, hteq⟩ := List.mem_map.mp hnode
    right
    have hp := quotient_width (opening q t).position (m + 1) (by unfold levelsPerCall treeHeightX at *; omega)
      (hBounded t _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hchild := child_width treeHeightX (m + 1) ((opening q t).position / 2 ^ (m + 1))
      (by omega) (by unfold levelsPerCall treeHeightX at *; omega) hp
    refine ⟨q, hq, t, ⟨m, hm17⟩, ⟨_, _, by rw [haddr, ← hteq]; rfl⟩, ?_⟩
    rw [haddr, ← hteq]
    simp only [Task.address, treeNodeAddrT]
    change AspisRR.BlitzB2cW2.node
      ((execute K (treeTasks pub) before).1
        (treeSlot t m (2 * ((opening q t).position / 2 ^ (m + 1)))).1
        (treeSlot t m (2 * ((opening q t).position / 2 ^ (m + 1)))).2)
      ((execute K (treeTasks pub) before).1
        (treeSlot t m (2 * ((opening q t).position / 2 ^ (m + 1)) + 1)).1
        (treeSlot t m (2 * ((opening q t).position / 2 ^ (m + 1)) + 1)).2) = _
    rw [execute_treeSlot_eq_treeValT K before pub hBounded hCoh m (by unfold levelsPerCall treeHeightX at *; omega)
          t _ hchild.1,
        execute_treeSlot_eq_treeValT K before pub hBounded hCoh m (by unfold levelsPerCall treeHeightX at *; omega)
          t _ hchild.2]

/-! ### 2. Level-17 staleness and top-3 patch bad event on `coreSlotSys` -/

def k16 : Fin levelsPerCall := ⟨16, by unfold levelsPerCall; omega⟩

private def pathTreeT (p : Fin pathsPerCall) : Fin 3 :=
  ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩

/-- Level-17 slot identity `(t, pos / 2^17)` for path `p : Fin pathsPerCall`. -/
def slotId17 {D : Finset Bytes} (info : (↥D → State) → Option CoreInfo)
    (table : ↥D → State) (p : Fin pathsPerCall) : Nat :=
  match info table with
  | none => 0
  | some (_, pub, _, _) =>
    if hpos : 0 < pub.openings.length then
      let t : Fin 3 := pathTreeT p
      let qIdx := (p.val % 22) % pub.openings.length
      let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
      Nat.pair t.val (o.position / 2 ^ 17)
    else 0

/-- All 66 level-17 node addresses queried by the call. -/
def level17Addrs {D : Finset Bytes} (S : CallSlotSystem D) (defaultState : State)
    (table : ↥D → State) : List Bytes :=
  (List.finRange pathsPerCall).map fun p => S.nodeAddrAt defaultState table p k16

/-- Peer level-17 node addresses with a distinct level-17 slot identity from `p`. -/
def peerNodeAddrs17 {D : Finset Bytes} (info : (↥D → State) → Option CoreInfo)
    (S : CallSlotSystem D) (defaultState : State) (table : ↥D → State)
    (p : Fin pathsPerCall) : List Bytes :=
  (List.finRange pathsPerCall).filterMap fun p' =>
    if slotId17 info table p' ≠ slotId17 info table p then
      some (S.nodeAddrAt defaultState table p' k16)
    else none

/-- Level-17 staleness: some level-17 node address hits `priorSeen ++ lowerAddrs 16` or
collides with another path carrying a distinct level-17 slot identity. -/
def Level17Stale {D : Finset Bytes} (info : (↥D → State) → Option CoreInfo)
    (S : CallSlotSystem D) (defaultState : State) (table : ↥D → State) : Prop :=
  (∃ p : Fin pathsPerCall,
    S.nodeAddrAt defaultState table p k16 ∈ S.priorSeen table ++ lowerAddrs S table 16) ∨
  (∃ p₁ p₂ : Fin pathsPerCall,
    slotId17 info table p₁ ≠ slotId17 info table p₂ ∧
    S.nodeAddrAt defaultState table p₁ k16 = S.nodeAddrAt defaultState table p₂ k16)

/-- All tree slots at levels `0 .. 17` are fresh (no prior hit, no lower/peer collision). -/
def AllTreeFresh {D : Finset Bytes} (info : (↥D → State) → Option CoreInfo)
    (S : CallSlotSystem D) (defaultState : State) (table : ↥D → State) : Prop :=
  ¬ SlotStale S table ∧ ¬ Level17Stale info S defaultState table

/-- Raw-oracle top patch address for tree `t : Fin 3`. -/
def topAddrAt {D : Finset Bytes} (defaultState : State)
    (info : (↥D → State) → Option CoreInfo) (table : ↥D → State) (t : Fin 3) : Bytes :=
  match info table with
  | none => []
  | some (_, pub, _, before) =>
    if 0 < pub.openings.length then
      AspisRR.BlitzB2cW2.node
        (treeValT (tableLookup defaultState table) pub before 17 t 0)
        (treeValT (tableLookup defaultState table) pub before 17 t 1)
    else []

/-- Top-3 patch failure on raw oracle: some top patch hits `priorSeen ++ lowerAddrs 16 ++ level17Addrs`,
or two distinct trees share a top patch address. -/
def TopBad {D : Finset Bytes} (info : (↥D → State) → Option CoreInfo)
    (S : CallSlotSystem D) (defaultState : State) (table : ↥D → State) : Prop :=
  ∃ j pub replay before,
    info table = some (j, pub, replay, before) ∧ 0 < pub.openings.length ∧
    ((∃ t : Fin 3,
        topAddrAt defaultState info table t ∈
          S.priorSeen table ++ lowerAddrs S table 16 ++ level17Addrs S defaultState table) ∨
     (∃ t₁ t₂ : Fin 3, t₁ ≠ t₂ ∧
        topAddrAt defaultState info table t₁ = topAddrAt defaultState info table t₂))

/-! ### 3. List length helpers -/

private theorem lowerAddrs_length_le_1122 {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) :
    (lowerAddrs S table 16).length ≤ 1122 := by
  have hflat : ∀ (xs : List (Fin levelsPerCall)),
      (xs.flatMap fun h => if h.val ≤ 16 then (List.finRange pathsPerCall).map fun p' => S.childAddr table p' h else []).length ≤
        xs.length * pathsPerCall := by
    intro xs
    induction xs with
    | nil => simp
    | cons h tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : (if h.val ≤ 16 then (List.finRange pathsPerCall).map fun p' => S.childAddr table p' h else []).length ≤
          pathsPerCall := by
        split_ifs <;> simp
      calc _ ≤ pathsPerCall + tl.length * pathsPerCall := Nat.add_le_add h1 ih
        _ = (tl.length + 1) * pathsPerCall := by ring
  have h := hflat (List.finRange levelsPerCall)
  simp only [List.length_finRange, levelsPerCall, pathsPerCall] at h
  exact h

private theorem level17Addrs_length {D : Finset Bytes} (S : CallSlotSystem D)
    (defaultState : State) (table : ↥D → State) :
    (level17Addrs S defaultState table).length = 66 := by
  simp [level17Addrs, pathsPerCall]

private theorem peerNodeAddrs17_length_le {D : Finset Bytes}
    (info : (↥D → State) → Option CoreInfo) (S : CallSlotSystem D)
    (defaultState : State) (table : ↥D → State) (p : Fin pathsPerCall) :
    (peerNodeAddrs17 info S defaultState table p).length ≤ 66 := by
  have h := List.length_filterMap_le
    (fun p' => if slotId17 info table p' ≠ slotId17 info table p then
      some (S.nodeAddrAt defaultState table p' k16) else none)
    (List.finRange pathsPerCall)
  simp only [List.length_finRange, pathsPerCall] at h
  exact h

private theorem otherTopAddrs_length_le {D : Finset Bytes} (defaultState : State)
    (info : (↥D → State) → Option CoreInfo) (table : ↥D → State) (t : Fin 3) :
    (((List.finRange 3).filter (fun t' => decide (t' ≠ t))).map (topAddrAt defaultState info table)).length ≤ 2 := by
  fin_cases t <;> simp [List.finRange]

private theorem mem_lowerAddrs_16 {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) (p : Fin pathsPerCall) (h : Fin levelsPerCall) :
    S.childAddr table p h ∈ lowerAddrs S table 16 := by
  unfold lowerAddrs
  refine List.mem_flatMap.mpr ⟨h, List.mem_finRange h, ?_⟩
  have hle : h.val ≤ 16 := by have := h.isLt; unfold levelsPerCall at this; omega
  simp only [hle, ↓reduceIte]
  exact List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩

/-! ### 4. Involution bounds under `uniformLaw (↥D → State)` -/

section CoreBounds

private theorem slotStale_iff_of_update (D : Finset Bytes)
    (S : CallSlotSystem D) (table t' : ↥D → State)
    (hpr : S.priorReads t' = S.priorReads table)
    (hep : S.earlierPatches t' = S.earlierPatches table)
    (hsid : ∀ p h, S.slotId t' p h = S.slotId table p h)
    (hca : ∀ p h, S.childAddr t' p h = S.childAddr table p h) :
    SlotStale S t' ↔ SlotStale S table := by
  rw [SlotStale_iff, SlotStale_iff]
  simp only [hpr, hep, hsid, hca]

private theorem expectation_fin_sum_local {α : Type} {n : Nat} (L : HonestCall.Law α) (f : Fin n → α → ℚ) :
    expectation L (fun a => ∑ i : Fin n, f i a) = ∑ i : Fin n, expectation L (fun a => f i a) := by
  have h : ∀ (s : Finset (Fin n)),
      expectation L (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expectation L (fun a => f i a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ManySpend.FiniteLaw.expectation_const L 0
    | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      rw [ManySpend.FiniteLaw.expectation_add, ih]
  exact h Finset.univ

private theorem exp_fin_exists_le {α : Type} {n : Nat} (L : HonestCall.Law α) (P : Fin n → α → Prop) :
    expectation L (fun a => PTOP.T1AssemblyPivot.indicator (∃ i : Fin n, P i a)) ≤
      ∑ i : Fin n, expectation L (fun a => PTOP.T1AssemblyPivot.indicator (P i a)) := by
  rw [← expectation_fin_sum_local]
  apply ManySpend.FiniteLaw.expectation_mono
  intro a
  by_cases h : ∃ i : Fin n, P i a
  · obtain ⟨i, hi⟩ := h
    have h1 : PTOP.T1AssemblyPivot.indicator (∃ j : Fin n, P j a) = 1 := by
      unfold PTOP.T1AssemblyPivot.indicator; rw [if_pos ⟨i, hi⟩]
    have h2 : PTOP.T1AssemblyPivot.indicator (P i a) = 1 := by
      unfold PTOP.T1AssemblyPivot.indicator; rw [if_pos hi]
    rw [h1, ← h2]
    exact Finset.single_le_sum (f := fun j => PTOP.T1AssemblyPivot.indicator (P j a))
      (fun j _ => by unfold PTOP.T1AssemblyPivot.indicator; split_ifs <;> norm_num)
      (Finset.mem_univ i)
  · have h1 : PTOP.T1AssemblyPivot.indicator (∃ j : Fin n, P j a) = 0 := by
      unfold PTOP.T1AssemblyPivot.indicator; exact if_neg h
    rw [h1]
    exact Finset.sum_nonneg (fun j _ => by unfold PTOP.T1AssemblyPivot.indicator; split_ifs <;> norm_num)

private theorem exp_ind_mono {α : Type} (L : HonestCall.Law α) (P Q : α → Prop)
    (h : ∀ a, P a → Q a) :
    expectation L (fun a => PTOP.T1AssemblyPivot.indicator (P a)) ≤
      expectation L (fun a => PTOP.T1AssemblyPivot.indicator (Q a)) := by
  apply ManySpend.FiniteLaw.expectation_mono
  intro a
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases hp : P a
  · rw [if_pos hp, if_pos (h a hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

/-- Off-`SlotStale` bound on `Level17Stale`: at most `66 * ((Nr + calls * Pcap + 1188) / 2^256)`. -/
theorem uniformLaw_offStale_level17Stale_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (Nr calls Pcap : Nat) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes)
    (hPriorLen : ∀ table, (priorReads table).length ≤ Nr)
    (hPatchLen : ∀ table, (earlierPatches table).length ≤ calls * Pcap)
    (hD_card : Nr + calls * Pcap < D.card)
    (hD_nodes : ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ D)
    (hD_leaves : ∀ table j pub replay before,
      info table = some (j, pub, replay, before) →
      ∀ q ∈ pub.openings, ∀ t : Fin 3,
        AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈ D)
    (hInfoCoh : ∀ table j pub replay before,
      info table = some (j, pub, replay, before) → LeafCoherent pub)
    (hInfoOpenLen : ∀ table j pub replay before,
      info table = some (j, pub, replay, before) → pub.openings.length ≤ 22)
    (hPriorLocal : ∀ table (a : ↥D) w, a.1 ∉ priorReads table →
      priorReads (Function.update table a w) = priorReads table)
    (hPatchLocal : ∀ table (a : ↥D) w, a.1 ∉ priorReads table →
      earlierPatches (Function.update table a w) = earlierPatches table)
    (hInfoLocal : ∀ table (a : ↥D) w, a.1 ∉ priorReads table →
      info (Function.update table a w) = info table) :
    let S := coreSlotSys D defaultState info priorReads earlierPatches
    expectation (uniformLaw (↥D → State))
      (fun table => PTOP.T1AssemblyPivot.indicator (¬ SlotStale S table ∧ Level17Stale info S defaultState table)) ≤
      (66 : ℚ) * ((Nr + calls * Pcap + 1188 : ℚ) / (2 : ℚ) ^ 256) := by
  let S := coreSlotSys D defaultState info priorReads earlierPatches
  have hA : AdaptiveSound Nr calls Pcap defaultState S :=
    core_adaptiveSound D Nr calls Pcap defaultState info priorReads earlierPatches
      hPriorLen hPatchLen hD_card hD_nodes hD_leaves hInfoCoh hInfoOpenLen
      hPriorLocal hPatchLocal hInfoLocal
  have hk16_val : k16.val = 16 := rfl
  let E_at : Fin pathsPerCall → (↥D → State) → Prop := fun p table =>
    S.nodeAddrAt defaultState table p k16 ∈
      S.priorSeen table ++ lowerAddrs S table 16 ++ peerNodeAddrs17 info S defaultState table p
  have hsingle : ∀ p : Fin pathsPerCall,
      expectation (uniformLaw (↥D → State))
        (fun table => PTOP.T1AssemblyPivot.indicator (¬ SlotStale S table ∧ E_at p table)) ≤
        ((Nr + calls * Pcap + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256 := by
    intro p
    refine uniformLaw_fresh_node_hit_cond_le hBytesInj D (Nr + calls * Pcap + 1188)
      (fun table => ¬ SlotStale S table) (E_at p)
      (fun table => ⟨S.childAddr table p k16, hA.hCarrier table p k16⟩)
      (fun table => S.sib table p k16)
      (fun table => S.side table p k16)
      (fun table => S.priorSeen table ++ lowerAddrs S table 16 ++ peerNodeAddrs17 info S defaultState table p)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- hLen
      intro table _
      simp only [List.length_append, CallSlotSystem.priorSeen]
      have h1 := hA.hPriorLen table
      have h2 := hA.hPatchLen table
      have h3 := lowerAddrs_length_le_1122 S table
      have h4 := peerNodeAddrs17_length_le info S defaultState table p
      omega
    · -- hFreshInv
      intro table w hns
      have hfu := hA.hFreshUpdate table w p k16 hns
      have hca_all : ∀ p' (h' : Fin levelsPerCall),
          S.childAddr (Function.update table ⟨S.childAddr table p k16, hA.hCarrier table p k16⟩ w) p' h' =
          S.childAddr table p' h' :=
        fun p' h' => hfu.2.2.2.1 p' h' (by have := h'.isLt; unfold levelsPerCall at this; omega)
      rw [slotStale_iff_of_update D S table _ hfu.1 hfu.2.1 hfu.2.2.1 hca_all]
      exact hns
    · -- hAddrInv
      intro table w hns
      exact Subtype.ext ((hA.hFreshUpdate table w p k16 hns).2.2.2.1 p k16 (le_refl _))
    · -- hSibInv
      intro table w hns
      exact (hA.hFreshUpdate table w p k16 hns).2.2.2.2.1
    · -- hSideInv
      intro table w hns
      exact (hA.hFreshUpdate table w p k16 hns).2.2.2.2.2.1
    · -- hTargetInv
      intro table w hns
      let a : ↥D := ⟨S.childAddr table p k16, hA.hCarrier table p k16⟩
      let t' := Function.update table a w
      have hfu := hA.hFreshUpdate table w p k16 hns
      have hca_all : ∀ p' (h' : Fin levelsPerCall), S.childAddr t' p' h' = S.childAddr table p' h' :=
        fun p' h' => hfu.2.2.2.1 p' h' (by have := h'.isLt; unfold levelsPerCall at this; omega)
      have hps : S.priorSeen t' = S.priorSeen table := by
        unfold CallSlotSystem.priorSeen; rw [hfu.1, hfu.2.1]
      have hlow : lowerAddrs S t' 16 = lowerAddrs S table 16 := by
        unfold lowerAddrs
        apply List.flatMap_congr; intro h _
        split_ifs
        · apply List.map_congr_left; intro p' _; exact hca_all p' h
        · rfl
      have ha_not_pr : a.1 ∉ priorReads table := by
        intro hmem
        exact hns ⟨16, le_refl _, Or.inl ⟨p, k16, rfl, List.mem_append_left _ hmem⟩⟩
      have hinfo_eq : info t' = info table := hInfoLocal table a w ha_not_pr
      have hsid17_eq : ∀ p', slotId17 info t' p' = slotId17 info table p' := by
        intro p'; unfold slotId17; rw [hinfo_eq]
      have hpeer : peerNodeAddrs17 info S defaultState t' p = peerNodeAddrs17 info S defaultState table p := by
        unfold peerNodeAddrs17
        apply List.filterMap_congr; intro p' _
        rw [hsid17_eq p', hsid17_eq p]
        split_ifs with hne
        · congr 1
          -- `slotId17 info table p' ≠ slotId17 info table p` implies `info table = some ...` with `0 < pub.openings.length`
          cases hinfo : info table with
          | none =>
            simp only [slotId17, hinfo] at hne; exact absurd rfl hne
          | some quad =>
            rcases quad with ⟨j, pub, replay, before⟩
            by_cases hpos : 0 < pub.openings.length
            · have hinfo' : info t' = some (j, pub, replay, before) := hinfo_eq.trans hinfo
              have hcoh := hInfoCoh table j pub replay before hinfo
              have hlen22 := hInfoOpenLen table j pub replay before hinfo
              let t_p : Fin 3 := pathTreeT p
              let o_p := opening (pub.openings[(p.val % 22) % pub.openings.length]'(Nat.mod_lt _ hpos)) t_p
              let pos_p := o_p.position / 2 ^ 16
              let t_q : Fin 3 := pathTreeT p'
              let o_q := opening (pub.openings[(p'.val % 22) % pub.openings.length]'(Nat.mod_lt _ hpos)) t_q
              let pos_q := o_q.position / 2 ^ 16
              have hslot17_ne : (t_q.val, o_q.position / 2 ^ 17) ≠ (t_p.val, o_p.position / 2 ^ 17) := by
                intro heq; apply hne
                simp only [slotId17, hinfo, hpos, ↓reduceDIte]
                have h1 := congrArg Prod.fst heq
                have h2 := congrArg Prod.snd heq
                exact congrArg₂ Nat.pair h1 h2
              have hslot16_ne : S.slotId table p' k16 ≠ S.slotId table p k16 := by
                intro heq; apply hslot17_ne
                dsimp only [S, coreSlotSys] at heq
                rw [hinfo] at heq; simp only [hpos, ↓reduceDIte] at heq
                have h1 := Nat.pair_eq_pair.mp heq
                have h2 := Nat.pair_eq_pair.mp h1.2
                have h2_eq : o_q.position / 2 ^ 16 = o_p.position / 2 ^ 16 := h2.2
                have hdiv : o_q.position / 2 ^ 17 = o_p.position / 2 ^ 17 := by
                  have e1 : o_q.position / 2 ^ 17 = (o_q.position / 2 ^ 16) / 2 := by
                    rw [Nat.div_div_eq_div_mul]; rfl
                  have e2 : o_p.position / 2 ^ 17 = (o_p.position / 2 ^ 16) / 2 := by
                    rw [Nat.div_div_eq_div_mul]; rfl
                  rw [e1, e2, h2_eq]
                exact Prod.ext h1.1 hdiv
              have hca_ne_a : S.childAddr table p' k16 ≠ a.1 := by
                intro heq
                exact hns ⟨16, le_refl _, Or.inr ⟨p, k16, rfl, p', k16, le_refl _, hslot16_ne.symm, heq.symm⟩⟩
              have havoid : ∀ (h' : Nat), h' ≤ 16 → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
                  q₀ ∈ pub.openings →
                  (t₀, h', (opening q₀ t₀).position / 2 ^ h') ≠ (t_p, 16, pos_p) →
                  treeNodeAddrT (tableLookup defaultState table) pub before h' t₀
                    ((opening q₀ t₀).position / 2 ^ h') ≠ a.1 := by
                intro h' hh' t₀ q₀ hq₀ hne_tup
                have hlt : h' < levelsPerCall := by unfold levelsPerCall; omega
                obtain ⟨p₀, hca₀, _, hsid₀⟩ := coreSlotSys_mkPath D defaultState info priorReads earlierPatches
                  table j pub replay before hinfo hcoh hlen22 t₀ q₀ hq₀
                rw [← hca₀ ⟨h', hlt⟩]
                have hsid_ne : S.slotId table p₀ ⟨h', hlt⟩ ≠ S.slotId table p k16 := by
                  intro heq; apply hne_tup
                  rw [hsid₀ ⟨h', hlt⟩] at heq
                  dsimp only [S, coreSlotSys] at heq
                  rw [hinfo] at heq; simp only [hpos, ↓reduceDIte] at heq
                  have h1 := Nat.pair_eq_pair.mp heq
                  have h2 := Nat.pair_eq_pair.mp h1.2
                  exact Prod.ext (Fin.ext h1.1) (Prod.ext h2.1 h2.2)
                intro heq
                exact hns ⟨16, le_refl _, Or.inr ⟨p, k16, rfl, p₀, ⟨h', hlt⟩, hh', hsid_ne.symm, heq.symm⟩⟩
              have hsib_ne_tup : (t_q, 16, sibIdxT pos_q) ≠ (t_p, 16, pos_p) := by
                intro heq; apply hslot17_ne
                have ht : t_q = t_p := congrArg Prod.fst heq
                have hp : sibIdxT pos_q = pos_p := congrArg (fun x => x.2.2) heq
                have hdiv : o_q.position / 2 ^ 17 = o_p.position / 2 ^ 17 := by
                  have e1 : o_q.position / 2 ^ 17 = pos_q / 2 := by
                    dsimp only [pos_q]; rw [Nat.div_div_eq_div_mul]; rfl
                  have e2 : o_p.position / 2 ^ 17 = pos_p / 2 := by
                    dsimp only [pos_p]; rw [Nat.div_div_eq_div_mul]; rfl
                  rw [e1, e2, ← sibIdxT_div_two pos_q, hp]
                exact Prod.ext (congrArg Fin.val ht) hdiv
              have hsib_eq : S.sib t' p' k16 = S.sib table p' k16 := by
                dsimp only [S, coreSlotSys]
                rw [hinfo', hinfo]; simp only [hpos, ↓reduceDIte]
                rw [tableLookup_updateT]
                exact treeValT_update_eq (tableLookup defaultState table) pub before a.1 w
                  t_p 16 pos_p 16 (le_refl _) havoid t_q (sibIdxT pos_q) hsib_ne_tup
              have hside_eq : S.side t' p' k16 = S.side table p' k16 := by
                dsimp only [S, coreSlotSys]; rw [hinfo_eq]
              unfold CallSlotSystem.nodeAddrAt
              rw [hca_all p' k16, hsib_eq, hside_eq, tableLookup_updateT]
              simp [Function.update, hca_ne_a]
            · simp only [slotId17, hinfo, hpos, ↓reduceDIte] at hne; exact absurd rfl hne
        · rfl
      rw [hps, hlow, hpeer]
    · -- hHit
      intro table _ he
      unfold E_at CallSlotSystem.nodeAddrAt tableLookup at he
      have hmemD : S.childAddr table p k16 ∈ D := hA.hCarrier table p k16
      simpa only [hmemD, dite_true] using he
  have hcov : ∀ table, (¬ SlotStale S table ∧ Level17Stale info S defaultState table) →
      ∃ p : Fin pathsPerCall, ¬ SlotStale S table ∧ E_at p table := by
    intro table ⟨hns, h17⟩
    rcases h17 with ⟨p, hmem⟩ | ⟨p₁, p₂, hne, heq⟩
    · exact ⟨p, hns, List.mem_append_left _ hmem⟩
    · refine ⟨p₁, hns, List.mem_append_right _ ?_⟩
      unfold peerNodeAddrs17
      refine List.mem_filterMap.mpr ⟨p₂, List.mem_finRange p₂, ?_⟩
      rw [if_pos hne.symm, heq]
  calc expectation (uniformLaw (↥D → State))
        (fun table => PTOP.T1AssemblyPivot.indicator (¬ SlotStale S table ∧ Level17Stale info S defaultState table))
      ≤ expectation (uniformLaw (↥D → State))
          (fun table => PTOP.T1AssemblyPivot.indicator (∃ p : Fin pathsPerCall, ¬ SlotStale S table ∧ E_at p table)) :=
        exp_ind_mono _ _ _ hcov
    _ ≤ ∑ p : Fin pathsPerCall, expectation (uniformLaw (↥D → State))
          (fun table => PTOP.T1AssemblyPivot.indicator (¬ SlotStale S table ∧ E_at p table)) :=
        exp_fin_exists_le _ _
    _ ≤ ∑ _p : Fin pathsPerCall, (((Nr + calls * Pcap + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256) :=
        Finset.sum_le_sum (fun p _ => hsingle p)
    _ = (66 : ℚ) * ((Nr + calls * Pcap + 1188 : ℚ) / (2 : ℚ) ^ 256) := by
        have hc : (Finset.univ : Finset (Fin pathsPerCall)).card = 66 := by
          rw [Finset.card_univ, Fintype.card_fin]; rfl
        simp only [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Off-`SlotStale`, off-`Level17Stale` bound on `TopBad` (the 3 top patches):
at most `3 * ((Nr + calls * Pcap + 1190) / 2^256)`. -/
theorem uniformLaw_allTreeFresh_topBad_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (Nr calls Pcap : Nat) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes)
    (hPriorLen : ∀ table, (priorReads table).length ≤ Nr)
    (hPatchLen : ∀ table, (earlierPatches table).length ≤ calls * Pcap)
    (hD_card : Nr + calls * Pcap < D.card)
    (hD_nodes : ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ D)
    (hD_leaves : ∀ table j pub replay before,
      info table = some (j, pub, replay, before) →
      ∀ q ∈ pub.openings, ∀ t : Fin 3,
        AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈ D)
    (hInfoBounded : ∀ table j pub replay before,
      info table = some (j, pub, replay, before) →
      ∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX)
    (hInfoCoh : ∀ table j pub replay before,
      info table = some (j, pub, replay, before) → LeafCoherent pub)
    (hInfoOpenLen : ∀ table j pub replay before,
      info table = some (j, pub, replay, before) → pub.openings.length ≤ 22)
    (hPriorLocal : ∀ table (a : ↥D) w, a.1 ∉ priorReads table →
      priorReads (Function.update table a w) = priorReads table)
    (hPatchLocal : ∀ table (a : ↥D) w, a.1 ∉ priorReads table →
      earlierPatches (Function.update table a w) = earlierPatches table)
    (hInfoLocal : ∀ table (a : ↥D) w, a.1 ∉ priorReads table →
      info (Function.update table a w) = info table) :
    let S := coreSlotSys D defaultState info priorReads earlierPatches
    expectation (uniformLaw (↥D → State))
      (fun table => PTOP.T1AssemblyPivot.indicator
        (AllTreeFresh info S defaultState table ∧ TopBad info S defaultState table)) ≤
      (3 : ℚ) * ((Nr + calls * Pcap + 1190 : ℚ) / (2 : ℚ) ^ 256) := by
  let S := coreSlotSys D defaultState info priorReads earlierPatches
  have hA : AdaptiveSound Nr calls Pcap defaultState S :=
    core_adaptiveSound D Nr calls Pcap defaultState info priorReads earlierPatches
      hPriorLen hPatchLen hD_card hD_nodes hD_leaves hInfoCoh hInfoOpenLen
      hPriorLocal hPatchLocal hInfoLocal
  have hNodeMemD : ∀ table (p : Fin pathsPerCall) (h : Fin levelsPerCall),
      S.nodeAddrAt defaultState table p h ∈ D := by
    intro table p h
    unfold CallSlotSystem.nodeAddrAt
    split_ifs <;> exact hD_nodes _ _
  let otherTop : Fin 3 → (↥D → State) → List Bytes := fun t table =>
    ((List.finRange 3).filter (fun t' => decide (t' ≠ t))).map (topAddrAt defaultState info table)
  let targetAt : Fin 3 → (↥D → State) → List Bytes := fun t table =>
    S.priorSeen table ++ lowerAddrs S table 16 ++ level17Addrs S defaultState table ++ otherTop t table
  let FreshPub : (↥D → State) → Prop := fun table =>
    AllTreeFresh info S defaultState table ∧
      ∃ j pub replay before, info table = some (j, pub, replay, before) ∧ 0 < pub.openings.length
  let TopHitAt : Fin 3 → (↥D → State) → Prop := fun t table =>
    topAddrAt defaultState info table t ∈ targetAt t table
  have hsingle : ∀ t : Fin 3,
      expectation (uniformLaw (↥D → State))
        (fun table => PTOP.T1AssemblyPivot.indicator (FreshPub table ∧ TopHitAt t table)) ≤
        ((Nr + calls * Pcap + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256 := by
    intro t
    let p_t : Fin pathsPerCall := ⟨t.val * 22, by unfold pathsPerCall; have := t.isLt; omega⟩
    let addrOf : (↥D → State) → ↥D := fun table =>
      ⟨S.nodeAddrAt defaultState table p_t k16, hNodeMemD table p_t k16⟩
    let sideOf : (↥D → State) → Bool := fun table =>
      match info table with
      | none => true
      | some (_, pub, _, _) =>
        if hpos : 0 < pub.openings.length then
          decide ((opening (pub.openings[0]'hpos) t).position / 2 ^ 17 = 0)
        else true
    let sibOf : (↥D → State) → State := fun table =>
      match info table with
      | none => 0
      | some (_, pub, _, before) =>
        if hpos : 0 < pub.openings.length then
          treeValT (tableLookup defaultState table) pub before 17 t
            (1 - (opening (pub.openings[0]'hpos) t).position / 2 ^ 17)
        else 0
    -- Key invariance helper under `t' = Function.update table (addrOf table) w` when `FreshPub table`
    have hinv_core : ∀ (table : ↥D → State) (w : State), FreshPub table →
        let a := addrOf table
        let t' := Function.update table a w
        priorReads t' = priorReads table ∧
        earlierPatches t' = earlierPatches table ∧
        info t' = info table ∧
        (∀ p' h', S.slotId t' p' h' = S.slotId table p' h') ∧
        (∀ p' h', S.childAddr t' p' h' = S.childAddr table p' h') ∧
        (∀ p' h', S.sib t' p' h' = S.sib table p' h') ∧
        (∀ p' h', S.side t' p' h' = S.side table p' h') ∧
        (∀ p' h', S.nodeAddrAt defaultState t' p' h' = S.nodeAddrAt defaultState table p' h') ∧
        sibOf t' = sibOf table ∧
        sideOf t' = sideOf table ∧
        (∀ t1 : Fin 3, t1 ≠ t → topAddrAt defaultState info t' t1 = topAddrAt defaultState info table t1) := by
      intro table w ⟨⟨hns, hn17⟩, j, pub, replay, before, hinfo, hpos⟩
      let a := addrOf table
      let t' := Function.update table a w
      have ha_not_seen_low : a.1 ∉ S.priorSeen table ++ lowerAddrs S table 16 := by
        intro hmem; exact hn17 (Or.inl ⟨p_t, hmem⟩)
      have ha_not_pr : a.1 ∉ priorReads table :=
        fun hm => ha_not_seen_low (List.mem_append_left _ (List.mem_append_left _ hm))
      have hpr_eq : priorReads t' = priorReads table := hPriorLocal table a w ha_not_pr
      have hep_eq : earlierPatches t' = earlierPatches table := hPatchLocal table a w ha_not_pr
      have hinfo_eq : info t' = info table := hInfoLocal table a w ha_not_pr
      have hinfo' : info t' = some (j, pub, replay, before) := hinfo_eq.trans hinfo
      have hcoh := hInfoCoh table j pub replay before hinfo
      have hlen22 := hInfoOpenLen table j pub replay before hinfo
      have hpt_tree : pathTreeT p_t = t := by
        apply Fin.ext; dsimp only [pathTreeT, p_t]; omega
      have hpt_mod : (p_t.val % 22) % pub.openings.length = 0 := by
        have : p_t.val % 22 = 0 := by dsimp only [p_t]; omega
        rw [this, Nat.zero_mod]
      let q0 := pub.openings[0]'hpos
      let b_t := (opening q0 t).position / 2 ^ 17
      have hsid17_pt : slotId17 info table p_t = Nat.pair t.val b_t := by
        simp only [slotId17, hinfo, hpos, ↓reduceDIte, hpt_tree, hpt_mod, b_t, q0]
      -- `treeNodeAddrT` at every `(h' ≤ 17, t₀, q₀)` with `(t₀, h', pos / 2^h') ≠ (t, 17, b_t)` avoids `a.1`
      have havoid17_clean : ∀ (h' : Nat), h' ≤ 17 → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
          q₀ ∈ pub.openings →
          (t₀, h', (opening q₀ t₀).position / 2 ^ h') ≠ (t, 17, b_t) →
          treeNodeAddrT (tableLookup defaultState table) pub before h' t₀
            ((opening q₀ t₀).position / 2 ^ h') ≠ a.1 := by
        intro h' hh' t₀ q₀ hq₀ hne_tup
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hq₀
        have hidx22 : idx < 22 := lt_of_lt_of_le hidx_lt hlen22
        let p₀ : Fin pathsPerCall := ⟨t₀.val * 22 + idx, by unfold pathsPerCall; have := t₀.isLt; omega⟩
        have ht₀_eq : pathTreeT p₀ = t₀ := by apply Fin.ext; dsimp [pathTreeT, p₀]; omega
        have hmod₀ : (p₀.val % 22) % pub.openings.length = idx := by
          have : p₀.val % 22 = idx := by dsimp [p₀]; omega
          rw [this, Nat.mod_eq_of_lt hidx_lt]
        have hq₀_get : pub.openings[(p₀.val % 22) % pub.openings.length]'(Nat.mod_lt _ hpos) = q₀ := by
          simpa [hmod₀] using hidx_eq
        by_cases hlt17 : h' < 17
        · have hfin : h' < levelsPerCall := by unfold levelsPerCall; omega
          obtain ⟨p₁, hca₁, _, _⟩ := coreSlotSys_mkPath D defaultState info priorReads earlierPatches
            table j pub replay before hinfo hcoh hlen22 t₀ q₀ hq₀
          rw [← hca₁ ⟨h', hfin⟩]
          intro heq
          exact ha_not_seen_low (List.mem_append_right _ (heq ▸ mem_lowerAddrs_16 S table p₁ ⟨h', hfin⟩))
        · have heq17 : h' = 17 := by omega
          subst heq17
          have hna₀ : S.nodeAddrAt defaultState table p₀ k16 =
              treeNodeAddrT (tableLookup defaultState table) pub before 17 t₀ ((opening q₀ t₀).position / 2 ^ 17) := by
            have hca16 : S.childAddr table p₀ k16 =
                treeNodeAddrT (tableLookup defaultState table) pub before 16 t₀ ((opening q₀ t₀).position / 2 ^ 16) := by
              have hfin_eq : (⟨p₀.val / 22, by have := p₀.isLt; unfold pathsPerCall at this; omega⟩ : Fin 3) = t₀ := ht₀_eq
              dsimp only [S, coreSlotSys]
              simp only [hinfo, hpos, ↓reduceDIte, hfin_eq, hq₀_get]
              exact recChildAddrT_eq_treeNodeAddr defaultState table pub before t₀ q₀ hq₀ hcoh 16 k16.isLt
            unfold CallSlotSystem.nodeAddrAt
            rw [hca16]
            have htv16 := treeValT_eq_lookup_treeNodeAddr (tableLookup defaultState table) pub before hcoh t₀ q₀ hq₀ 16
            rw [← htv16]
            have hfin_eq : (⟨p₀.val / 22, by have := p₀.isLt; unfold pathsPerCall at this; omega⟩ : Fin 3) = t₀ := ht₀_eq
            have hsib16 : S.sib table p₀ k16 =
                treeValT (tableLookup defaultState table) pub before 16 t₀ (sibIdxT ((opening q₀ t₀).position / 2 ^ 16)) := by
              dsimp only [S, coreSlotSys]; simp only [hinfo, hpos, ↓reduceDIte, hfin_eq, hq₀_get]; rfl
            have hside16 : S.side table p₀ k16 = decide (((opening q₀ t₀).position / 2 ^ 16) % 2 = 0) := by
              dsimp only [S, coreSlotSys]; simp only [hinfo, hpos, ↓reduceDIte, hfin_eq, hq₀_get]; rfl
            rw [hsib16, hside16]
            dsimp only [treeNodeAddrT]
            have he17 : (opening q₀ t₀).position / 2 ^ 16 / 2 = (opening q₀ t₀).position / 2 ^ 17 := by
              rw [Nat.div_div_eq_div_mul]; rfl
            by_cases hev : ((opening q₀ t₀).position / 2 ^ 16) % 2 = 0
            · simp only [hev, decide_true, ↓reduceIte, sibIdxT]
              have h0 : 2 * ((opening q₀ t₀).position / 2 ^ 17) = (opening q₀ t₀).position / 2 ^ 16 := by omega
              have h1 : 2 * ((opening q₀ t₀).position / 2 ^ 17) + 1 = (opening q₀ t₀).position / 2 ^ 16 + 1 := by omega
              rw [h1, h0]
            · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte, sibIdxT]
              have h0 : 2 * ((opening q₀ t₀).position / 2 ^ 17) = (opening q₀ t₀).position / 2 ^ 16 - 1 := by omega
              have h1 : 2 * ((opening q₀ t₀).position / 2 ^ 17) + 1 = (opening q₀ t₀).position / 2 ^ 16 := by omega
              rw [h1, h0]
          rw [← hna₀]
          intro heq
          have hsid0_ne : slotId17 info table p₀ ≠ slotId17 info table p_t := by
            rw [hsid17_pt]
            simp only [slotId17, hinfo, hpos, ↓reduceDIte, ht₀_eq, hq₀_get]
            intro hpeq
            have h1 := Nat.pair_eq_pair.mp hpeq
            exact hne_tup (Prod.ext (Fin.ext h1.1) (Prod.ext rfl h1.2))
          exact hn17 (Or.inr ⟨p₀, p_t, hsid0_ne, heq⟩)
      have htv_eq_17 : ∀ (l : Nat), l ≤ 17 → ∀ (t₁ : Fin 3) (pos' : Nat),
          (t₁, l, pos') ≠ (t, 17, b_t) →
          treeValT (tableLookup defaultState t') pub before l t₁ pos' =
            treeValT (tableLookup defaultState table) pub before l t₁ pos' := by
        intro l hl t₁ pos' hne_tup
        rw [tableLookup_updateT]
        exact treeValT_update_eq (tableLookup defaultState table) pub before a.1 w t 17 b_t l hl
          (fun h' hh' => havoid17_clean h' (Nat.le_trans hh' hl)) t₁ pos' hne_tup
      have htv_eq_le16 : ∀ (l : Nat), l ≤ 16 → ∀ (t₁ : Fin 3) (pos' : Nat),
          treeValT (tableLookup defaultState t') pub before l t₁ pos' =
            treeValT (tableLookup defaultState table) pub before l t₁ pos' :=
        fun l hl t₁ pos' => htv_eq_17 l (by omega) t₁ pos' (by intro h; have := congrArg (fun x => x.2.1) h; dsimp only at this; omega)
      have hsid_eq : ∀ p' h', S.slotId t' p' h' = S.slotId table p' h' := by
        intro p' h'; dsimp only [S, coreSlotSys]; rw [hinfo_eq]
      have hside_eq : ∀ p' h', S.side t' p' h' = S.side table p' h' := by
        intro p' h'; dsimp only [S, coreSlotSys]; rw [hinfo_eq]
      have hsib_eq : ∀ p' (h' : Fin levelsPerCall), S.sib t' p' h' = S.sib table p' h' := by
        intro p' h'
        dsimp only [S, coreSlotSys]
        rw [hinfo', hinfo]; simp only [hpos, ↓reduceDIte]
        exact htv_eq_le16 h'.val (by have := h'.isLt; unfold levelsPerCall at this; omega) _ _
      have hca_eq : ∀ p' (h' : Fin levelsPerCall), S.childAddr t' p' h' = S.childAddr table p' h' := by
        intro p' ⟨m, hm⟩
        induction m with
        | zero =>
          dsimp only [S, coreSlotSys]; rw [hinfo', hinfo]; simp only [hpos, ↓reduceDIte, recChildAddrT]
        | succ m ih =>
          have hprev := ih (by omega)
          have hne_a : S.childAddr table p' ⟨m, by omega⟩ ≠ a.1 := fun heq =>
            ha_not_seen_low (List.mem_append_right _ (heq ▸ mem_lowerAddrs_16 S table p' ⟨m, by omega⟩))
          have hstep : ∀ tb, info tb = some (j, pub, replay, before) →
              S.childAddr tb p' ⟨m + 1, hm⟩ = S.nodeAddrAt defaultState tb p' ⟨m, by omega⟩ := by
            intro tb htb
            dsimp only [S, coreSlotSys, CallSlotSystem.nodeAddrAt]
            simp only [htb, hpos, ↓reduceDIte, recChildAddrT]
          rw [hstep t' hinfo', hstep table hinfo]
          unfold CallSlotSystem.nodeAddrAt
          rw [hprev, hsib_eq p' ⟨m, by omega⟩, hside_eq p' ⟨m, by omega⟩, tableLookup_updateT]
          simp [Function.update, hne_a]
      have hna_eq : ∀ p' (h' : Fin levelsPerCall),
          S.nodeAddrAt defaultState t' p' h' = S.nodeAddrAt defaultState table p' h' := by
        intro p' h'
        have hne_a : S.childAddr table p' h' ≠ a.1 := fun heq =>
          ha_not_seen_low (List.mem_append_right _ (heq ▸ mem_lowerAddrs_16 S table p' h'))
        unfold CallSlotSystem.nodeAddrAt
        rw [hca_eq p' h', hsib_eq p' h', hside_eq p' h', tableLookup_updateT]
        simp [Function.update, hne_a]
      have hsibOf_eq : sibOf t' = sibOf table := by
        dsimp only [sibOf]
        rw [hinfo', hinfo]; simp only [hpos, ↓reduceDIte]
        have hbt_lt : b_t < 2 := by
          have hb := hInfoBounded table j pub replay before hinfo t (opening q0 t).position
            (List.mem_map.mpr ⟨q0, List.getElem_mem hpos, rfl⟩)
          unfold b_t treeHeightX at *; omega
        have hne_sib : (t, 17, 1 - b_t) ≠ (t, 17, b_t) := by
          intro h; have := congrArg (fun x => x.2.2) h; dsimp only at this; omega
        exact htv_eq_17 17 (le_refl _) t (1 - b_t) hne_sib
      have hsideOf_eq : sideOf t' = sideOf table := by
        dsimp only [sideOf]; rw [hinfo_eq]
      have hother_eq : ∀ t1 : Fin 3, t1 ≠ t →
          topAddrAt defaultState info t' t1 = topAddrAt defaultState info table t1 := by
        intro t1 ht1
        unfold topAddrAt
        rw [hinfo', hinfo]; simp only [hpos, ↓reduceIte]
        have h0 := htv_eq_17 17 (le_refl _) t1 0 (fun h => ht1 (congrArg Prod.fst h))
        have h1 := htv_eq_17 17 (le_refl _) t1 1 (fun h => ht1 (congrArg Prod.fst h))
        rw [h0, h1]
      exact ⟨hpr_eq, hep_eq, hinfo_eq, hsid_eq, hca_eq, hsib_eq, hside_eq, hna_eq,
        hsibOf_eq, hsideOf_eq, hother_eq⟩
    refine uniformLaw_fresh_node_hit_cond_le hBytesInj D (Nr + calls * Pcap + 1190)
      FreshPub (TopHitAt t) addrOf sibOf sideOf (targetAt t) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- hLen
      intro table _
      simp only [targetAt, otherTop, List.length_append, CallSlotSystem.priorSeen]
      have h1 := hA.hPriorLen table
      have h2 := hA.hPatchLen table
      have h3 := lowerAddrs_length_le_1122 S table
      have h4 := level17Addrs_length S defaultState table
      have h5 := otherTopAddrs_length_le defaultState info table t
      omega
    · -- hFreshInv
      intro table w hf
      obtain ⟨hpr, hep, hinf, hsid, hca, _, _, hna, _, _, _⟩ := hinv_core table w hf
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [slotStale_iff_of_update D S table _ hpr hep hsid hca]; exact hf.1.1
      · intro h17'
        apply hf.1.2
        have hps : S.priorSeen (Function.update table (addrOf table) w) = S.priorSeen table := by
          unfold CallSlotSystem.priorSeen; dsimp only [S, coreSlotSys]; rw [hpr, hep]
        have hlow : lowerAddrs S (Function.update table (addrOf table) w) 16 = lowerAddrs S table 16 := by
          unfold lowerAddrs; apply List.flatMap_congr; intro h _
          split_ifs
          · apply List.map_congr_left; intro p' _; exact hca p' h
          · rfl
        have hsid17 : ∀ p', slotId17 info (Function.update table (addrOf table) w) p' = slotId17 info table p' := by
          intro p'; unfold slotId17; rw [hinf]
        rcases h17' with ⟨p', hm⟩ | ⟨p₁, p₂, hne, heq⟩
        · rw [hna, hps, hlow] at hm; exact Or.inl ⟨p', hm⟩
        · rw [hsid17, hsid17] at hne; rw [hna, hna] at heq; exact Or.inr ⟨p₁, p₂, hne, heq⟩
      · obtain ⟨j, pub, replay, before, hinfo, hpos⟩ := hf.2
        exact ⟨j, pub, replay, before, hinf.trans hinfo, hpos⟩
    · -- hAddrInv
      intro table w hf
      exact Subtype.ext ((hinv_core table w hf).2.2.2.2.2.2.2.1 p_t k16)
    · -- hSibInv
      intro table w hf
      exact (hinv_core table w hf).2.2.2.2.2.2.2.2.1
    · -- hSideInv
      intro table w hf
      exact (hinv_core table w hf).2.2.2.2.2.2.2.2.2.1
    · -- hTargetInv
      intro table w hf
      obtain ⟨hpr, hep, _, _, hca, _, _, hna, _, _, hoth⟩ := hinv_core table w hf
      have hps : S.priorSeen (Function.update table (addrOf table) w) = S.priorSeen table := by
        unfold CallSlotSystem.priorSeen; dsimp only [S, coreSlotSys]; rw [hpr, hep]
      have hlow : lowerAddrs S (Function.update table (addrOf table) w) 16 = lowerAddrs S table 16 := by
        unfold lowerAddrs; apply List.flatMap_congr; intro h _
        split_ifs
        · apply List.map_congr_left; intro p' _; exact hca p' h
        · rfl
      have hl17 : level17Addrs S defaultState (Function.update table (addrOf table) w) =
          level17Addrs S defaultState table := by
        unfold level17Addrs; apply List.map_congr_left; intro p' _; exact hna p' k16
      have hother : otherTop t (Function.update table (addrOf table) w) = otherTop t table := by
        unfold otherTop
        apply List.map_congr_left; intro t1 ht1
        have hne : t1 ≠ t := of_decide_eq_true (List.mem_filter.mp ht1).2
        exact hoth t1 hne
      dsimp only [targetAt]
      rw [hps, hlow, hl17, hother]
    · -- hHit
      intro table hf hhit
      obtain ⟨j, pub, replay, before, hinfo, hpos⟩ := hf.2
      have hcoh := hInfoCoh table j pub replay before hinfo
      have hlen22 := hInfoOpenLen table j pub replay before hinfo
      let q0 := pub.openings[0]'hpos
      have hq0_mem : q0 ∈ pub.openings := List.getElem_mem hpos
      let b_t := (opening q0 t).position / 2 ^ 17
      have hbt_lt : b_t < 2 := by
        have hb := hInfoBounded table j pub replay before hinfo t (opening q0 t).position
          (List.mem_map.mpr ⟨q0, hq0_mem, rfl⟩)
        unfold b_t treeHeightX at *; omega
      have hpt_tree : pathTreeT p_t = t := by apply Fin.ext; dsimp only [pathTreeT, p_t]; omega
      have hpt_mod : (p_t.val % 22) % pub.openings.length = 0 := by
        have : p_t.val % 22 = 0 := by dsimp only [p_t]; omega
        rw [this, Nat.zero_mod]
      have hna_pt : S.nodeAddrAt defaultState table p_t k16 =
          treeNodeAddrT (tableLookup defaultState table) pub before 17 t b_t := by
        have hfin_eq : (⟨p_t.val / 22, by have := p_t.isLt; unfold pathsPerCall at this; omega⟩ : Fin 3) = t := hpt_tree
        have hca16 : S.childAddr table p_t k16 =
            treeNodeAddrT (tableLookup defaultState table) pub before 16 t ((opening q0 t).position / 2 ^ 16) := by
          dsimp only [S, coreSlotSys]
          simp only [hinfo, hpos, ↓reduceDIte, hfin_eq, hpt_mod]
          exact recChildAddrT_eq_treeNodeAddr defaultState table pub before t q0 hq0_mem hcoh 16 k16.isLt
        unfold CallSlotSystem.nodeAddrAt
        rw [hca16]
        have htv16 := treeValT_eq_lookup_treeNodeAddr (tableLookup defaultState table) pub before hcoh t q0 hq0_mem 16
        rw [← htv16]
        have hsib16 : S.sib table p_t k16 =
            treeValT (tableLookup defaultState table) pub before 16 t (sibIdxT ((opening q0 t).position / 2 ^ 16)) := by
          dsimp only [S, coreSlotSys]; simp only [hinfo, hpos, ↓reduceDIte, hfin_eq, hpt_mod]; rfl
        have hside16 : S.side table p_t k16 = decide (((opening q0 t).position / 2 ^ 16) % 2 = 0) := by
          dsimp only [S, coreSlotSys]; simp only [hinfo, hpos, ↓reduceDIte, hfin_eq, hpt_mod]; rfl
        rw [hsib16, hside16]
        dsimp only [treeNodeAddrT]
        have he17 : (opening q0 t).position / 2 ^ 16 / 2 = b_t := by
          dsimp only [b_t]; rw [Nat.div_div_eq_div_mul]; rfl
        by_cases hev : ((opening q0 t).position / 2 ^ 16) % 2 = 0
        · simp only [hev, decide_true, ↓reduceIte, sibIdxT]
          have h0 : 2 * b_t = (opening q0 t).position / 2 ^ 16 := by omega
          have h1 : 2 * b_t + 1 = (opening q0 t).position / 2 ^ 16 + 1 := by omega
          rw [h1, h0]
        · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte, sibIdxT]
          have h0 : 2 * b_t = (opening q0 t).position / 2 ^ 16 - 1 := by omega
          have h1 : 2 * b_t + 1 = (opening q0 t).position / 2 ^ 16 := by omega
          rw [h1, h0]
      have hval_bt : treeValT (tableLookup defaultState table) pub before 17 t b_t = table (addrOf table) := by
        have htv := treeValT_eq_lookup_treeNodeAddr (tableLookup defaultState table) pub before hcoh t q0 hq0_mem 17
        rw [htv, ← hna_pt]
        unfold tableLookup
        exact dif_pos (addrOf table).2
      have htop_eq : topAddrAt defaultState info table t =
          if sideOf table then AspisRR.BlitzB2cW2.node (table (addrOf table)) (sibOf table)
          else AspisRR.BlitzB2cW2.node (sibOf table) (table (addrOf table)) := by
        simp only [topAddrAt, sideOf, sibOf, hinfo, hpos, ↓reduceDIte, ↓reduceIte]
        have hbt_cases : b_t = 0 ∨ b_t = 1 := by omega
        rcases hbt_cases with h0 | h1
        · have h0' : (opening (pub.openings[0]'hpos) t).position / 2 ^ 17 = 0 := h0
          simp only [h0', decide_true, ↓reduceIte, Nat.sub_zero]
          rw [← h0, hval_bt]
        · have h1' : (opening (pub.openings[0]'hpos) t).position / 2 ^ 17 = 1 := h1
          simp only [h1', show ¬ (1 = 0) by decide, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_self]
          rw [← h1, hval_bt]
      rw [← htop_eq]
      exact hhit
  have hcov : ∀ table, (AllTreeFresh info S defaultState table ∧ TopBad info S defaultState table) →
      ∃ t : Fin 3, FreshPub table ∧ TopHitAt t table := by
    intro table ⟨haf, j, pub, replay, before, hinfo, hpos, hbad⟩
    rcases hbad with ⟨t, hm⟩ | ⟨t₁, t₂, hne, heq⟩
    · exact ⟨t, ⟨haf, j, pub, replay, before, hinfo, hpos⟩, List.mem_append_left _ hm⟩
    · refine ⟨t₁, ⟨haf, j, pub, replay, before, hinfo, hpos⟩, List.mem_append_right _ ?_⟩
      refine List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨List.mem_finRange t₂, decide_eq_true hne.symm⟩, heq.symm⟩
  calc expectation (uniformLaw (↥D → State))
        (fun table => PTOP.T1AssemblyPivot.indicator
          (AllTreeFresh info S defaultState table ∧ TopBad info S defaultState table))
      ≤ expectation (uniformLaw (↥D → State))
          (fun table => PTOP.T1AssemblyPivot.indicator (∃ t : Fin 3, FreshPub table ∧ TopHitAt t table)) :=
        exp_ind_mono _ _ _ hcov
    _ ≤ ∑ t : Fin 3, expectation (uniformLaw (↥D → State))
          (fun table => PTOP.T1AssemblyPivot.indicator (FreshPub table ∧ TopHitAt t table)) :=
        exp_fin_exists_le _ _
    _ ≤ ∑ _t : Fin 3, (((Nr + calls * Pcap + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256) :=
        Finset.sum_le_sum (fun t _ => hsingle t)
    _ = (3 : ℚ) * ((Nr + calls * Pcap + 1190 : ℚ) / (2 : ℚ) ^ 256) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

end CoreBounds

/-! ### 5. Deterministic bridge: under `AllTreeFresh`, actual `execute K` matches raw `tableLookup` -/

theorem topPatches_drop_implies_topBad
    (D : Finset Bytes) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes)
    (table : ↥D → State)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (replay : List (Bytes × State)) (before : TreeReader)
    (hinfo : info table = some (j, pub, replay, before))
    (hpos : 0 < pub.openings.length)
    (hD_nodes : ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ D)
    (hD_leaves : ∀ q ∈ pub.openings, ∀ t : Fin 3,
      AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
        (opening q t).leaf.payload (opening q t).leaf.salt ∈ D)
    (hBounded : ∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX)
    (hCoh : LeafCoherent pub)
    (hOpenLen : pub.openings.length ≤ 22)
    (K : Bytes → State)
    (hK_agree : ∀ a ∈ D, a ∉ earlierPatches table → K a = tableLookup defaultState table a)
    (haf : AllTreeFresh info (coreSlotSys D defaultState info priorReads earlierPatches) defaultState table)
    (hdrop :
      (∃ z ∈ topPatches (execute K (treeTasks pub) before).1,
        z.1 ∈ (coreSlotSys D defaultState info priorReads earlierPatches).priorSeen table ∨
        z.1 ∈ ((execute K (treeTasks pub) before).2.map Prod.snd).map Prod.fst) ∨
      ¬ ((topPatches (execute K (treeTasks pub) before).1).map Prod.fst).Nodup) :
    TopBad info (coreSlotSys D defaultState info priorReads earlierPatches) defaultState table := by
  let S := coreSlotSys D defaultState info priorReads earlierPatches
  -- Under `AllTreeFresh`, `K` agrees with `tableLookup defaultState table` on EVERY opened node at levels `0 .. 17`
  have hK_eq_raw : ∀ (h' : Nat), h' ≤ 17 → ∀ (t₁ : Fin 3) (q₁ : PVSim.Causal.QueryOpening8),
      q₁ ∈ pub.openings →
      K (treeNodeAddrT (tableLookup defaultState table) pub before h' t₁ ((opening q₁ t₁).position / 2 ^ h')) =
      tableLookup defaultState table
        (treeNodeAddrT (tableLookup defaultState table) pub before h' t₁ ((opening q₁ t₁).position / 2 ^ h')) := by
    intro h' hh' t₁ q₁ hq₁
    obtain ⟨p₁, hca₁, hna₁, _⟩ := coreSlotSys_mkPath D defaultState info priorReads earlierPatches
      table j pub replay before hinfo hCoh hOpenLen t₁ q₁ hq₁
    have ha_D : treeNodeAddrT (tableLookup defaultState table) pub before h' t₁
        ((opening q₁ t₁).position / 2 ^ h') ∈ D := by
      cases h' with
      | zero =>
        simp only [treeNodeAddrT, Nat.pow_zero, Nat.div_one]
        rw [pubLeafAddrAtT_eq_of_coherent pub hCoh t₁ q₁ hq₁]
        exact hD_leaves q₁ hq₁ t₁
      | succ m => exact hD_nodes _ _
    have ha_not_ep : treeNodeAddrT (tableLookup defaultState table) pub before h' t₁
        ((opening q₁ t₁).position / 2 ^ h') ∉ earlierPatches table := by
      by_cases hlt17 : h' < 17
      · have hfin : h' < levelsPerCall := by unfold levelsPerCall; omega
        rw [← hca₁ ⟨h', hfin⟩]
        intro hmem
        exact haf.1 ⟨h', by unfold childLevelsPerCall; omega, Or.inl ⟨p₁, ⟨h', hfin⟩, rfl, List.mem_append_right _ hmem⟩⟩
      · have heq17 : h' = 17 := by omega
        subst heq17
        have hna16 : S.nodeAddrAt defaultState table p₁ k16 =
            treeNodeAddrT (tableLookup defaultState table) pub before 17 t₁ ((opening q₁ t₁).position / 2 ^ 17) :=
          hna₁ k16
        rw [← hna16]
        intro hmem
        exact haf.2 (Or.inl ⟨p₁, List.mem_append_left _ (List.mem_append_right _ hmem)⟩)
    exact hK_agree _ ha_D ha_not_ep
  have htv_eq : ∀ (l : Nat), l ≤ 17 → ∀ (t₁ : Fin 3) (pos : Nat),
      treeValT K pub before l t₁ pos = treeValT (tableLookup defaultState table) pub before l t₁ pos :=
    fun l hl t₁ pos =>
      treeValT_agree_up_to K (tableLookup defaultState table) pub before l
        (fun h' hh' => hK_eq_raw h' (Nat.le_trans hh' hl)) t₁ pos
  -- Every topPatch address equals `topAddrAt defaultState info table t`
  have htop_eq : ∀ t : Fin 3,
      let l := treeSlot t (treeHeightX - 1) 0
      let r := treeSlot t (treeHeightX - 1) 1
      AspisRR.Fixed.nodeAddress
        ((execute K (treeTasks pub) before).1 l.1 l.2)
        ((execute K (treeTasks pub) before).1 r.1 r.2) =
      topAddrAt defaultState info table t := by
    intro t
    have h0 := execute_treeSlot_eq_treeValT K before pub hBounded hCoh 17
      (by unfold treeHeightX; omega) t 0 (by unfold PModel.width treeHeightX; decide)
    have h1 := execute_treeSlot_eq_treeValT K before pub hBounded hCoh 17
      (by unfold treeHeightX; omega) t 1 (by unfold PModel.width treeHeightX; decide)
    unfold topAddrAt
    rw [hinfo]; simp only [hpos, ↓reduceIte]
    change AspisRR.BlitzB2cW2.node
      ((execute K (treeTasks pub) before).1 (treeSlot t 17 0).1 (treeSlot t 17 0).2)
      ((execute K (treeTasks pub) before).1 (treeSlot t 17 1).1 (treeSlot t 17 1).2) = _
    rw [h0, h1, htv_eq 17 (le_refl _), htv_eq 17 (le_refl _)]
  -- Every tree-read address belongs to `lowerAddrs S table 16 ++ level17Addrs S defaultState table`
  have htree_sub : ∀ a ∈ ((execute K (treeTasks pub) before).2.map Prod.snd).map Prod.fst,
      a ∈ lowerAddrs S table 16 ++ level17Addrs S defaultState table := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    rcases execute_receipt_addr_mem K before pub hBounded hCoh e he with
      ⟨q, hq, t, _, haddr⟩ | ⟨q, hq, t, h, _, haddr⟩
    · obtain ⟨p₁, hca₁, _, _⟩ := coreSlotSys_mkPath D defaultState info priorReads earlierPatches
        table j pub replay before hinfo hCoh hOpenLen t q hq
      have h0 : e.2.1 = S.childAddr table p₁ ⟨0, by unfold levelsPerCall; omega⟩ := by
        rw [haddr, hca₁ ⟨0, by unfold levelsPerCall; omega⟩]
        rfl
      rw [h0]
      exact List.mem_append_left _ (mem_lowerAddrs_16 S table p₁ ⟨0, by unfold levelsPerCall; omega⟩)
    · obtain ⟨p₁, hca₁, hna₁, _⟩ := coreSlotSys_mkPath D defaultState info priorReads earlierPatches
        table j pub replay before hinfo hCoh hOpenLen t q hq
      have haddr_raw : e.2.1 =
          treeNodeAddrT (tableLookup defaultState table) pub before (h.val + 1) t
            ((opening q t).position / 2 ^ (h.val + 1)) := by
        rw [haddr]
        simp only [treeNodeAddrT]
        rw [htv_eq h.val (by have := h.isLt; unfold levelsPerCall at this; omega),
            htv_eq h.val (by have := h.isLt; unfold levelsPerCall at this; omega)]
      rw [haddr_raw]
      by_cases hlt16 : h.val < 16
      · have hfin : h.val + 1 < levelsPerCall := by unfold levelsPerCall; omega
        rw [← hca₁ ⟨h.val + 1, hfin⟩]
        exact List.mem_append_left _ (mem_lowerAddrs_16 S table p₁ ⟨h.val + 1, hfin⟩)
      · have heq16 : h = k16 := by
          apply Fin.ext
          have := h.isLt; unfold levelsPerCall at this
          have : k16.val = 16 := rfl
          omega
        subst heq16
        rw [← hna₁ k16]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨p₁, List.mem_finRange p₁, rfl⟩)
  refine ⟨j, pub, replay, before, hinfo, hpos, ?_⟩
  rcases hdrop with ⟨z, hz, hhit⟩ | hnd
  · left
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
    refine ⟨t, ?_⟩
    have hz1 := htop_eq t
    dsimp only at hz1
    rw [← hz1]
    rcases hhit with hp | ht
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · rcases List.mem_append.mp (htree_sub _ ht) with hl | h17
      · exact List.mem_append_left _ (List.mem_append_right _ hl)
      · exact List.mem_append_right _ h17
  · right
    have hmap_eq : (topPatches (execute K (treeTasks pub) before).1).map Prod.fst =
        (List.finRange 3).map (topAddrAt defaultState info table) := by
      unfold topPatches
      rw [List.map_map]
      apply List.map_congr_left
      intro t _
      exact htop_eq t
    rw [hmap_eq] at hnd
    by_contra hnone
    push_neg at hnone
    apply hnd
    exact (List.nodup_finRange 3).map (fun t₁ t₂ heq => by
      by_contra hne
      exact hnone t₁ t₂ hne heq)

end AspisRR.PfMass.Top

#check @AspisRR.PfMass.Top.uniformLaw_offStale_level17Stale_le
#check @AspisRR.PfMass.Top.uniformLaw_allTreeFresh_topBad_le
#check @AspisRR.PfMass.Top.topPatches_drop_implies_topBad
#print axioms AspisRR.PfMass.Top.uniformLaw_offStale_level17Stale_le
#print axioms AspisRR.PfMass.Top.uniformLaw_allTreeFresh_topBad_le
#print axioms AspisRR.PfMass.Top.topPatches_drop_implies_topBad
