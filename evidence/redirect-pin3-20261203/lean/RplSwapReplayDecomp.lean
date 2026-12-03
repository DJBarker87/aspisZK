import RplSwapStateEq
import RplPublicationRestore
import RplAttemptFiniteReadback
import RplSelectedStore

/-! Decomposition of `RP`'s full replay log `replayLogX` into:
- the swapped tree entries `(a.address old, old a.target.1 a.target.2)` for `a ∈ treeTasks pub`
- the non-tree patch list `transcriptLogX ++ headReadsX ++ topPatches old`.
Also proves `finiteTaskSwap_oracle_outside` (oracle entries outside the swapped
task addresses are unchanged by `finiteTaskSwap`). -/
noncomputable section
open Classical
namespace ManySpend.RplSwapReplayDecomp
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.ComposeChallenge40P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Fixed HonestCall HonestCall.Rev2
open ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplOrdered ManySpend.FiniteTree ManySpend.TraceFold
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

private theorem treeSlot_val_eq (t : Fin 3) (l pos : Nat) :
    treeSlot t l pos =
      if t = 0 then (.prefixTranscript, PModel.offset 18 l + pos)
      else if t = 1 then (.prefixTranscript, 2 * 2^18 + 6 + (PModel.offset 18 l + pos))
      else (.opening, 10 + 2 * 2^18 + (PModel.offset 18 l + pos)) := by
  fin_cases t <;> simp [treeSlot, rootValueSlots, treeHeightX, PModel.offset, Nat.add_assoc]

private theorem pair_lr_eq (tr : TreeReader) (t : Fin 3) (l pos : Nat) :
    (if pos % 2 = 0 then
        (tr (treeSlot t l pos).1 (treeSlot t l pos).2,
         tr (treeSlot t l (siblingIndex8 pos)).1 (treeSlot t l (siblingIndex8 pos)).2)
      else
        (tr (treeSlot t l (siblingIndex8 pos)).1 (treeSlot t l (siblingIndex8 pos)).2,
         tr (treeSlot t l pos).1 (treeSlot t l pos).2)) =
    (tr (treeSlot t l (2 * (pos / 2))).1 (treeSlot t l (2 * (pos / 2))).2,
     tr (treeSlot t l (2 * (pos / 2) + 1)).1 (treeSlot t l (2 * (pos / 2) + 1)).2) := by
  by_cases hp : pos % 2 = 0
  · have h1 : 2 * (pos / 2) = pos := by omega
    have h2 : siblingIndex8 pos = 2 * (pos / 2) + 1 := by unfold siblingIndex8; simp [hp]; omega
    simp [hp, h1, h2]
  · have h1 : siblingIndex8 pos = 2 * (pos / 2) := by unfold siblingIndex8; simp [hp]; omega
    have h2 : 2 * (pos / 2) + 1 = pos := by omega
    simp [hp, h1, h2]

theorem parentReadsX_mem_iff (x : AspisRR.Public) (tr : TreeReader) (t : Fin 3)
    (b : Block33) (base pos0 : Nat)
    (hslot : ∀ l p, treeSlot t l p = (b, base + (PModel.offset 18 l + p)))
    (m l : Nat) (hml : l + m = 18) :
    let sibs := (List.range' l m).map (fun k => tr b (base + (PModel.offset 18 k + siblingIndex8 (pos0 / 2^k))))
    ∀ e, e ∈ parentReadsX x tr b base l (pos0 / 2^l) (tr b (base + (PModel.offset 18 l + pos0 / 2^l))) sibs ↔
      ∃ k < m,
        let lv := l + k
        let p := pos0 / 2^(lv + 1)
        let left := treeSlot t lv (2 * p)
        let right := treeSlot t lv (2 * p + 1)
        let par := treeSlot t (lv + 1) p
        e = (nodeAddress (tr left.1 left.2) (tr right.1 right.2), tr par.1 par.2) := by
  induction m generalizing l with
  | zero =>
    intro sibs e
    simp [sibs, List.range', parentReadsX]
  | succ m ih =>
    intro sibs e
    have hdiv : pos0 / 2^l / 2 = pos0 / 2^(l + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hnext := ih (l + 1) (by omega)
    dsimp only [sibs]
    rw [List.range'_succ, List.map_cons]
    simp only [parentReadsX, List.mem_cons]
    have hhead :
        (AspisRR.Repaired.frameAddress x
            (if pos0 / 2^l % 2 = 0 then
              .node (tr b (base + (PModel.offset 18 l + pos0 / 2^l)))
                    (tr b (base + (PModel.offset 18 l + siblingIndex8 (pos0 / 2^l))))
             else
              .node (tr b (base + (PModel.offset 18 l + siblingIndex8 (pos0 / 2^l))))
                    (tr b (base + (PModel.offset 18 l + pos0 / 2^l)))),
          tr b (base + PModel.offset treeHeightX (l + 1) + pos0 / 2^l / 2)) =
        (nodeAddress
            (tr (treeSlot t l (2 * (pos0 / 2^(l + 1)))).1 (treeSlot t l (2 * (pos0 / 2^(l + 1)))).2)
            (tr (treeSlot t l (2 * (pos0 / 2^(l + 1)) + 1)).1 (treeSlot t l (2 * (pos0 / 2^(l + 1)) + 1)).2),
          tr (treeSlot t (l + 1) (pos0 / 2^(l + 1))).1 (treeSlot t (l + 1) (pos0 / 2^(l + 1))).2) := by
      have hlr := pair_lr_eq tr t l (pos0 / 2^l)
      have h1 := congrArg Prod.fst hlr
      have h2 := congrArg Prod.snd hlr
      simp only [hslot, hdiv] at h1 h2 ⊢
      split_ifs with hev
      · simp only [hev, ↓reduceIte] at h1 h2
        rw [h1, h2, Nat.add_assoc]; rfl
      · simp only [hev, ↓reduceIte] at h1 h2
        rw [h1, h2, Nat.add_assoc]; rfl
    have htail_eq :
        parentReadsX x tr b base (l + 1) (pos0 / 2^l / 2)
          (tr b (base + PModel.offset treeHeightX (l + 1) + pos0 / 2^l / 2))
          ((List.range' (l + 1) m).map fun k => tr b (base + (PModel.offset 18 k + siblingIndex8 (pos0 / 2^k)))) =
        parentReadsX x tr b base (l + 1) (pos0 / 2^(l + 1))
          (tr b (base + (PModel.offset 18 (l + 1) + pos0 / 2^(l + 1))))
          ((List.range' (l + 1) m).map fun k => tr b (base + (PModel.offset 18 k + siblingIndex8 (pos0 / 2^k)))) := by
      rw [hdiv, Nat.add_assoc]; rfl
    rw [hhead, htail_eq, hnext]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ m, rfl⟩
      · refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
        have hadd : l + 1 + k = l + (k + 1) := by omega
        simp only [hadd]
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k =>
        right
        refine ⟨k, Nat.lt_of_succ_lt_succ hk, ?_⟩
        have hadd : l + 1 + k = l + (k + 1) := by omega
        simp only [hadd]

private theorem reverseApply_oracle_outside {I : Type}
    (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D) (outside : Bytes → State)
    (getTask : I → Task) (targets : ∀ i, (getTask i).target ∈ C)
    (cover : ∀ i, ∀ tr : ↥C → State, taskAddress (getTask i) (finiteSeed C tr) ∈ D)
    (t : FiniteTable D C) (q : Bytes) :
    ∀ (xs : List I),
      Triangular (fun i => (getTask i).target) (fun i => taskAddress (getTask i)) xs →
      q ∉ xs.map (fun i => taskAddress (getTask i) (finiteSeed C (seedPart t))) →
      extendTable D outside (oraclePart (reverseApply (fun i => finiteTaskStep D C blocked (getTask i) (targets i) (cover i)) xs t)) q =
        extendTable D outside (oraclePart t) q := by
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons x rest ih =>
    intro ord hq
    have hqHead : q ≠ taskAddress (getTask x) (finiteSeed C (seedPart t)) :=
      fun h => hq (h ▸ List.mem_cons_self)
    have hqRest : q ∉ rest.map (fun i => taskAddress (getTask i) (finiteSeed C (seedPart t))) :=
      fun h => hq (List.mem_cons_of_mem _ h)
    have hrest := ih ord.2 hqRest
    let t1 := reverseApply (fun i => finiteTaskStep D C blocked (getTask i) (targets i) (cover i)) rest t
    have haddr : taskAddress (getTask x) (finiteSeed C (seedPart t1)) =
        taskAddress (getTask x) (finiteSeed C (seedPart t)) := by
      apply ord.1
      intro c hc
      exact reverseApply_outside (fun i => finiteTaskStep D C blocked (getTask i) (targets i) (cover i))
        (fun i => (getTask i).target) (fun u => finiteSeed C (seedPart u))
        (fun i u c' hc' => finiteTaskStep_seed_other D C blocked (getTask i) (targets i) (cover i) u c' hc')
        rest t c (fun hm => hc (List.mem_cons_of_mem _ hm))
    have hstep := finiteTaskStep_oracle_other D C blocked (getTask x) (targets x) (cover x) outside t1 q
      (by rw [haddr]; exact hqHead)
    simpa only [reverseApply, t1, hstep] using hrest

theorem finiteTaskSwap_oracle_outside (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (outside : Bytes → State) (t : FiniteTable D C)
    (ordered : Triangular Task.target taskAddress tasks)
    (q : Bytes) (hq : q ∉ tasks.map (fun a => taskAddress a (finiteSeed C (seedPart t)))) :
    extendTable D outside (oraclePart (finiteTaskSwap D C blocked tasks targets cover t)) q =
      extendTable D outside (oraclePart t) q := by
  have ho : Triangular (fun a : {a // a ∈ tasks} => a.val.target)
      (fun a => taskAddress a.val) tasks.attach :=
    Triangular.reindex Task.target taskAddress Subtype.val tasks.attach
      (by simpa only [List.attach_map_val, List.attach_map_subtype_val] using ordered)
  exact reverseApply_oracle_outside D C blocked outside Subtype.val
    (fun a => targets a.val a.property) (fun a => cover a.val a.property) t q tasks.attach ho
    (by simpa only [List.attach_map_val, List.attach_map_subtype_val] using hq)

theorem replay_tree_entries {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (x : AspisRR.Public) (qs : List Nat) (old : TreeReader) (fields : Full F E 10 64 22)
    (tc : Reader40) (hqs : ∀ i, qs.getD i 0 < 2^18) :
    let pub := pubOf50 g rep ext qs old fields
    (∀ e ∈ leafReads10 x ⟨pub, transcriptAnswersX tc⟩ ++ forestReadsX x old pub,
      (∃ a ∈ treeTasks pub, e = (a.address old, old a.target.1 a.target.2)) ∨ e ∈ topPatches old) ∧
    (∀ a ∈ treeTasks pub, (a.address old, old a.target.1 a.target.2) ∈
      leafReads10 x ⟨pub, transcriptAnswersX tc⟩ ++ forestReadsX x old pub) ∧
    (∀ e ∈ topPatches old, e ∈ forestReadsX x old pub) := by
  intro pub
  have hslot0 : ∀ l p, treeSlot 0 l p = (.prefixTranscript, 0 + (PModel.offset 18 l + p)) := by
    intro l p; simp [treeSlot_val_eq]
  have hslot1 : ∀ l p, treeSlot 1 l p = (.prefixTranscript, 2 * 2^18 + 6 + (PModel.offset 18 l + p)) := by
    intro l p; simp [treeSlot_val_eq]
  have hslot2 : ∀ l p, treeSlot 2 l p = (.opening, 10 + 2 * 2^18 + (PModel.offset 18 l + p)) := by
    intro l p; simp [treeSlot_val_eq]
  have hzero : PModel.offset 18 0 = 0 := by unfold PModel.offset; rfl
  have hleaf_eq : ∀ q ∈ pub.openings, ∀ t : Fin 3,
      (opening q t).leaf.digest = old (treeSlot t 0 (opening q t).position).1 (treeSlot t 0 (opening q t).position).2 := by
    intro q hq t
    simp only [pub, pubOf50, openingsOf50] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    fin_cases t <;> simp [opening, treeSlot_val_eq, hzero, Nat.add_assoc]
  have hpos_lt : ∀ q ∈ pub.openings, ∀ t : Fin 3, (opening q t).position < 2^18 := by
    intro q hq t
    simp only [pub, pubOf50, openingsOf50] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have hi := hqs i.val
    fin_cases t
    · exact hi
    · exact hi
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) hi
  have hpath_iff : ∀ q ∈ pub.openings, ∀ t : Fin 3, ∀ e,
      e ∈ (if t = 0 then pathReadsX x old .prefixTranscript 0 q.c1
           else if t = 1 then pathReadsX x old .prefixTranscript (2 * 2^18 + 6) q.c2
           else pathReadsX x old .opening (10 + 2 * 2^18) q.folded) ↔
        e = (saltedLeafAddress (opening q t).leaf.tag (opening q t).leaf.payload (opening q t).leaf.salt,
             old (treeSlot t 0 (opening q t).position).1 (treeSlot t 0 (opening q t).position).2) ∨
        ∃ k < 18,
          let p := (opening q t).position / 2^(k + 1)
          let left := treeSlot t k (2 * p)
          let right := treeSlot t k (2 * p + 1)
          let par := treeSlot t (k + 1) p
          e = (nodeAddress (old left.1 left.2) (old right.1 right.2), old par.1 par.2) := by
    intro q hq t e
    simp only [pub, pubOf50, openingsOf50] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
    rcases ht with rfl | rfl | rfl
    · simp only [↓reduceIte, opening, pathReadsX, List.mem_cons, AspisRR.Repaired.frameAddress]
      apply or_congr
      · simp [treeSlot_val_eq, hzero, Nat.zero_add, Nat.add_assoc, List.getD_eq_getElem?_getD]
      · have hp := parentReadsX_mem_iff x old 0 .prefixTranscript 0 (qs.getD i.val 0) hslot0 18 0 (by omega) e
        simpa [List.range_eq_range', Nat.zero_add, pow_zero, Nat.div_one, hzero, Nat.add_assoc,
          List.getD_eq_getElem?_getD] using hp
    · simp only [Fin.reduceEq, ↓reduceIte, opening, pathReadsX, List.mem_cons, AspisRR.Repaired.frameAddress]
      apply or_congr
      · simp [treeSlot_val_eq, hzero, Nat.zero_add, Nat.add_assoc, List.getD_eq_getElem?_getD]
      · have hp := parentReadsX_mem_iff x old 1 .prefixTranscript (2 * 2^18 + 6) (qs.getD i.val 0) hslot1 18 0 (by omega) e
        simpa [List.range_eq_range', Nat.zero_add, pow_zero, Nat.div_one, hzero, Nat.add_assoc,
          List.getD_eq_getElem?_getD] using hp
    · simp only [Fin.reduceEq, ↓reduceIte, opening, pathReadsX, List.mem_cons, AspisRR.Repaired.frameAddress]
      apply or_congr
      · simp [treeSlot_val_eq, hzero, Nat.zero_add, Nat.add_assoc, List.getD_eq_getElem?_getD]
      · have hp := parentReadsX_mem_iff x old 2 .opening (10 + 2 * 2^18) (qs.getD i.val 0 / 4) hslot2 18 0 (by omega) e
        simpa [List.range_eq_range', Nat.zero_add, pow_zero, Nat.div_one, hzero, Nat.add_assoc,
          List.getD_eq_getElem?_getD] using hp
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [List.mem_append] at he
    rcases he with hl | hf
    · left
      simp only [leafReads10, List.mem_map] at hl
      obtain ⟨l, hl, rfl⟩ := hl
      simp only [openedLeaves10, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨q, hq, hl⟩ := hl
      have mkLeaf : ∀ t : Fin 3, (opening q t).leaf = l →
          ∃ a ∈ treeTasks pub,
            (AspisRR.Repaired.frameAddress x (.leaf l.tag l.payload l.salt), l.digest) =
              (a.address old, old a.target.1 a.target.2) := by
        intro t ht
        refine ⟨.leaf (treeSlot t 0 (opening q t).position) (opening q t).leaf.tag
            (opening q t).leaf.payload (opening q t).leaf.salt, ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩)
        · rw [← ht, hleaf_eq q hq t]; rfl
      rcases hl with rfl | rfl | rfl
      · exact mkLeaf 0 rfl
      · exact mkLeaf 1 rfl
      · exact mkLeaf 2 rfl
    · simp only [forestReadsX, List.mem_flatMap] at hf
      obtain ⟨q, hq, hf⟩ := hf
      have hq3 : ∃ t : Fin 3, e ∈ (if t = 0 then pathReadsX x old .prefixTranscript 0 q.c1
           else if t = 1 then pathReadsX x old .prefixTranscript (2 * 2^18 + 6) q.c2
           else pathReadsX x old .opening (10 + 2 * 2^18) q.folded) := by
        simp only [queryPathsX, List.mem_append] at hf
        rcases hf with (h | h) | h
        · exact ⟨0, by simpa using h⟩
        · exact ⟨1, by simpa using h⟩
        · exact ⟨2, by simpa using h⟩
      obtain ⟨t, ht⟩ := hq3
      rcases (hpath_iff q hq t e).mp ht with rfl | ⟨k, hk, rfl⟩
      · left
        refine ⟨.leaf (treeSlot t 0 (opening q t).position) (opening q t).leaf.tag
            (opening q t).leaf.payload (opening q t).leaf.salt, ?_, rfl⟩
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩)
      · by_cases hk17 : k < 17
        · left
          refine ⟨.node (treeSlot t (k + 1) ((opening q t).position / 2^(k + 1)))
              (treeSlot t k (2 * ((opening q t).position / 2^(k + 1))))
              (treeSlot t k (2 * ((opening q t).position / 2^(k + 1)) + 1)), ?_, rfl⟩
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by unfold treeHeightX; omega), ?_⟩
          exact List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩
        · right
          have hkEq : k = 17 := by omega
          subst hkEq
          have hdiv0 : (opening q t).position / 2^18 = 0 := Nat.div_eq_of_lt (hpos_lt q hq t)
          simp only [hdiv0, Nat.mul_zero, Nat.zero_add]
          exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
  · intro a ha
    rw [treeTasks, List.mem_append] at ha
    rcases ha with hl | hn
    · apply List.mem_append_left
      obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
      simp only [leafReads10, List.mem_map]
      refine ⟨(opening q t).leaf, ?_, ?_⟩
      · simp only [openedLeaves10, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨q, hq, ?_⟩
        fin_cases t <;> simp [opening]
      · rw [hleaf_eq q hq t]; rfl
    · apply List.mem_append_right
      obtain ⟨l, hl, hn⟩ := List.mem_flatMap.mp hn
      have hl17 : l < 17 := by have := List.mem_range.mp hl; unfold treeHeightX at this; omega
      obtain ⟨q, hq, hn⟩ := List.mem_flatMap.mp hn
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hn
      simp only [forestReadsX, List.mem_flatMap]
      refine ⟨q, hq, ?_⟩
      have hm := (hpath_iff q hq t _).mpr (Or.inr ⟨l, by omega, rfl⟩)
      fin_cases t <;> simp only [queryPathsX, List.mem_append, Fin.reduceEq, ↓reduceIte] at hm ⊢
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr hm)
      · exact Or.inr hm
  · intro e he
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
    have hlen : 0 < pub.openings.length := by simp [pub, pubOf50, openingsOf50]
    let q0 := pub.openings.get ⟨0, hlen⟩
    have hq0 : q0 ∈ pub.openings := List.get_mem _ _
    simp only [forestReadsX, List.mem_flatMap]
    refine ⟨q0, hq0, ?_⟩
    have hdiv0 : (opening q0 t).position / 2^18 = 0 := Nat.div_eq_of_lt (hpos_lt q0 hq0 t)
    have hm := (hpath_iff q0 hq0 t _).mpr (Or.inr ⟨17, by omega, by
      simp only [hdiv0, Nat.mul_zero, Nat.zero_add]; rfl⟩)
    fin_cases t <;> simp only [queryPathsX, List.mem_append, Fin.reduceEq, ↓reduceIte] at hm ⊢
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm

end ManySpend.RplSwapReplayDecomp
end
#print axioms ManySpend.RplSwapReplayDecomp.finiteTaskSwap_oracle_outside
#print axioms ManySpend.RplSwapReplayDecomp.replay_tree_entries
