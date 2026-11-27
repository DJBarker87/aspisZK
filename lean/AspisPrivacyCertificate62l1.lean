import AspisPrivacyCertificate62l0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- A fixed publication and one oracle determine the entire faithful transcript
list. ADDED named premises are faithfulness of the two candidate lists. No
hypothesis restricts the oracle, duplicate addresses or unobserved answers. -/
theorem transcript_unique62 (H : Hash) (x : AspisRR.Public) (p : Publication) (aa bb : List State)
    (left_added : ∀ e ∈ transcriptReads10 x ⟨p,aa⟩, H e.1 = e.2)
    (right_added : ∀ e ∈ transcriptReads10 x ⟨p,bb⟩, H e.1 = e.2) :
    transcriptReads10 x ⟨p,aa⟩ = transcriptReads10 x ⟨p,bb⟩ := by
  let a : GamePublication := ⟨p,aa⟩
  let b : GamePublication := ⟨p,bb⟩
  have sem (ans : List State) (faith : ∀ e ∈ transcriptReads10 x ⟨p,ans⟩, H e.1 = e.2)
      (r : Nat) (hr : r < 27) : ∀ e ∈ (semanticRow10 ⟨p,ans⟩ r).reads x, H e.1 = e.2 := by
    intro e he
    have hm : e ∈ (List.range 27).flatMap (fun r => (semanticRow10 ⟨p,ans⟩ r).reads x) :=
      List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,he⟩
    apply faith e
    simp only [transcriptReads10,List.mem_append]
    tauto
  have blocks (ans : List State) (faith : ∀ e ∈ transcriptReads10 x ⟨p,ans⟩, H e.1 = e.2)
      (r : Nat) (hr : r ∈ List.range' 27 4) : ∀ e ∈ (openingRow10 ⟨p,ans⟩ r).reads, H e.1 = e.2 := by
    intro e he
    have hm : e ∈ (List.range' 27 4).flatMap (fun r => (openingRow10 ⟨p,ans⟩ r).reads) :=
      List.mem_flatMap.mpr ⟨r,hr,he⟩
    apply faith e
    simp only [transcriptReads10,List.mem_append]
    tauto
  have scan (ans : List State) (faith : ∀ e ∈ transcriptReads10 x ⟨p,ans⟩, H e.1 = e.2) :
      ∀ e ∈ (scanner10 ⟨p,ans⟩).reads, H e.1 = e.2 := by
    intro e he
    apply faith e
    simp only [transcriptReads10,List.mem_append]
    tauto
  have rhof (ans : List State) (faith : ∀ e ∈ transcriptReads10 x ⟨p,ans⟩, H e.1 = e.2) :
      ∀ e ∈ (rhoRow10 ⟨p,ans⟩).reads, H e.1 = e.2 := by
    intro e he
    apply faith e
    simp only [transcriptReads10,List.mem_append]
    tauto
  have start : a.answer10 0 = b.answer10 0 := by
    have ha := left_added (frameAddress x (.start p.roots.1),a.answer10 0) (by
      simp only [transcriptReads10,List.mem_append,List.mem_singleton]; tauto)
    have hb := right_added (frameAddress x (.start p.roots.1),b.answer10 0) (by
      simp only [transcriptReads10,List.mem_append,List.mem_singleton]; tauto)
    exact ha.symm.trans hb
  have semeq : ∀ r, r < 27 → semanticRow10 a r = semanticRow10 b r := by
    intro r
    induction r with
    | zero =>
      intro hr
      exact semantic_row_unique62 H x _ _ (sem aa left_added 0 hr) (sem bb right_added 0 hr) start rfl rfl rfl
    | succ r ih =>
      intro hr
      have previous := congrArg Row4.advanced (ih (by omega))
      have before : (semanticRow10 a (r+1)).before = (semanticRow10 b (r+1)).before := by
        simpa only [semanticRow10,Nat.mul_add,Nat.mul_one,Nat.add_comm] using previous
      exact semantic_row_unique62 H x _ _ (sem aa left_added (r+1) hr) (sem bb right_added (r+1) hr)
        before rfl rfl rfl
  have lastSem : a.answer10 81 = b.answer10 81 := by
    simpa only [semanticRow10] using congrArg Row4.advanced (semeq 26 (by omega))
  have openStart : a.answer10 82 = b.answer10 82 := by
    have ha := left_added ((OpeningFrame5.start 2 (a.answer10 81)).address,a.answer10 82) (by
      simp only [transcriptReads10,List.mem_append,List.mem_singleton]; tauto)
    have hb := right_added ((OpeningFrame5.start 2 (b.answer10 81)).address,b.answer10 82) (by
      simp only [transcriptReads10,List.mem_append,List.mem_singleton]; tauto)
    rw [lastSem] at ha
    exact ha.symm.trans hb
  have blockeq : ∀ j, j < 4 → openingRow10 a (27+j) = openingRow10 b (27+j) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact opening_block_unique62 H _ _ (blocks aa left_added 27 (by decide))
        (blocks bb right_added 27 (by decide)) openStart rfl rfl
    | succ j ih =>
      intro hj
      have previous := congrArg Block5.advanced (ih (by omega))
      have before : (openingRow10 a (27+(j+1))).before = (openingRow10 b (27+(j+1))).before := by
        simpa only [openingRow10,show 27+(j+1) ≠ 27 by omega,if_false,Nat.mul_add,Nat.mul_one,
          Nat.add_assoc,show 3+1 = 4 by omega] using previous
      exact opening_block_unique62 H _ _
        (blocks aa left_added (27+(j+1)) (List.mem_range'_1.mpr (by omega)))
        (blocks bb right_added (27+(j+1)) (List.mem_range'_1.mpr (by omega))) before rfl rfl
  have lastBlock : a.answer10 94 = b.answer10 94 := by
    simpa only [openingRow10] using congrArg Block5.advanced (blockeq 3 (by omega))
  have scanStart : a.answer10 95 = b.answer10 95 := by
    have ha := scan aa left_added _ (List.mem_cons_self)
    have hb := scan bb right_added _ (List.mem_cons_self)
    change H (OpeningFrame5.absorb (a.answer10 94) 31 (a.payload10 31)).address = a.answer10 95 at ha
    change H (OpeningFrame5.absorb (b.answer10 94) 31 (b.payload10 31)).address = b.answer10 95 at hb
    rw [lastBlock] at ha
    exact ha.symm.trans hb
  have pairf (ans : List State) (faith : ∀ e ∈ transcriptReads10 x ⟨p,ans⟩, H e.1 = e.2)
      (i : Nat) (hi : i < 8) : ∀ e ∈ (scannerPair10 ⟨p,ans⟩ i).reads, H e.1 = e.2 := by
    intro e he
    apply scan ans faith e
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,he⟩
  have paireq : ∀ i, i < 8 → scannerPair10 a i = scannerPair10 b i := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact scanner_pair_unique62 H _ _ (pairf aa left_added 0 hi) (pairf bb right_added 0 hi) scanStart
    | succ i ih =>
      intro hi
      have previous := congrArg Pair5.advanced (ih (by omega))
      have before : (scannerPair10 a (i+1)).before = (scannerPair10 b (i+1)).before := by
        change a.answer10 (95+2*(i+1)) = b.answer10 (95+2*(i+1))
        rw [show 95+2*(i+1) = 97+2*i by omega]
        exact previous
      exact scanner_pair_unique62 H _ _ (pairf aa left_added (i+1) hi) (pairf bb right_added (i+1) hi) before
  have scannerEq : scanner10 a = scanner10 b := by
    have pairsEq : (List.range 8).map (scannerPair10 a) = (List.range 8).map (scannerPair10 b) := by
      apply List.map_congr_left
      intro i hi
      exact paireq i (List.mem_range.mp hi)
    simp only [scanner10,lastBlock,scanStart,pairsEq]
    rfl
  have rhoEq : rhoRow10 a = rhoRow10 b := by
    apply opening_block_unique62 H _ _ (rhof aa left_added) (rhof bb right_added) _ rfl rfl
    change (match (scanner10 a).outcome with | .accepted _ s => s | .exhausted _ => zero) =
      (match (scanner10 b).outcome with | .accepted _ s => s | .exhausted _ => zero)
    rw [scannerEq]
  have semList : (List.range 27).flatMap (fun r => (semanticRow10 a r).reads x) =
      (List.range 27).flatMap (fun r => (semanticRow10 b r).reads x) := by
    apply flatMap_ext62
    intro r hr
    rw [semeq r (List.mem_range.mp hr)]
  have blockList : (List.range' 27 4).flatMap (fun r => (openingRow10 a r).reads) =
      (List.range' 27 4).flatMap (fun r => (openingRow10 b r).reads) := by
    apply flatMap_ext62
    intro r hr
    have range := List.mem_range'_1.mp hr
    rw [show r = 27+(r-27) by omega,blockeq (r-27) (by omega)]
  change transcriptReads10 x a = transcriptReads10 x b
  simp only [transcriptReads10,start,semList,lastSem,openStart,blockList,scannerEq,rhoEq]
  rfl

#print axioms transcript_unique62
end PTOP.AspisPrivacyCertificate62
