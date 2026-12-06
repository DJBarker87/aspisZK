import AspisRRTableCoreSys
import RplB4StaleBound

/-! Abstract `AdaptiveSound` proof (`tbl6`): `core_adaptiveSound` derives
`AdaptiveSound Nr calls Pcap defaultState (coreSlotSys ...)` from length bounds,
carrier cover, publication coherence/length, and locality under `a ∉ priorReads table`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableCore

open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.TableB4

theorem core_adaptiveSound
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
    AdaptiveSound Nr calls Pcap defaultState
      (coreSlotSys D defaultState info priorReads earlierPatches) := by
  let S := coreSlotSys D defaultState info priorReads earlierPatches
  have hCarrier : ∀ table p h, S.childAddr table p h ∈ D := by
    intro table p h
    have hlt_card : (priorReads table ++ earlierPatches table).length < D.card := by
      rw [List.length_append]
      have h1 := hPriorLen table
      have h2 := hPatchLen table
      omega
    have hdum := (dummyAddrT_spec D _ (exists_mem_not_mem_of_length_lt_cardT D _ hlt_card)).1
    have hrec_mem : ∀ (a0 : Bytes) (ha0 : a0 ∈ D) (sibFn : Fin levelsPerCall → State)
        (sideFn : Fin levelsPerCall → Bool) (k : Nat) (hk : k < levelsPerCall),
        recChildAddrT defaultState table a0 sibFn sideFn k hk ∈ D := by
      intro a0 ha0 sibFn sideFn k
      cases k with
      | zero => intro _; exact ha0
      | succ m =>
        intro _
        simp only [recChildAddrT]
        split_ifs <;> exact hD_nodes _ _
    dsimp only [S, coreSlotSys]
    cases hinfo : info table with
    | none => exact hrec_mem _ hdum _ _ h.val h.isLt
    | some quad =>
      rcases quad with ⟨j, pub, replay, before⟩
      by_cases hpos : 0 < pub.openings.length
      · simp only [hpos, ↓reduceDIte]
        exact hrec_mem _ (hD_leaves table j pub replay before hinfo _ (List.getElem_mem _) _) _ _ h.val h.isLt
      · simp only [hpos, ↓reduceDIte]
        exact hrec_mem _ hdum _ _ h.val h.isLt
  refine ⟨hCarrier, hPriorLen, hPatchLen, ?_, ?_, ?_⟩
  · -- hStepRec
    intro table p k hk
    dsimp only [S, coreSlotSys, CallSlotSystem.nodeAddrAt]
    by_cases hnone : info table = none
    · simp only [hnone]; rfl
    · obtain ⟨⟨j, pub, replay, before⟩, hsome⟩ := Option.ne_none_iff_exists'.mp hnone
      simp only [hsome]
      by_cases hpos : 0 < pub.openings.length <;> simp only [hpos, ↓reduceDIte, recChildAddrT]
  · -- hParentSlotId
    intro table p p' k hk hne heq
    dsimp only [S, coreSlotSys] at hne heq
    cases hinfo : info table with
    | none => rw [hinfo] at hne; exact hne rfl
    | some quad =>
      rcases quad with ⟨j, pub, replay, before⟩
      rw [hinfo] at hne heq
      dsimp only at hne heq
      split_ifs at hne heq with hpos
      · have h1 := Nat.pair_eq_pair.mp heq
        have h2 := Nat.pair_eq_pair.mp h1.2
        apply hne
        congr 1
        · exact h1.1
        · congr 1
          simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul, h2.2]
      · exact hne rfl
  · -- hFreshUpdate
    intro table w p k hfresh
    let a : ↥D := ⟨S.childAddr table p k, hCarrier table p k⟩
    let t' := Function.update table a w
    have ha_not_seen : a.1 ∉ S.priorSeen table := by
      intro hmem
      exact hfresh ⟨k.val, Nat.le_refl _, Or.inl ⟨p, k, rfl, hmem⟩⟩
    have ha_not_pr : a.1 ∉ priorReads table :=
      fun h => ha_not_seen (List.mem_append_left _ h)
    have hpr_eq : priorReads t' = priorReads table := hPriorLocal table a w ha_not_pr
    have hep_eq : earlierPatches t' = earlierPatches table := hPatchLocal table a w ha_not_pr
    have hinfo_eq : info t' = info table := hInfoLocal table a w ha_not_pr
    have hslot_eq : ∀ p' h', S.slotId t' p' h' = S.slotId table p' h' := by
      intro p' h'; dsimp only [S, coreSlotSys]; rw [hinfo_eq]
    have hside_eq : ∀ p' h', S.side t' p' h' = S.side table p' h' := by
      intro p' h'; dsimp only [S, coreSlotSys]; rw [hinfo_eq]
    have hlookup_ne : ∀ p' (h' : Fin levelsPerCall), h'.val ≤ k.val →
        S.slotId table p' h' ≠ S.slotId table p k →
        S.childAddr table p' h' ≠ a.1 := by
      intro p' h' hle hne heq
      exact hfresh ⟨k.val, Nat.le_refl _, Or.inr ⟨p, k, rfl, p', h', hle, hne.symm, heq.symm⟩⟩
    -- Helper for dummy-branch update invariance (used for both `none` and `¬ 0 < pub.openings.length`)
    have hdummy_branch :
        (∀ p' h', S.slotId table p' h' = h'.val) →
        (∀ tb p' h', tb = table ∨ tb = t' → S.sib tb p' h' = 0) →
        (∀ tb p' (m : Nat) (hm : m < levelsPerCall), tb = table ∨ tb = t' →
          S.childAddr tb p' ⟨m, hm⟩ =
            recChildAddrT defaultState tb (dummyAddrT D (priorReads tb ++ earlierPatches tb))
              (fun _ => 0) (fun _ => true) m hm) →
        S.priorReads t' = S.priorReads table ∧
        S.earlierPatches t' = S.earlierPatches table ∧
        (∀ p' h', S.slotId t' p' h' = S.slotId table p' h') ∧
        (∀ p' (h' : Fin levelsPerCall), h'.val ≤ k.val → S.childAddr t' p' h' = S.childAddr table p' h') ∧
        S.sib t' p k = S.sib table p k ∧
        S.side t' p k = S.side table p k ∧
        (∀ (hk1 : k.val + 1 < levelsPerCall) (p' : Fin pathsPerCall),
          S.slotId table p' ⟨k.val + 1, hk1⟩ ≠ S.slotId table p ⟨k.val + 1, hk1⟩ →
          S.sib t' p' k = S.sib table p' k ∧ S.side t' p' k = S.side table p' k) := by
      intro hslot_d hsib_d hca_d
      have hca_eq : ∀ p' (h' : Fin levelsPerCall), h'.val ≤ k.val →
          S.childAddr t' p' h' = S.childAddr table p' h' := by
        intro p' ⟨m, hm⟩ hmk
        induction m with
        | zero =>
          rw [hca_d t' p' 0 hm (Or.inr rfl), hca_d table p' 0 hm (Or.inl rfl)]
          simp only [recChildAddrT, hpr_eq, hep_eq]
        | succ m ih =>
          have hm_lt : m < k.val := Nat.lt_of_succ_le hmk
          have hprev := ih (by omega) (Nat.le_of_lt hm_lt)
          have hslot_ne : S.slotId table p' ⟨m, by omega⟩ ≠ S.slotId table p k := by
            rw [hslot_d, hslot_d]; exact Nat.ne_of_lt hm_lt
          have hne_a : S.childAddr table p' ⟨m, by omega⟩ ≠ a.1 :=
            hlookup_ne p' ⟨m, by omega⟩ (Nat.le_of_lt hm_lt) hslot_ne
          rw [hca_d t' p' (m + 1) hm (Or.inr rfl), hca_d table p' (m + 1) hm (Or.inl rfl)]
          simp only [recChildAddrT, ↓reduceIte]
          rw [← hca_d t' p' m (by omega) (Or.inr rfl), ← hca_d table p' m (by omega) (Or.inl rfl)]
          rw [hprev, tableLookup_updateT]
          simp [Function.update, hne_a]
      refine ⟨hpr_eq, hep_eq, hslot_eq, hca_eq, ?_, hside_eq p k, ?_⟩
      · rw [hsib_d t' p k (Or.inr rfl), hsib_d table p k (Or.inl rfl)]
      · intro _ p' _
        exact ⟨by rw [hsib_d t' p' k (Or.inr rfl), hsib_d table p' k (Or.inl rfl)], hside_eq p' k⟩
    cases hinfo : info table with
    | none =>
      have hinfo' : info t' = none := by rw [hinfo_eq, hinfo]
      refine hdummy_branch ?_ ?_ ?_
      · intro p' h'; dsimp only [S, coreSlotSys]; rw [hinfo]
      · intro tb p' h' htb; dsimp only [S, coreSlotSys]
        rcases htb with rfl | rfl <;> simp only [hinfo, hinfo']
      · intro tb p' m hm htb; dsimp only [S, coreSlotSys]
        rcases htb with rfl | rfl <;> simp only [hinfo, hinfo']
    | some quad =>
      rcases quad with ⟨j, pub, replay, before⟩
      have hinfo' : info t' = some (j, pub, replay, before) := by rw [hinfo_eq, hinfo]
      by_cases hpos : 0 < pub.openings.length
      · have hcoh := hInfoCoh table j pub replay before hinfo
        have hlen22 := hInfoOpenLen table j pub replay before hinfo
        let t_p : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
        let qIdx_p := (p.val % 22) % pub.openings.length
        let o_p := opening (pub.openings[qIdx_p]'(Nat.mod_lt _ hpos)) t_p
        let pos_p := o_p.position / 2 ^ k.val
        have havoid : ∀ (h' : Nat), h' ≤ k.val → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
            q₀ ∈ pub.openings →
            (t₀, h', (opening q₀ t₀).position / 2 ^ h') ≠ (t_p, k.val, pos_p) →
            treeNodeAddrT (tableLookup defaultState table) pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h') ≠ a.1 := by
          intro h' hh' t₀ q₀ hq₀ hne_tup
          obtain ⟨p₀, hca₀, _, hslot₀⟩ := coreSlotSys_mkPath D defaultState info priorReads earlierPatches
            table j pub replay before hinfo hcoh hlen22 t₀ q₀ hq₀
          let hFin : Fin levelsPerCall := ⟨h', lt_of_le_of_lt hh' k.isLt⟩
          have hslot_ne : S.slotId table p₀ hFin ≠ S.slotId table p k := by
            intro hseq
            rw [hslot₀ hFin] at hseq
            dsimp only [S, coreSlotSys] at hseq
            rw [hinfo] at hseq
            simp only [hpos, ↓reduceDIte] at hseq
            have h1 := Nat.pair_eq_pair.mp hseq
            have h2 := Nat.pair_eq_pair.mp h1.2
            exact hne_tup (Prod.ext (Fin.ext h1.1) (Prod.ext h2.1 h2.2))
          rw [← hca₀ hFin]
          exact hlookup_ne p₀ hFin hh' hslot_ne
        have htv_eq : ∀ (l : Nat), l ≤ k.val → ∀ (t₁ : Fin 3) (pos' : Nat),
            (t₁, l, pos') ≠ (t_p, k.val, pos_p) →
            treeValT (tableLookup defaultState t') pub before l t₁ pos' =
              treeValT (tableLookup defaultState table) pub before l t₁ pos' := by
          intro l hlk t₁ pos' hne_tup
          rw [tableLookup_updateT]
          exact treeValT_update_eq (tableLookup defaultState table) pub before a.1 w t_p k.val pos_p l hlk
            (fun h' hh' => havoid h' (Nat.le_trans hh' hlk)) t₁ pos' hne_tup
        have hsib_p : S.sib t' p k = S.sib table p k := by
          dsimp only [S, coreSlotSys]
          rw [hinfo', hinfo]
          simp only [hpos, ↓reduceDIte]
          apply htv_eq k.val (Nat.le_refl _)
          intro heq
          exact sibIdxT_ne_self pos_p (congrArg (fun x => x.2.2) heq)
        have hsib_peer : ∀ (hk1 : k.val + 1 < levelsPerCall) (p' : Fin pathsPerCall),
            S.slotId table p' ⟨k.val + 1, hk1⟩ ≠ S.slotId table p ⟨k.val + 1, hk1⟩ →
            S.sib t' p' k = S.sib table p' k ∧ S.side t' p' k = S.side table p' k := by
          intro hk1 p' hpeer
          refine ⟨?_, hside_eq p' k⟩
          dsimp only [S, coreSlotSys]
          rw [hinfo', hinfo]
          simp only [hpos, ↓reduceDIte]
          apply htv_eq k.val (Nat.le_refl _)
          intro heq
          have ht_eq : (⟨p'.val / 22, by have := p'.isLt; unfold pathsPerCall at this; omega⟩ : Fin 3) = t_p :=
            congrArg Prod.fst heq
          have hpos_eq : sibIdxT ((opening (pub.openings[(p'.val % 22) % pub.openings.length]'(Nat.mod_lt _ hpos))
              ⟨p'.val / 22, by have := p'.isLt; unfold pathsPerCall at this; omega⟩).position / 2 ^ k.val) = pos_p :=
            congrArg (fun x => x.2.2) heq
          apply hpeer
          dsimp only [S, coreSlotSys]
          rw [hinfo]
          simp only [hpos, ↓reduceDIte]
          congr 1
          · exact congrArg Fin.val ht_eq
          · congr 1
            rw [ht_eq]
            simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
            rw [← sibIdxT_div_two]
            have hpos_eq' : sibIdxT ((opening (pub.openings[(p'.val % 22) % pub.openings.length]'(Nat.mod_lt _ hpos))
                t_p).position / 2 ^ k.val) = o_p.position / 2 ^ k.val := by
              simpa [ht_eq, pos_p] using hpos_eq
            rw [hpos_eq']
        have hca_pub : ∀ p' (h' : Fin levelsPerCall), h'.val ≤ k.val →
            S.childAddr t' p' h' = S.childAddr table p' h' := by
          intro p' ⟨m, hm⟩ hmk
          induction m with
          | zero =>
            dsimp only [S, coreSlotSys]
            rw [hinfo', hinfo]
            simp only [hpos, ↓reduceDIte, recChildAddrT]
          | succ m ih =>
            have hm_lt : m < k.val := Nat.lt_of_succ_le hmk
            have hprev := ih (by omega) (Nat.le_of_lt hm_lt)
            have hslot_ne : S.slotId table p' ⟨m, by omega⟩ ≠ S.slotId table p k := by
              intro hseq
              dsimp only [S, coreSlotSys] at hseq
              rw [hinfo] at hseq
              simp only [hpos, ↓reduceDIte] at hseq
              have h1 := Nat.pair_eq_pair.mp hseq
              have h2 := Nat.pair_eq_pair.mp h1.2
              omega
            have hne_a : S.childAddr table p' ⟨m, by omega⟩ ≠ a.1 :=
              hlookup_ne p' ⟨m, by omega⟩ (Nat.le_of_lt hm_lt) hslot_ne
            have hsib_m : S.sib t' p' ⟨m, by omega⟩ = S.sib table p' ⟨m, by omega⟩ := by
              dsimp only [S, coreSlotSys]
              rw [hinfo', hinfo]
              simp only [hpos, ↓reduceDIte]
              apply htv_eq m (Nat.le_of_lt hm_lt)
              intro heq
              have : m = k.val := congrArg (fun x => x.2.1) heq
              omega
            have hrec_step : ∀ tb, info tb = some (j, pub, replay, before) →
                S.childAddr tb p' ⟨m + 1, hm⟩ = S.nodeAddrAt defaultState tb p' ⟨m, by omega⟩ := by
              intro tb htb
              dsimp only [S, coreSlotSys, CallSlotSystem.nodeAddrAt]
              simp only [htb, hpos, ↓reduceDIte, recChildAddrT]
            rw [hrec_step t' hinfo', hrec_step table hinfo]
            unfold CallSlotSystem.nodeAddrAt
            rw [hprev, hsib_m, hside_eq p' ⟨m, by omega⟩, tableLookup_updateT]
            simp [Function.update, hne_a]
        exact ⟨hpr_eq, hep_eq, hslot_eq, hca_pub, hsib_p, hside_eq p k, hsib_peer⟩
      · refine hdummy_branch ?_ ?_ ?_
        · intro p' h'; dsimp only [S, coreSlotSys]; rw [hinfo]; simp only [hpos, ↓reduceDIte]
        · intro tb p' h' htb; dsimp only [S, coreSlotSys]
          rcases htb with rfl | rfl <;> simp only [hinfo, hinfo', hpos, ↓reduceDIte]
        · intro tb p' m hm htb; dsimp only [S, coreSlotSys]
          rcases htb with rfl | rfl <;> simp only [hinfo, hinfo', hpos, ↓reduceDIte]

end AspisRR.TableCore

#check @AspisRR.TableCore.core_adaptiveSound
#print axioms AspisRR.TableCore.core_adaptiveSound
