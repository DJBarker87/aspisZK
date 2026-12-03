import RplB4Defs

/-! Abstract table-provider B4 seam, pure tree & carrier helpers (`tbl4`):
`node_inj_pair`, `saltedLeafAddress_ne_node`, `saltedLeafAddress_salt_inj`,
`allNodeAddrs`, `dummyAddr`, `rplLeafCoord`, `sibIdx`, `pubLeafAddrAt`,
`treeVal`, `treeNodeAddr`, `treeVal_update_eq`, `treeVal_agree_up_to`,
`recChildAddrT`, `tableLookup_updateT`, and `recChildAddrT_eq_treeNodeAddr`.
Imports only `RplB4Defs` and `RplB4Final` (no `AspisRRSeam2Call` or `MultiRpl`)
to stay well below the `-M5000` ceiling. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableB4

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open PVSim.Causal

theorem node_inj_pairT (hBytesInj : Function.Injective (bytes : State → Bytes))
    {l₁ r₁ l₂ r₂ : State}
    (h : AspisRR.BlitzB2cW2.node l₁ r₁ = AspisRR.BlitzB2cW2.node l₂ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have h1 : bytes l₁ ++ ([255] ++ bytes r₁) = bytes l₂ ++ ([255] ++ bytes r₂) := by
    have h' : (18 : AspisV8R19.DuplexFrames.Byte) :: (bytes l₁ ++ ([255] ++ bytes r₁)) =
        (18 : AspisV8R19.DuplexFrames.Byte) :: (bytes l₂ ++ ([255] ++ bytes r₂)) := by
      simpa [AspisRR.BlitzB2cW2.node, AspisRR.RoundKS9.nodeC, List.append_assoc] using h
    exact (List.cons.inj h').2
  have hlen : (bytes l₁).length = (bytes l₂).length := by
    rw [bytes_length, bytes_length]
  have hsplit := List.append_inj h1 hlen
  have hl : l₁ = l₂ := hBytesInj hsplit.1
  have hr_bytes : bytes r₁ = bytes r₂ := (List.cons.inj hsplit.2).2
  exact ⟨hl, hBytesInj hr_bytes⟩

theorem saltedLeafAddress_ne_nodeT (tag : Fin 256) (payload : Bytes) (salt l r : State) :
    AspisRR.Fixed.saltedLeafAddress tag payload salt ≠ AspisRR.BlitzB2cW2.node l r := by
  intro hEq
  have hhead := congrArg List.head? hEq
  simp [AspisRR.Fixed.saltedLeafAddress, AspisR1.BinMerkle32Leaf.leafInput,
    AspisRR.BlitzB2cW2.node, AspisRR.RoundKS9.nodeC] at hhead

theorem saltedLeafAddress_salt_injT (hBytesInj : Function.Injective (bytes : State → Bytes))
    {t₁ t₂ : Fin 256} {p₁ p₂ : Bytes} {s₁ s₂ : State}
    (h : AspisRR.Fixed.saltedLeafAddress t₁ p₁ s₁ = AspisRR.Fixed.saltedLeafAddress t₂ p₂ s₂) :
    s₁ = s₂ := by
  have h1 : p₁ ++ bytes s₁ = p₂ ++ bytes s₂ := by
    unfold AspisRR.Fixed.saltedLeafAddress AspisR1.BinMerkle32Leaf.leafInput at h
    exact (List.cons.inj (List.cons.inj h).2).2
  have hrev : (bytes s₁).reverse ++ p₁.reverse = (bytes s₂).reverse ++ p₂.reverse := by
    have := congrArg List.reverse h1
    simpa [List.reverse_append] using this
  have hlen : (bytes s₁).reverse.length = (bytes s₂).reverse.length := by
    simp [bytes_length]
  have hr := (List.append_inj hrev hlen).1
  have hb : bytes s₁ = bytes s₂ := by
    simpa using congrArg List.reverse hr
  exact hBytesInj hb

def allNodeAddrsT : Finset Bytes :=
  (Finset.univ : Finset (State × State)).image
    (fun lr : State × State => AspisRR.BlitzB2cW2.node lr.1 lr.2)

theorem mem_allNodeAddrsT (l r : State) : AspisRR.BlitzB2cW2.node l r ∈ allNodeAddrsT := by
  unfold allNodeAddrsT
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨(l, r), rfl⟩

theorem card_allNodeAddrsT (hBytesInj : Function.Injective (bytes : State → Bytes)) :
    allNodeAddrsT.card = Fintype.card State * Fintype.card State := by
  unfold allNodeAddrsT
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod]
  intro a b h
  have ⟨h1, h2⟩ := node_inj_pairT hBytesInj h
  exact Prod.ext h1 h2

theorem exists_mem_not_mem_of_length_lt_cardT (D : Finset Bytes) (seen : List Bytes)
    (hlt : seen.length < D.card) :
    ∃ a ∈ D, a ∉ seen := by
  by_contra h
  push_neg at h
  have hsub : D ⊆ seen.toFinset := fun a ha => List.mem_toFinset.mpr (h a ha)
  have hle : D.card ≤ seen.length :=
    le_trans (Finset.card_le_card hsub) (List.toFinset_card_le seen)
  omega

def dummyAddrT (D : Finset Bytes) (seen : List Bytes) : Bytes :=
  if h : ∃ a ∈ D, a ∉ seen then Classical.choose h else []

theorem dummyAddrT_spec (D : Finset Bytes) (seen : List Bytes)
    (h : ∃ a ∈ D, a ∉ seen) :
    dummyAddrT D seen ∈ D ∧ dummyAddrT D seen ∉ seen := by
  unfold dummyAddrT
  rw [dif_pos h]
  exact Classical.choose_spec h

private theorem mem_publicTRPositions_of_queryValueSlotsT (qs : List Nat) (qIdx : Fin 22)
    {slot : PTOP.ComposeFactor33P.Block33 × Nat}
    (hmem : slot ∈ V1Close.queryValueSlots (qs.getD qIdx.val 0)) :
    slot ∈ V1Close.publicTRPositions qs := by
  unfold V1Close.publicTRPositions V1Close.fullPublicationSlots V1Close.publicationSlots
  rw [List.mem_toFinset]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_flatten]
  refine ⟨V1Close.queryValueSlots (qs.getD qIdx.val 0), ?_, hmem⟩
  exact List.mem_ofFn.mpr ⟨qIdx, rfl⟩

def rplLeafCoordT (tc : V1Close.ReplayTC → State) (p : Fin pathsPerCall) :
    V1Close.PublicTR (PTOP.ComposeChallenge40P.decodePublic40 (V1Close.publicTCReader tc)).queries :=
  let qs := (PTOP.ComposeChallenge40P.decodePublic40 (V1Close.publicTCReader tc)).queries
  let qIdx : Fin 22 := ⟨p.val % 22, Nat.mod_lt _ (by decide)⟩
  if p.val / 22 = 0 then
    ⟨(PTOP.ComposeFactor33P.Block33.c1Salts, 2 * qs.getD (p.val % 22) 0 + 1),
      mem_publicTRPositions_of_queryValueSlotsT qs qIdx (by unfold V1Close.queryValueSlots; apply List.mem_append_left; simp [qIdx])⟩
  else if p.val / 22 = 1 then
    ⟨(PTOP.ComposeFactor33P.Block33.c2Salts, 2 * qs.getD (p.val % 22) 0 + 1),
      mem_publicTRPositions_of_queryValueSlotsT qs qIdx (by unfold V1Close.queryValueSlots; apply List.mem_append_left; simp [qIdx])⟩
  else
    ⟨(PTOP.ComposeFactor33P.Block33.opening, 10 + (2 * (qs.getD (p.val % 22) 0 / 4) + 1)),
      mem_publicTRPositions_of_queryValueSlotsT qs qIdx (by unfold V1Close.queryValueSlots; apply List.mem_append_left; simp [qIdx])⟩

def sibIdxT (u : Nat) : Nat := if u % 2 = 0 then u + 1 else u - 1

theorem sibIdxT_ne_self (u : Nat) : sibIdxT u ≠ u := by
  unfold sibIdxT; split_ifs <;> omega

theorem sibIdxT_div_two (u : Nat) : sibIdxT u / 2 = u / 2 := by
  unfold sibIdxT; split_ifs <;> omega

def pubLeafAddrAtT (pub : PVSim.Causal.Publication) (t : Fin 3) (pos : Nat) : Option Bytes :=
  match pub.openings.find? (fun q => decide ((opening q t).position = pos)) with
  | some q =>
    let o := opening q t
    some (AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt)
  | none => none

def treeValT (H : Bytes → State) (pub : PVSim.Causal.Publication) (before : TreeReader) :
    Nat → Fin 3 → Nat → State
  | 0, t, pos =>
      match pubLeafAddrAtT pub t pos with
      | some a => H a
      | none =>
        let s := treeSlot t 0 pos
        before s.1 s.2
  | l + 1, t, pos =>
      if pub.openings.any (fun q => decide ((opening q t).position / 2 ^ (l + 1) = pos)) then
        let lv := treeValT H pub before l t (2 * pos)
        let rv := treeValT H pub before l t (2 * pos + 1)
        H (AspisRR.BlitzB2cW2.node lv rv)
      else
        let s := treeSlot t (l + 1) pos
        before s.1 s.2

def treeNodeAddrT (H : Bytes → State) (pub : PVSim.Causal.Publication) (before : TreeReader) :
    Nat → Fin 3 → Nat → Bytes
  | 0, t, pos =>
      match pubLeafAddrAtT pub t pos with
      | some a => a
      | none => []
  | l + 1, t, pos =>
      AspisRR.BlitzB2cW2.node
        (treeValT H pub before l t (2 * pos))
        (treeValT H pub before l t (2 * pos + 1))

theorem pubLeafAddrAtT_eq_of_coherent (pub : PVSim.Causal.Publication)
    (hcoh : LeafCoherent pub) (t : Fin 3) (q : PVSim.Causal.QueryOpening8)
    (hq : q ∈ pub.openings) :
    pubLeafAddrAtT pub t (opening q t).position =
      some (AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
        (opening q t).leaf.payload (opening q t).leaf.salt) := by
  unfold pubLeafAddrAtT
  cases hf : pub.openings.find? (fun q' => decide ((opening q' t).position = (opening q t).position)) with
  | none =>
    exfalso
    have h1 : (fun q' => decide ((opening q' t).position = (opening q t).position)) q = true := by simp
    have h2 := List.find?_eq_none.mp hf q hq
    simp [h1] at h2
  | some q' =>
    have hmem' : q' ∈ pub.openings := List.mem_of_find?_eq_some hf
    have hpos' : (opening q' t).position = (opening q t).position := by
      have hp := List.find?_some hf; simp only [decide_eq_true_eq] at hp; exact hp
    have hleaf := hcoh q' hmem' q hq t hpos'
    exact congrArg some hleaf

theorem treeValT_eq_lookup_treeNodeAddr (H : Bytes → State) (pub : PVSim.Causal.Publication)
    (before : TreeReader) (hcoh : LeafCoherent pub)
    (t : Fin 3) (q : PVSim.Causal.QueryOpening8) (hq : q ∈ pub.openings) :
    ∀ l : Nat,
      treeValT H pub before l t ((opening q t).position / 2 ^ l) =
        H (treeNodeAddrT H pub before l t ((opening q t).position / 2 ^ l)) := by
  intro l
  cases l with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one, treeValT, treeNodeAddrT]
    rw [pubLeafAddrAtT_eq_of_coherent pub hcoh t q hq]
  | succ m =>
    simp only [treeValT, treeNodeAddrT]
    have hany : pub.openings.any (fun q' => decide ((opening q' t).position / 2 ^ (m + 1) =
        (opening q t).position / 2 ^ (m + 1))) = true :=
      List.any_eq_true.mpr ⟨q, hq, decide_eq_true rfl⟩
    rw [hany, if_pos rfl]

theorem treeValT_update_eq (H : Bytes → State) (pub : PVSim.Causal.Publication)
    (before : TreeReader) (a : Bytes) (w : State)
    (t_tgt : Fin 3) (k_tgt pos_tgt : Nat) :
    ∀ (l : Nat), l ≤ k_tgt →
      (∀ (h' : Nat), h' ≤ l → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
        q₀ ∈ pub.openings →
        (t₀, h', (opening q₀ t₀).position / 2 ^ h') ≠ (t_tgt, k_tgt, pos_tgt) →
        treeNodeAddrT H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h') ≠ a) →
      ∀ (t' : Fin 3) (pos' : Nat),
        (t', l, pos') ≠ (t_tgt, k_tgt, pos_tgt) →
        treeValT (Function.update H a w) pub before l t' pos' =
          treeValT H pub before l t' pos' := by
  intro l
  induction l with
  | zero =>
    intro _ havoid t' pos' hne
    simp only [treeValT]
    cases hleaf : pubLeafAddrAtT pub t' pos' with
    | none => rfl
    | some addr =>
      dsimp only
      unfold pubLeafAddrAtT at hleaf
      cases hf : pub.openings.find? (fun q => decide ((opening q t').position = pos')) with
      | none => rw [hf] at hleaf; cases hleaf
      | some q₀ =>
        rw [hf] at hleaf
        have hq₀ : q₀ ∈ pub.openings := List.mem_of_find?_eq_some hf
        have hpos₀ : (opening q₀ t').position = pos' := by
          have hp := List.find?_some hf; simp only [decide_eq_true_eq] at hp; exact hp
        have hne' : (t', 0, (opening q₀ t').position / 2 ^ 0) ≠ (t_tgt, k_tgt, pos_tgt) := by
          simpa [hpos₀] using hne
        have ha_ne : treeNodeAddrT H pub before 0 t' ((opening q₀ t').position / 2 ^ 0) ≠ a :=
          havoid 0 (Nat.le_refl 0) t' q₀ hq₀ hne'
        have haddr_eq : treeNodeAddrT H pub before 0 t' ((opening q₀ t').position / 2 ^ 0) = addr := by
          simp only [treeNodeAddrT, Nat.pow_zero, Nat.div_one, hpos₀]
          unfold pubLeafAddrAtT
          rw [hf]
          exact Option.some.inj hleaf
        rw [haddr_eq] at ha_ne
        simp [Function.update, ha_ne]
  | succ m ih =>
    intro hmk havoid t' pos' hne
    have hmlt : m < k_tgt := Nat.lt_of_succ_le hmk
    have havoid_m :
        ∀ (h' : Nat), h' ≤ m → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
          q₀ ∈ pub.openings →
          (t₀, h', (opening q₀ t₀).position / 2 ^ h') ≠ (t_tgt, k_tgt, pos_tgt) →
          treeNodeAddrT H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h') ≠ a :=
      fun h' hm => havoid h' (Nat.le_trans hm (Nat.le_succ m))
    simp only [treeValT]
    split_ifs with hany
    · obtain ⟨q₀, hq₀, hpos₀_dec⟩ := List.any_eq_true.mp hany
      have hpos₀ : (opening q₀ t').position / 2 ^ (m + 1) = pos' := by
        simp only [decide_eq_true_eq] at hpos₀_dec; exact hpos₀_dec
      have hl_ne : (t', m, 2 * pos') ≠ (t_tgt, k_tgt, pos_tgt) := by
        intro heq; have : m = k_tgt := congrArg (fun x => x.2.1) heq; omega
      have hr_ne : (t', m, 2 * pos' + 1) ≠ (t_tgt, k_tgt, pos_tgt) := by
        intro heq; have : m = k_tgt := congrArg (fun x => x.2.1) heq; omega
      have hlv := ih (Nat.le_of_lt hmlt) havoid_m t' (2 * pos') hl_ne
      have hrv := ih (Nat.le_of_lt hmlt) havoid_m t' (2 * pos' + 1) hr_ne
      rw [hlv, hrv]
      have hne' : (t', m + 1, (opening q₀ t').position / 2 ^ (m + 1)) ≠ (t_tgt, k_tgt, pos_tgt) := by
        simpa [hpos₀] using hne
      have ha_ne : treeNodeAddrT H pub before (m + 1) t' ((opening q₀ t').position / 2 ^ (m + 1)) ≠ a :=
        havoid (m + 1) (Nat.le_refl _) t' q₀ hq₀ hne'
      rw [hpos₀] at ha_ne
      change Function.update H a w (treeNodeAddrT H pub before (m + 1) t' pos') =
        H (treeNodeAddrT H pub before (m + 1) t' pos')
      simp [Function.update, ha_ne]
    · rfl

theorem treeValT_agree_up_to (O H : Bytes → State) (pub : PVSim.Causal.Publication)
    (before : TreeReader) :
    ∀ (l : Nat),
      (∀ (h' : Nat), h' ≤ l → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
        q₀ ∈ pub.openings →
        O (treeNodeAddrT H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h')) =
        H (treeNodeAddrT H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h'))) →
      ∀ (t' : Fin 3) (pos' : Nat),
        treeValT O pub before l t' pos' = treeValT H pub before l t' pos' := by
  intro l
  induction l with
  | zero =>
    intro hag t' pos'
    simp only [treeValT]
    cases hleaf : pubLeafAddrAtT pub t' pos' with
    | none => rfl
    | some addr =>
      dsimp only
      unfold pubLeafAddrAtT at hleaf
      cases hf : pub.openings.find? (fun q => decide ((opening q t').position = pos')) with
      | none => rw [hf] at hleaf; cases hleaf
      | some q₀ =>
        rw [hf] at hleaf
        have hq₀ : q₀ ∈ pub.openings := List.mem_of_find?_eq_some hf
        have hpos₀ : (opening q₀ t').position = pos' := by
          have hp := List.find?_some hf; simp only [decide_eq_true_eq] at hp; exact hp
        have haddr_eq : treeNodeAddrT H pub before 0 t' ((opening q₀ t').position / 2 ^ 0) = addr := by
          simp only [treeNodeAddrT, Nat.pow_zero, Nat.div_one, hpos₀]
          unfold pubLeafAddrAtT
          rw [hf]
          exact Option.some.inj hleaf
        have h0 := hag 0 (Nat.le_refl 0) t' q₀ hq₀
        rwa [haddr_eq] at h0
  | succ m ih =>
    intro hag t' pos'
    have hag_m :
        ∀ (h' : Nat), h' ≤ m → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
          q₀ ∈ pub.openings →
          O (treeNodeAddrT H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h')) =
          H (treeNodeAddrT H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h')) :=
      fun h' hm => hag h' (Nat.le_trans hm (Nat.le_succ m))
    simp only [treeValT]
    split_ifs with hany
    · obtain ⟨q₀, hq₀, hpos₀_dec⟩ := List.any_eq_true.mp hany
      have hpos₀ : (opening q₀ t').position / 2 ^ (m + 1) = pos' := by
        simp only [decide_eq_true_eq] at hpos₀_dec; exact hpos₀_dec
      rw [ih hag_m t' (2 * pos'), ih hag_m t' (2 * pos' + 1)]
      have hm1 := hag (m + 1) (Nat.le_refl _) t' q₀ hq₀
      rw [hpos₀] at hm1
      exact hm1
    · rfl

def recChildAddrT {D : Finset Bytes} (defaultState : State) (table : ↥D → State)
    (a0 : Bytes) (sibFn : Fin levelsPerCall → State) (sideFn : Fin levelsPerCall → Bool) :
    (k : Nat) → k < levelsPerCall → Bytes
  | 0, _ => a0
  | k + 1, hk =>
      let prev := recChildAddrT defaultState table a0 sibFn sideFn k (by omega)
      let w := tableLookup defaultState table prev
      if sideFn ⟨k, by omega⟩
      then AspisRR.BlitzB2cW2.node w (sibFn ⟨k, by omega⟩)
      else AspisRR.BlitzB2cW2.node (sibFn ⟨k, by omega⟩) w

theorem tableLookup_updateT {D : Finset Bytes} (defaultState : State)
    (table : ↥D → State) (a : ↥D) (w : State) :
    tableLookup defaultState (Function.update table a w) =
      Function.update (tableLookup defaultState table) a.1 w := by
  funext q
  unfold tableLookup
  by_cases hqa : q = a.1
  · subst hqa; simp [Function.update, a.2]
  · by_cases hqD : q ∈ D
    · have hne : (⟨q, hqD⟩ : ↥D) ≠ a := fun h => hqa (congrArg Subtype.val h)
      simp [Function.update, hqa, hqD, hne]
    · simp [Function.update, hqa, hqD]

theorem recChildAddrT_eq_treeNodeAddr {D : Finset Bytes} (defaultState : State)
    (table : ↥D → State) (pub : PVSim.Causal.Publication) (before : TreeReader)
    (t : Fin 3) (q : PVSim.Causal.QueryOpening8)
    (hq : q ∈ pub.openings) (hcoh : LeafCoherent pub) :
    let o := opening q t
    let a0 := AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt
    let sibFn : Fin levelsPerCall → State :=
      fun h' => treeValT (tableLookup defaultState table) pub before h'.val t (sibIdxT (o.position / 2 ^ h'.val))
    let sideFn : Fin levelsPerCall → Bool :=
      fun h' => decide ((o.position / 2 ^ h'.val) % 2 = 0)
    ∀ (k : Nat) (hk : k < levelsPerCall),
      recChildAddrT defaultState table a0 sibFn sideFn k hk =
        treeNodeAddrT (tableLookup defaultState table) pub before k t (o.position / 2 ^ k) := by
  intro o a0 sibFn sideFn k
  induction k with
  | zero =>
    intro _
    simp only [recChildAddrT, treeNodeAddrT, Nat.pow_zero, Nat.div_one]
    rw [pubLeafAddrAtT_eq_of_coherent pub hcoh t q hq]
  | succ k ih =>
    intro hk
    have hk' : k < levelsPerCall := by omega
    have hprev := ih hk'
    have hdiv : o.position / 2 ^ (k + 1) = (o.position / 2 ^ k) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    simp only [recChildAddrT, hprev]
    rw [hdiv]
    change (if sideFn ⟨k, hk'⟩ then _ else _) =
      AspisRR.BlitzB2cW2.node
        (treeValT (tableLookup defaultState table) pub before k t (2 * (o.position / 2 ^ k / 2)))
        (treeValT (tableLookup defaultState table) pub before k t (2 * (o.position / 2 ^ k / 2) + 1))
    have hval := treeValT_eq_lookup_treeNodeAddr (tableLookup defaultState table) pub before hcoh t q hq k
    have hpar_cases : (o.position / 2 ^ k) % 2 = 0 ∨ (o.position / 2 ^ k) % 2 = 1 := by omega
    rcases hpar_cases with hpar | hpar
    · have h1 : 2 * (o.position / 2 ^ k / 2) = o.position / 2 ^ k := by omega
      have h2 : 2 * (o.position / 2 ^ k / 2) + 1 = sibIdxT (o.position / 2 ^ k) := by
        unfold sibIdxT; simp [hpar]; omega
      simp only [sideFn, sibFn, hpar, decide_true, ↓reduceIte]
      rw [h2, h1, hval]
    · have h1 : 2 * (o.position / 2 ^ k / 2) = sibIdxT (o.position / 2 ^ k) := by
        unfold sibIdxT; simp [hpar]; omega
      have h2 : 2 * (o.position / 2 ^ k / 2) + 1 = o.position / 2 ^ k := by omega
      simp only [sideFn, sibFn]
      rw [if_neg (by simp [hpar]), h2, h1, hval]

end AspisRR.TableB4

#check @AspisRR.TableB4.card_allNodeAddrsT
#check @AspisRR.TableB4.treeValT_update_eq
#check @AspisRR.TableB4.recChildAddrT_eq_treeNodeAddr
#print axioms AspisRR.TableB4.recChildAddrT_eq_treeNodeAddr
