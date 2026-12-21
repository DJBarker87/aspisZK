import iff.Pin3TraceData

/-!
# Frozen `V2-PIN-3` Withdrawal Oracle Trace Proofs (`iff.Pin3Trace`)

Defines `frozenTrace : Exchange.Trace` (`1,287` queries from `model4/queries.bin`),
proves `CleanTrace 1287 frozenTrace`, O(1) lookup, exact `route` evaluation for
every squeeze entry, unique Merkle parent-child mapping (`parent_mem_unique`),
and the `≤ 63` leaf digest bound (`leaf_digests_card_le_63`).
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Iff.Accepting

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff V2.Refine.Iff.Fixture

/-! ### 1. Wire frames, openings, and `frozenTrace` -/

def fixtureFramePayload (r : ℕ) : Bytes :=
  if r = 4 then octets (mkDigest withdrawalRoot1)
  else if r = 16 then encoded 20 (wordAt withdrawalSemTotalNat)
  else if 17 ≤ r ∧ r ≤ 26 then encoded 540 (wordAt (withdrawalSemRoundsNat.getD (r - 17) 0))
  else if r = 27 then encoded 2400 (wordAt withdrawalSemAnswersNat)
  else if r = 30 then encoded 1800 (wordAt withdrawalOodAnswersNat)
  else if r = 31 then encoded 40 (wordAt withdrawalG0Nat)
  else if r = 32 then encoded 240 (wordAt withdrawalFold1Nat)
  else if r = 33 then octets (mkDigest withdrawalRoot2) ++ encoded 240 (wordAt withdrawalFold2Nat)
  else if r = 34 then encoded 2560 (wordAt withdrawalFinalTableNat)
  else if r = 49 then frozenClaimsBytes
  else if 50 ≤ r ∧ r ≤ 55 then encoded 80 (wordAt (withdrawalFinalRoundsNat.getD (r - 50) 0))
  else []

def fixtureFrame (r : ℕ) : Bytes :=
  match shape r with
  | some (tag, n) => [0, (160 + r).toUInt8] ++ tag ++ le32 n ++ fixtureFramePayload r
  | none => []

def openingLeaf0 (slot : ℕ) : Bytes :=
  [0x10, 0x71] ++
  (encoded 672 (wordAt (withdrawalOpenBaseNat.getD slot 0))).take 512 ++
  octets (mkDigest (withdrawalOpenSalt0.getD slot 0))

def openingLeaf1 (slot : ℕ) : Bytes :=
  [0x10, 0xf1] ++
  (encoded 672 (wordAt (withdrawalOpenBaseNat.getD slot 0))).drop 512 ++
  octets (mkDigest (withdrawalOpenSalt1.getD slot 0))

def openingLeaf2 (slot : ℕ) : Bytes :=
  [0x10, 0x72] ++
  encoded 160 (wordAt (withdrawalOpenFoldNat.getD slot 0)) ++
  octets (mkDigest (withdrawalOpenSalt2.getD slot 0))

def keyOfSpec (pin3 : Bool) (i : ℕ) : Bytes :=
  match specTag i with
  | 0 => (if pin3 then Pin3Wire.pin3Header else header) ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0)
  | 1 => octets (frozenDigest (specA i)) ++ fixtureFrame (specB i)
  | 2 => octets (frozenDigest (specA i)) ++ [1]
  | 3 => octets (frozenDigest (specA i)) ++ [1, (specB i).toUInt8]
  | 4 => octets (frozenDigest (specA i)) ++ [1, (specB i).toUInt8, (specC i).toUInt8]
  | 5 => octets (frozenDigest (specA i)) ++ [2]
  | 6 => octets (frozenDigest (specA i)) ++ [2, 0, 0, 0]
  | 7 => Exchange.reseed ++ octets (frozenDigest (specA i))
  | 8 => openingLeaf0 (specA i)
  | 9 => openingLeaf1 (specA i)
  | 10 => openingLeaf2 (specA i)
  | _ => branch (nodeRefDigest (specA i)) (nodeRefDigest (specB i))

private theorem reseed_length : Exchange.reseed.length = 34 := by decide

theorem keyOfSpec_0 {p i} (h : specTag i = 0) :
    keyOfSpec p i = (if p then Pin3Wire.pin3Header else header) ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0) := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_1 {p i} (h : specTag i = 1) :
    keyOfSpec p i = octets (frozenDigest (specA i)) ++ fixtureFrame (specB i) := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_2 {p i} (h : specTag i = 2) :
    keyOfSpec p i = octets (frozenDigest (specA i)) ++ [1] := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_3 {p i} (h : specTag i = 3) :
    keyOfSpec p i = octets (frozenDigest (specA i)) ++ [1, (specB i).toUInt8] := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_4 {p i} (h : specTag i = 4) :
    keyOfSpec p i = octets (frozenDigest (specA i)) ++ [1, (specB i).toUInt8, (specC i).toUInt8] := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_5 {p i} (h : specTag i = 5) :
    keyOfSpec p i = octets (frozenDigest (specA i)) ++ [2] := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_6 {p i} (h : specTag i = 6) :
    keyOfSpec p i = octets (frozenDigest (specA i)) ++ [2, 0, 0, 0] := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_7 {p i} (h : specTag i = 7) :
    keyOfSpec p i = Exchange.reseed ++ octets (frozenDigest (specA i)) := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_8 {p i} (h : specTag i = 8) :
    keyOfSpec p i = openingLeaf0 (specA i) := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_9 {p i} (h : specTag i = 9) :
    keyOfSpec p i = openingLeaf1 (specA i) := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_10 {p i} (h : specTag i = 10) :
    keyOfSpec p i = openingLeaf2 (specA i) := by
  unfold keyOfSpec; rw [h]; rfl
theorem keyOfSpec_11 {p i} (h : specTag i = 11) :
    keyOfSpec p i = branch (nodeRefDigest (specA i)) (nodeRefDigest (specB i)) := by
  unfold keyOfSpec; rw [h]; rfl

def frozenKey (i : Fin 1287) : Bytes := keyOfSpec true i.val
def mappedKey (i : Fin 1287) : Bytes := keyOfSpec false i.val

def frozenTrace : Exchange.Trace :=
  (List.ofFn fun i : Fin 1287 => (frozenKey i, frozenDigest i.val)).reverse

theorem frozenTrace_length : frozenTrace.length = 1287 := by
  rw [frozenTrace, List.length_reverse, List.length_ofFn]

theorem frozenTrace_entry (i : Fin 1287) :
    entry frozenTrace i = some (frozenKey i, frozenDigest i.val) := by
  unfold entry frozenTrace
  rw [List.head?_drop, List.getElem?_reverse (by rw [List.length_ofFn]; omega)]
  have hidx : 1287 - 1 - (1287 - (i.val + 1)) = i.val := by omega
  simp only [List.length_ofFn, hidx, List.getElem?_ofFn, i.isLt, ↓reduceDIte]

theorem frozenTrace_mem (i : Fin 1287) :
    (frozenKey i, frozenDigest i.val) ∈ frozenTrace := by
  have he := frozenTrace_entry i; unfold entry at he
  exact List.mem_of_mem_drop (List.mem_of_mem_head? he)

/-! ### 2. Digest, parent-child, and transcript-spec injectivity -/

private theorem digMono_all (r : ℕ) (hr : r + 1 < 1287) :
    frozenDigestNat (digUnrank r) < frozenDigestNat (digUnrank (r + 1)) := by
  have hm := digMono_all_bool r (by omega); unfold digMonoAt at hm; rw [ite_eq_left hr] at hm; exact of_decide_eq_true hm

private theorem pcMono_all (r : ℕ) (hr : r + 1 < 2068) :
    parentChildNat (pcUnrank r) < parentChildNat (pcUnrank (r + 1)) := by
  have hm := pcMono_all_bool r (by omega); unfold pcMonoAt at hm; rw [ite_eq_left hr] at hm; exact of_decide_eq_true hm

theorem frozenDigest_val (i : Fin 1287) : (frozenDigest i.val).val = frozenDigestNat i.val := by
  have hok := of_decide_eq_true (digOk_all i.val i.isLt)
  exact Nat.mod_eq_of_lt hok.2.2

theorem frozenDigest_inj {a b : Fin 1287} (hab : frozenDigest a.val = frozenDigest b.val) : a = b := by
  have hv : frozenDigestNat a.val = frozenDigestNat b.val := by
    rw [← frozenDigest_val a, ← frozenDigest_val b, hab]
  have ha := of_decide_eq_true (digOk_all a.val a.isLt)
  have hb := of_decide_eq_true (digOk_all b.val b.isLt)
  have hr : digRank a.val = digRank b.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h := strictMono_of_step (N := 1287) (fun r => frozenDigestNat (digUnrank r)) digMono_all _ _ hlt hb.1
      rw [ha.2.1, hb.2.1] at h; omega
    · have h := strictMono_of_step (N := 1287) (fun r => frozenDigestNat (digUnrank r)) digMono_all _ _ hgt ha.1
      rw [ha.2.1, hb.2.1] at h; omega
  exact Fin.ext (by rw [← ha.2.1, ← hb.2.1, hr])

theorem frozenDigest_injective : Function.Injective (fun i : Fin 1287 => frozenDigest i.val) :=
  fun _ _ h => frozenDigest_inj h

theorem parentChild_injective {c₁ c₂ : ℕ} (h₁ : c₁ < 2068) (h₂ : c₂ < 2068)
    (heq : mkDigest (parentChildNat c₁) = mkDigest (parentChildNat c₂)) : c₁ = c₂ := by
  have ho₁ := of_decide_eq_true (pcOk_all c₁ h₁)
  have ho₂ := of_decide_eq_true (pcOk_all c₂ h₂)
  have hv : parentChildNat c₁ = parentChildNat c₂ := by
    have h := congrArg Fin.val heq
    simp only [mkDigest, Nat.mod_eq_of_lt ho₁.2.2, Nat.mod_eq_of_lt ho₂.2.2] at h; exact h
  have hr : pcRank c₁ = pcRank c₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h := strictMono_of_step (N := 2068) (fun r => parentChildNat (pcUnrank r)) pcMono_all _ _ hlt ho₂.1
      rw [ho₁.2.1, ho₂.2.1] at h; omega
    · have h := strictMono_of_step (N := 2068) (fun r => parentChildNat (pcUnrank r)) pcMono_all _ _ hgt ho₁.1
      rw [ho₁.2.1, ho₂.2.1] at h; omega
  rw [← ho₁.2.1, ← ho₂.2.1, hr]

private theorem specWord_tx_inj {a b : ℕ} (ha : a < 190) (hb : b < 190)
    (ht : specTag a = specTag b) (hA : specA a = specA b)
    (hB : specB a = specB b) (hC : specC a = specC b) : a = b := by
  have hlt_w : ∀ i, frozenSpecWord i < 2 ^ 36 := fun i => Nat.mod_lt _ (by decide)
  have hw_eq : frozenSpecWord a = frozenSpecWord b := by
    have ha36 := hlt_w a; have hb36 := hlt_w b
    unfold specTag at ht; unfold specA at hA; unfold specB at hB; unfold specC at hC
    simp only [Nat.shiftRight_eq_div_pow] at hA hB hC
    omega
  have hoa := of_decide_eq_true (List.all_eq_true.mp txRank_ok a (List.mem_range.mpr ha))
  have hob := of_decide_eq_true (List.all_eq_true.mp txRank_ok b (List.mem_range.mpr hb))
  have hstep : ∀ r, r + 1 < 190 → frozenSpecWord (txUnrank r) < frozenSpecWord (txUnrank (r + 1)) :=
    fun r hr => of_decide_eq_true (List.all_eq_true.mp txMono_ok r (List.mem_range.mpr (by omega)))
  have hr : txRank a = txRank b := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h := strictMono_of_step (N := 190) (fun r => frozenSpecWord (txUnrank r)) hstep _ _ hlt hob.1
      rw [hoa.2, hob.2] at h; omega
    · have h := strictMono_of_step (N := 190) (fun r => frozenSpecWord (txUnrank r)) hstep _ _ hgt hoa.1
      rw [hoa.2, hob.2] at h; omega
  rw [← hoa.2, ← hob.2, hr]

/-! ### 3. Frame lengths (symbolic, zero `interval_cases` blowup), `swapHeader`, `mapTrace` -/

private def expectedPayloadLen (r : ℕ) : ℕ :=
  if r = 4 then 32 else if r = 16 then 20 else if 17 ≤ r ∧ r ≤ 26 then 540
  else if r = 27 then 2400 else if r = 30 then 1800 else if r = 31 then 40
  else if r = 32 then 240 else if r = 33 then 272 else if r = 34 then 2560
  else if r = 49 then 80 else if 50 ≤ r ∧ r ≤ 55 then 80 else 0

private theorem fixtureFramePayload_length_eq (r : ℕ) :
    (fixtureFramePayload r).length = expectedPayloadLen r := by
  unfold fixtureFramePayload expectedPayloadLen
  split_ifs <;> simp [octets_length', encoded_length, frozenClaimsBytes_length]

private theorem shape_none_of_ge_56 {r : ℕ} (hr : 56 ≤ r) : shape r = none := by
  unfold shape
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  split <;> first | omega | rfl

private theorem shape_props_56 :
    (List.range 56).all (fun r =>
      match shape r with
      | some (tag, n) =>
        let fl := 2 + tag.length + 4 + expectedPayloadLen r
        decide (expectedPayloadLen r = n ∧ fl ≠ 2110 ∧ fl ≠ 2107 ∧ fl ≠ 34 ∧ fl ≠ 514 ∧ fl ≠ 162 ∧
                32 + 6 + tag.length + n ≠ 2139 ∧ 32 + 6 + tag.length + n ≠ 546 ∧
                32 + 6 + tag.length + n ≠ 194 ∧ 32 + 6 + tag.length + n ≠ 66)
      | none => true) = true := by decide

theorem fixtureFramePayload_length (r : ℕ) :
    ∀ tag n, shape r = some (tag, n) → (fixtureFramePayload r).length = n := by
  intro tag n hs
  have hr : r < 56 := by by_contra hge; rw [shape_none_of_ge_56 (by omega)] at hs; cases hs
  have hp := List.all_eq_true.mp shape_props_56 r (List.mem_range.mpr hr)
  rw [hs] at hp
  rw [fixtureFramePayload_length_eq]
  exact (of_decide_eq_true hp).1

theorem fixtureFrame_length_bad (r : ℕ) :
    (fixtureFrame r).length ≠ 2110 ∧ (fixtureFrame r).length ≠ 2107 ∧
    (fixtureFrame r).length ≠ 34 ∧ (fixtureFrame r).length ≠ 514 ∧ (fixtureFrame r).length ≠ 162 := by
  by_cases hr : r < 56
  · have hp := List.all_eq_true.mp shape_props_56 r (List.mem_range.mpr hr)
    unfold fixtureFrame
    cases hs : shape r with
    | none => simp
    | some tn =>
      rcases tn with ⟨tag, n⟩
      rw [hs] at hp; have h := of_decide_eq_true hp
      have hlen : ([0, (160 + r).toUInt8] ++ tag ++ le32 n ++ fixtureFramePayload r).length =
          2 + tag.length + 4 + expectedPayloadLen r := by
        simp [le32, fixtureFramePayload_length_eq]; omega
      rw [hlen]; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · unfold fixtureFrame; rw [shape_none_of_ge_56 (by omega)]; simp

theorem fixtureFrame_head (r : ℕ) {tag n} (hs : shape r = some (tag, n)) :
    (fixtureFrame r)[0]? = some 0 ∧ (fixtureFrame r)[1]? = some (160 + r).toUInt8 := by
  unfold fixtureFrame; rw [hs]; simp

theorem openingLeaf0_length (slot : ℕ) : (openingLeaf0 slot).length = 546 := by
  simp [openingLeaf0, encoded_length, octets_length']
theorem openingLeaf1_length (slot : ℕ) : (openingLeaf1 slot).length = 194 := by
  simp [openingLeaf1, encoded_length, octets_length']
theorem openingLeaf2_length (slot : ℕ) : (openingLeaf2 slot).length = 194 := by
  simp [openingLeaf2, encoded_length, octets_length']

private theorem specTag_lt_12 (i : Fin 1287) : specTag i.val < 12 := by
  have h := specOk_all i.val i.isLt
  unfold specOkAt at h; dsimp only at h
  have h16 : specTag i.val < 16 := Nat.mod_lt _ (by decide)
  by_contra hge
  have : specTag i.val = 12 ∨ specTag i.val = 13 ∨ specTag i.val = 14 ∨ specTag i.val = 15 := by omega
  rcases this with e | e | e | e <;> simp [e] at h

theorem swapHeader_frozenKey (i : Fin 1287) :
    Pin3Wire.swapHeader (frozenKey i) = mappedKey i := by
  have ht := specTag_lt_12 i
  unfold frozenKey mappedKey
  match htag : specTag i.val with
  | 0 =>
    rw [keyOfSpec_0 htag, keyOfSpec_0 htag]; simp only [↓reduceIte, Bool.false_eq_true]
    exact Pin3Wire.swapHeader_pin3Initial fixturePubBytes (octets (mkDigest withdrawalRoot0))
      fixturePubBytes_length (octets_length' _)
  | 1 =>
    rw [keyOfSpec_1 htag, keyOfSpec_1 htag]
    have hb := fixtureFrame_length_bad (specB i.val)
    apply Pin3Wire.swapHeader_of_len_ne <;> rw [List.length_append, octets_length'] <;> omega
  | 2 => rw [keyOfSpec_2 htag, keyOfSpec_2 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> simp [octets_length']
  | 3 => rw [keyOfSpec_3 htag, keyOfSpec_3 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> simp [octets_length']
  | 4 => rw [keyOfSpec_4 htag, keyOfSpec_4 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> simp [octets_length']
  | 5 => rw [keyOfSpec_5 htag, keyOfSpec_5 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> simp [octets_length']
  | 6 => rw [keyOfSpec_6 htag, keyOfSpec_6 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> simp [octets_length']
  | 7 => rw [keyOfSpec_7 htag, keyOfSpec_7 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> simp [reseed_length, octets_length']
  | 8 => rw [keyOfSpec_8 htag, keyOfSpec_8 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> rw [openingLeaf0_length] <;> decide
  | 9 => rw [keyOfSpec_9 htag, keyOfSpec_9 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> rw [openingLeaf1_length] <;> decide
  | 10 => rw [keyOfSpec_10 htag, keyOfSpec_10 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> rw [openingLeaf2_length] <;> decide
  | 11 => rw [keyOfSpec_11 htag, keyOfSpec_11 htag]; apply Pin3Wire.swapHeader_of_len_ne <;> simp [branch, octets_length']
  | _ + 12 => omega

theorem mapTrace_frozenTrace_eq :
    Pin3Wire.mapTrace frozenTrace =
      (List.ofFn fun i : Fin 1287 => (mappedKey i, frozenDigest i.val)).reverse := by
  unfold Pin3Wire.mapTrace frozenTrace
  have hfn : (fun p : Bytes × Digest => (Pin3Wire.swapHeader p.1, p.2)) ∘
      (fun i : Fin 1287 => (frozenKey i, frozenDigest i.val)) =
      fun i : Fin 1287 => (mappedKey i, frozenDigest i.val) :=
    funext fun i => Prod.ext (swapHeader_frozenKey i) rfl
  rw [List.map_reverse, List.map_ofFn, hfn]

theorem mapTrace_frozenTrace_length : (Pin3Wire.mapTrace frozenTrace).length = 1287 := by
  rw [mapTrace_frozenTrace_eq, List.length_reverse, List.length_ofFn]

theorem mapTrace_frozenTrace_entry (i : Fin 1287) :
    entry (Pin3Wire.mapTrace frozenTrace) i = some (mappedKey i, frozenDigest i.val) := by
  rw [mapTrace_frozenTrace_eq]; unfold entry
  rw [List.head?_drop, List.getElem?_reverse (by rw [List.length_ofFn]; omega)]
  have hidx : 1287 - 1 - (1287 - (i.val + 1)) = i.val := by omega
  simp only [List.length_ofFn, hidx, List.getElem?_ofFn, i.isLt, ↓reduceDIte]

theorem mapTrace_frozenTrace_mem (i : Fin 1287) :
    (mappedKey i, frozenDigest i.val) ∈ Pin3Wire.mapTrace frozenTrace := by
  have he := mapTrace_frozenTrace_entry i; unfold entry at he
  exact List.mem_of_mem_drop (List.mem_of_mem_head? he)

theorem mem_mapTrace_frozenTrace_iff {k : Bytes} {d : Digest} :
    (k, d) ∈ Pin3Wire.mapTrace frozenTrace ↔ ∃ i : Fin 1287, mappedKey i = k ∧ frozenDigest i.val = d := by
  rw [mapTrace_frozenTrace_eq, List.mem_reverse, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, (Prod.mk.inj hi).1, (Prod.mk.inj hi).2⟩
  · rintro ⟨i, rfl, rfl⟩; exact ⟨i, rfl⟩

/-! ### 4. Key injectivity (`mappedKey_injective`, `frozenKey_injective`, `TraceConsistent`, `LeafInjective`) -/

private theorem toUInt8_toNat_eq' (n : ℕ) : n.toUInt8.toNat = n % 256 := by simp [Nat.toUInt8]

private theorem digest_branch_l (l r : Digest) : digest (branch l r) 2 = l := by
  have hlen : ([0x52, 2] : Bytes).length = 2 := rfl
  unfold branch digest
  have hget : ∀ j : Fin 32, (([0x52, 2] : Bytes) ++ octets l ++ octets r)[2 + j.val]? = (octets l)[j.val]? := by
    intro j
    rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
      show 2 + j.val - 2 = j.val by omega, List.getElem?_append_left (by rw [octets_length']; exact j.isLt)]
  simp only [hget]
  have hsymm : (fun j : Fin 32 => (⟨((octets l)[j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩ : Fin 256)) =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm l := by
    funext j; apply Fin.ext
    simp only [octets, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some,
      toUInt8_toNat_eq', Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm l j).isLt]
  rw [hsymm]; exact (finFunctionFinEquiv (m := 256) (n := 32)).apply_symm_apply l

private theorem digest_branch_r (l r : Digest) : digest (branch l r) 34 = r := by
  have hlen : (([0x52, 2] : Bytes) ++ octets l).length = 34 := by simp [octets_length']
  unfold branch digest
  have hget : ∀ j : Fin 32, (([0x52, 2] : Bytes) ++ octets l ++ octets r)[34 + j.val]? = (octets r)[j.val]? := by
    intro j
    rw [List.getElem?_append_right (by omega), hlen, show 34 + j.val - 34 = j.val by omega]
  simp only [hget]
  have hsymm : (fun j : Fin 32 => (⟨((octets r)[j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩ : Fin 256)) =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm r := by
    funext j; apply Fin.ext
    simp only [octets, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some,
      toUInt8_toNat_eq', Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm r j).isLt]
  rw [hsymm]; exact (finFunctionFinEquiv (m := 256) (n := 32)).apply_symm_apply r

private theorem digest_suffix_at (pre : Bytes) (d : Digest) :
    digest (pre ++ octets d) pre.length = d := by
  unfold digest
  have hget : ∀ j : Fin 32, (pre ++ octets d)[pre.length + j.val]? = (octets d)[j.val]? := by
    intro j
    rw [List.getElem?_append_right (by omega), show pre.length + j.val - pre.length = j.val by omega]
  simp only [hget]
  have hsymm : (fun j : Fin 32 => (⟨((octets d)[j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩ : Fin 256)) =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm d := by
    funext j; apply Fin.ext
    simp only [octets, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some,
      toUInt8_toNat_eq', Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm d j).isLt]
  rw [hsymm]; exact (finFunctionFinEquiv (m := 256) (n := 32)).apply_symm_apply d

private theorem leaf0_inj {a b : ℕ} (ha : a < 21) (hb : b < 21) (h : openingLeaf0 a = openingLeaf0 b) : a = b := by
  have hdig := congrArg (fun xs => digest xs 514) h
  have hlen : ∀ k, (([0x10, 0x71] : Bytes) ++ (encoded 672 (wordAt (withdrawalOpenBaseNat.getD k 0))).take 512).length = 514 := by
    intro k; simp [encoded_length]
  have hda : digest (openingLeaf0 a) 514 = mkDigest (withdrawalOpenSalt0.getD a 0) := by
    unfold openingLeaf0; rw [← hlen a]; exact digest_suffix_at _ _
  have hdb : digest (openingLeaf0 b) 514 = mkDigest (withdrawalOpenSalt0.getD b 0) := by
    unfold openingLeaf0; rw [← hlen b]; exact digest_suffix_at _ _
  rw [hda, hdb] at hdig
  rcases of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp salts0_nodup) a (List.mem_range.mpr ha))) b (List.mem_range.mpr hb)) with rfl | hne
  · rfl
  · exact (hne (congrArg Fin.val hdig)).elim

private theorem leaf1_inj {a b : ℕ} (ha : a < 21) (hb : b < 21) (h : openingLeaf1 a = openingLeaf1 b) : a = b := by
  have hdig := congrArg (fun xs => digest xs 162) h
  have hlen : ∀ k, (([0x10, 0xf1] : Bytes) ++ (encoded 672 (wordAt (withdrawalOpenBaseNat.getD k 0))).drop 512).length = 162 := by
    intro k; simp [encoded_length]
  have hda : digest (openingLeaf1 a) 162 = mkDigest (withdrawalOpenSalt1.getD a 0) := by
    unfold openingLeaf1; rw [← hlen a]; exact digest_suffix_at _ _
  have hdb : digest (openingLeaf1 b) 162 = mkDigest (withdrawalOpenSalt1.getD b 0) := by
    unfold openingLeaf1; rw [← hlen b]; exact digest_suffix_at _ _
  rw [hda, hdb] at hdig
  rcases of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp salts1_nodup) a (List.mem_range.mpr ha))) b (List.mem_range.mpr hb)) with rfl | hne
  · rfl
  · exact (hne (congrArg Fin.val hdig)).elim

private theorem leaf2_inj {a b : ℕ} (ha : a < 21) (hb : b < 21) (h : openingLeaf2 a = openingLeaf2 b) : a = b := by
  have hdig := congrArg (fun xs => digest xs 162) h
  have hlen : ∀ k, (([0x10, 0x72] : Bytes) ++ encoded 160 (wordAt (withdrawalOpenFoldNat.getD k 0))).length = 162 := by
    intro k; simp [encoded_length]
  have hda : digest (openingLeaf2 a) 162 = mkDigest (withdrawalOpenSalt2.getD a 0) := by
    unfold openingLeaf2; rw [← hlen a]; exact digest_suffix_at _ _
  have hdb : digest (openingLeaf2 b) 162 = mkDigest (withdrawalOpenSalt2.getD b 0) := by
    unfold openingLeaf2; rw [← hlen b]; exact digest_suffix_at _ _
  rw [hda, hdb] at hdig
  rcases of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp salts2_nodup) a (List.mem_range.mpr ha))) b (List.mem_range.mpr hb)) with rfl | hne
  · rfl
  · exact (hne (congrArg Fin.val hdig)).elim

private def keyTag (k : Bytes) : ℕ :=
  if k.length = 2139 then 0
  else if k.length = 66 ∧ k.take 2 = [0x52, 2] then 11
  else if k.length = 66 ∧ k.take 34 = Exchange.reseed then 7
  else if k.length = 546 ∧ k.take 2 = [0x10, 0x71] then 8
  else if k.length = 194 ∧ k.take 2 = [0x10, 0xf1] then 9
  else if k.length = 194 ∧ k.take 2 = [0x10, 0x72] then 10
  else if k.length = 33 ∧ k[32]? = some 1 then 2
  else if k.length = 34 ∧ k[32]? = some 1 then 3
  else if k.length = 35 ∧ k[32]? = some 1 then 4
  else if k.length = 33 ∧ k[32]? = some 2 then 5
  else if k.length = 36 ∧ k[32]? = some 2 then 6
  else 1

private theorem keyTag_mappedKey (i : Fin 1287) : keyTag (mappedKey i) = specTag i.val := by
  have hlt := specTag_lt_12 i
  have hwf := specOk_all i.val i.isLt; unfold specOkAt at hwf; dsimp only at hwf
  unfold mappedKey
  match htag : specTag i.val with
  | 0 =>
    rw [keyOfSpec_0 htag]; unfold keyTag
    simp [Pin3Wire.header_length, fixturePubBytes_length, octets_length']
  | 1 =>
    rw [keyOfSpec_1 htag]; rw [htag] at hwf; have hw := of_decide_eq_true hwf
    obtain ⟨⟨tag, n⟩, hsh⟩ := Option.isSome_iff_exists.mp hw.2.2.2.1
    have hb := fixtureFrame_length_bad (specB i.val)
    have hge6 : 6 ≤ (fixtureFrame (specB i.val)).length := by
      unfold fixtureFrame; rw [hsh]; simp [le32]; omega
    have hlen : (octets (frozenDigest (specA i.val)) ++ fixtureFrame (specB i.val)).length =
        32 + (fixtureFrame (specB i.val)).length := by rw [List.length_append, octets_length']
    have h32 : (octets (frozenDigest (specA i.val)) ++ fixtureFrame (specB i.val))[32]? = some 0 := by
      rw [List.getElem?_append_right (by rw [octets_length']), octets_length', Nat.sub_self]
      exact (fixtureFrame_head _ hsh).1
    have hnr : ¬((octets (frozenDigest (specA i.val)) ++ fixtureFrame (specB i.val)).length = 66 ∧
        (octets (frozenDigest (specA i.val)) ++ fixtureFrame (specB i.val)).take 34 = Exchange.reseed) := by
      intro ⟨_, htk⟩
      have h := congrArg (·[32]?) htk
      rw [List.getElem?_take_of_lt (by decide : 32 < 34), h32] at h
      exact (by decide : (some (0 : UInt8)) ≠ Exchange.reseed[32]?) h
    unfold keyTag
    rw [ite_eq_right (by omega), ite_eq_right (fun h => hb.2.2.1 (by omega)), ite_eq_right hnr,
      ite_eq_right (fun h => hb.2.2.2.1 (by omega)), ite_eq_right (fun h => hb.2.2.2.2 (by omega)),
      ite_eq_right (fun h => hb.2.2.2.2 (by omega)), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  | 2 =>
    rw [keyOfSpec_2 htag]
    have h32 : (octets (frozenDigest (specA i.val)) ++ [1])[32]? = some 1 := by
      rw [List.getElem?_append_right (by rw [octets_length']), octets_length']; rfl
    unfold keyTag; simp [octets_length', h32]
  | 3 =>
    rw [keyOfSpec_3 htag]
    have h32 : (octets (frozenDigest (specA i.val)) ++ [1, (specB i.val).toUInt8])[32]? = some 1 := by
      rw [List.getElem?_append_right (by rw [octets_length']), octets_length']; rfl
    unfold keyTag; simp [octets_length', h32]
  | 4 =>
    rw [keyOfSpec_4 htag]
    have h32 : (octets (frozenDigest (specA i.val)) ++ [1, (specB i.val).toUInt8, (specC i.val).toUInt8])[32]? = some 1 := by
      rw [List.getElem?_append_right (by rw [octets_length']), octets_length']; rfl
    unfold keyTag; simp [octets_length', h32]
  | 5 =>
    rw [keyOfSpec_5 htag]
    have h32 : (octets (frozenDigest (specA i.val)) ++ [2])[32]? = some 2 := by
      rw [List.getElem?_append_right (by rw [octets_length']), octets_length']; rfl
    unfold keyTag; simp [octets_length', h32]
  | 6 =>
    rw [keyOfSpec_6 htag]
    have h32 : (octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0])[32]? = some 2 := by
      rw [List.getElem?_append_right (by rw [octets_length']), octets_length']; rfl
    unfold keyTag; simp [octets_length', h32]
  | 7 =>
    rw [keyOfSpec_7 htag]
    have hlen : (Exchange.reseed ++ octets (frozenDigest (specA i.val))).length = 66 := by
      simp [reseed_length, octets_length']
    have htk2 : (Exchange.reseed ++ octets (frozenDigest (specA i.val))).take 2 = [0x55, 0x4e] := by
      rw [List.take_append_of_le_length (by decide)]; decide
    have htk34 : (Exchange.reseed ++ octets (frozenDigest (specA i.val))).take 34 = Exchange.reseed := by
      rw [show (34 : ℕ) = Exchange.reseed.length by decide, List.take_left]
    unfold keyTag; simp [hlen, htk2, htk34]
  | 8 =>
    rw [keyOfSpec_8 htag]
    have htk : (openingLeaf0 (specA i.val)).take 2 = [0x10, 0x71] := by
      unfold openingLeaf0; rw [List.append_assoc]; rfl
    unfold keyTag; simp [openingLeaf0_length, htk]
  | 9 =>
    rw [keyOfSpec_9 htag]
    have htk : (openingLeaf1 (specA i.val)).take 2 = [0x10, 0xf1] := by
      unfold openingLeaf1; rw [List.append_assoc]; rfl
    unfold keyTag; simp [openingLeaf1_length, htk]
  | 10 =>
    rw [keyOfSpec_10 htag]
    have htk : (openingLeaf2 (specA i.val)).take 2 = [0x10, 0x72] := by
      unfold openingLeaf2; rw [List.append_assoc]; rfl
    unfold keyTag; simp [openingLeaf2_length, htk]
  | 11 =>
    rw [keyOfSpec_11 htag]
    have hlen : (branch (nodeRefDigest (specA i.val)) (nodeRefDigest (specB i.val))).length = 66 := by
      simp [branch, octets_length']
    have htk : (branch (nodeRefDigest (specA i.val)) (nodeRefDigest (specB i.val))).take 2 = [0x52, 2] := by
      unfold branch; rw [List.append_assoc]; rfl
    unfold keyTag; simp [hlen, htk]
  | _ + 12 => omega

theorem mappedKey_injective : Function.Injective mappedKey := by
  intro a b hab
  have ht_eq : specTag a.val = specTag b.val := by
    rw [← keyTag_mappedKey a, ← keyTag_mappedKey b, hab]
  have hlt := specTag_lt_12 a
  have hwfa := specOk_all a.val a.isLt; unfold specOkAt at hwfa; dsimp only at hwfa
  have hwfb := specOk_all b.val b.isLt; unfold specOkAt at hwfb; dsimp only at hwfb
  unfold mappedKey at hab
  match htag : specTag a.val with
  | 0 =>
    have htb : specTag b.val = 0 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb
    exact Fin.ext ((of_decide_eq_true hwfa).1.trans (of_decide_eq_true hwfb).1.symm)
  | 1 =>
    have htb : specTag b.val = 1 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_1 htag, keyOfSpec_1 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA : specA a.val = specA b.val := by
      have hd := congrArg (fun xs => digest xs 0) hab; rw [digest_prefix, digest_prefix] at hd
      exact congrArg Fin.val (frozenDigest_inj (a := ⟨specA a.val, by omega⟩) (b := ⟨specA b.val, by omega⟩) hd)
    obtain ⟨⟨_, _⟩, hs1⟩ := Option.isSome_iff_exists.mp hwa.2.2.2.1
    obtain ⟨⟨_, _⟩, hs2⟩ := Option.isSome_iff_exists.mp hwb.2.2.2.1
    have h33 := congrArg (·[33]?) hab
    rw [List.getElem?_append_right (by rw [octets_length']; omega),
        List.getElem?_append_right (by rw [octets_length']; omega)] at h33
    simp only [octets_length'] at h33
    rw [show 33 - 32 = 1 by decide, (fixtureFrame_head _ hs1).2, (fixtureFrame_head _ hs2).2] at h33
    have hB : specB a.val = specB b.val := by
      have h := congrArg UInt8.toNat (Option.some.inj h33); simp only [toUInt8_toNat_eq'] at h; omega
    exact Fin.ext (specWord_tx_inj hwa.2.1 hwb.2.1 ht_eq hA hB (hwa.2.2.2.2.2.trans hwb.2.2.2.2.2.symm))
  | 2 =>
    have htb : specTag b.val = 2 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_2 htag, keyOfSpec_2 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA : specA a.val = specA b.val := by
      have hd := congrArg (fun xs => digest xs 0) hab; rw [digest_prefix, digest_prefix] at hd
      exact congrArg Fin.val (frozenDigest_inj (a := ⟨specA a.val, by omega⟩) (b := ⟨specA b.val, by omega⟩) hd)
    exact Fin.ext (specWord_tx_inj hwa.2.1 hwb.2.1 ht_eq hA (hwa.2.2.2.1.trans hwb.2.2.2.1.symm) (hwa.2.2.2.2.trans hwb.2.2.2.2.symm))
  | 3 =>
    have htb : specTag b.val = 3 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_3 htag, keyOfSpec_3 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA : specA a.val = specA b.val := by
      have hd := congrArg (fun xs => digest xs 0) hab; rw [digest_prefix, digest_prefix] at hd
      exact congrArg Fin.val (frozenDigest_inj (a := ⟨specA a.val, by omega⟩) (b := ⟨specA b.val, by omega⟩) hd)
    have h33 := congrArg (·[33]?) hab
    rw [List.getElem?_append_right (by rw [octets_length']; omega),
        List.getElem?_append_right (by rw [octets_length']; omega), octets_length'] at h33
    have hB : specB a.val = specB b.val := by
      have h := congrArg UInt8.toNat (Option.some.inj h33); simp only [toUInt8_toNat_eq'] at h; omega
    exact Fin.ext (specWord_tx_inj hwa.2.1 hwb.2.1 ht_eq hA hB (hwa.2.2.2.2.trans hwb.2.2.2.2.symm))
  | 4 =>
    have htb : specTag b.val = 4 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_4 htag, keyOfSpec_4 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA : specA a.val = specA b.val := by
      have hd := congrArg (fun xs => digest xs 0) hab; rw [digest_prefix, digest_prefix] at hd
      exact congrArg Fin.val (frozenDigest_inj (a := ⟨specA a.val, by omega⟩) (b := ⟨specA b.val, by omega⟩) hd)
    have h33 := congrArg (·[33]?) hab; have h34 := congrArg (·[34]?) hab
    rw [List.getElem?_append_right (by rw [octets_length']; omega),
        List.getElem?_append_right (by rw [octets_length']; omega), octets_length'] at h33 h34
    have hB : specB a.val = specB b.val := by
      have h := congrArg UInt8.toNat (Option.some.inj h33); simp only [toUInt8_toNat_eq'] at h; omega
    have hC : specC a.val = specC b.val := by
      have h := congrArg UInt8.toNat (Option.some.inj h34); simp only [toUInt8_toNat_eq'] at h; omega
    exact Fin.ext (specWord_tx_inj hwa.2.1 hwb.2.1 ht_eq hA hB hC)
  | 5 =>
    have htb : specTag b.val = 5 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_5 htag, keyOfSpec_5 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA : specA a.val = specA b.val := by
      have hd := congrArg (fun xs => digest xs 0) hab; rw [digest_prefix, digest_prefix] at hd
      exact congrArg Fin.val (frozenDigest_inj (a := ⟨specA a.val, by omega⟩) (b := ⟨specA b.val, by omega⟩) hd)
    exact Fin.ext (specWord_tx_inj hwa.2.1 hwb.2.1 ht_eq hA (hwa.2.2.2.1.trans hwb.2.2.2.1.symm) (hwa.2.2.2.2.trans hwb.2.2.2.2.symm))
  | 6 =>
    have htb : specTag b.val = 6 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_6 htag, keyOfSpec_6 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA : specA a.val = specA b.val := by
      have hd := congrArg (fun xs => digest xs 0) hab; rw [digest_prefix, digest_prefix] at hd
      exact congrArg Fin.val (frozenDigest_inj (a := ⟨specA a.val, by omega⟩) (b := ⟨specA b.val, by omega⟩) hd)
    exact Fin.ext (specWord_tx_inj hwa.2.1 hwb.2.1 ht_eq hA (hwa.2.2.2.1.trans hwb.2.2.2.1.symm) (hwa.2.2.2.2.trans hwb.2.2.2.2.symm))
  | 7 =>
    have htb : specTag b.val = 7 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_7 htag, keyOfSpec_7 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA : specA a.val = specA b.val := by
      have hd := congrArg (fun xs => digest xs 34) hab
      have hlen : Exchange.reseed.length = 34 := by decide
      rw [← hlen, digest_suffix_at, digest_suffix_at] at hd
      exact congrArg Fin.val (frozenDigest_inj (a := ⟨specA a.val, by omega⟩) (b := ⟨specA b.val, by omega⟩) hd)
    exact Fin.ext (specWord_tx_inj hwa.2.1 hwb.2.1 ht_eq hA (hwa.2.2.2.1.trans hwb.2.2.2.1.symm) (hwa.2.2.2.2.trans hwb.2.2.2.2.symm))
  | 8 =>
    have htb : specTag b.val = 8 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_8 htag, keyOfSpec_8 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA := leaf0_inj hwa.2.1 hwb.2.1 hab
    exact Fin.ext (by rw [← hwa.2.2, ← hwb.2.2, hA])
  | 9 =>
    have htb : specTag b.val = 9 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_9 htag, keyOfSpec_9 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA := leaf1_inj hwa.2.1 hwb.2.1 hab
    exact Fin.ext (by rw [← hwa.2.2, ← hwb.2.2, hA])
  | 10 =>
    have htb : specTag b.val = 10 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_10 htag, keyOfSpec_10 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hA := leaf2_inj hwa.2.1 hwb.2.1 hab
    exact Fin.ext (by rw [← hwa.2.2, ← hwb.2.2, hA])
  | 11 =>
    have htb : specTag b.val = 11 := ht_eq.symm.trans htag
    rw [htag] at hwfa; rw [htb] at hwfb; rw [keyOfSpec_11 htag, keyOfSpec_11 htb] at hab
    have hwa := of_decide_eq_true hwfa; have hwb := of_decide_eq_true hwfb
    have hl : nodeRefDigest (specA a.val) = nodeRefDigest (specA b.val) := by
      have h := congrArg (fun xs => digest xs 2) hab; rwa [digest_branch_l, digest_branch_l] at h
    have hpc_a : parentChildNat (2 * parentOrd a.val) = nodeRefNat (specA a.val) := by
      unfold parentChildNat; simp only [Nat.mul_div_right _ (by decide : 0 < 2), hwa.2.2, Nat.mul_mod_right, ↓reduceIte]
    have hpc_b : parentChildNat (2 * parentOrd b.val) = nodeRefNat (specA b.val) := by
      unfold parentChildNat; simp only [Nat.mul_div_right _ (by decide : 0 < 2), hwb.2.2, Nat.mul_mod_right, ↓reduceIte]
    have heq := parentChild_injective (c₁ := 2 * parentOrd a.val) (c₂ := 2 * parentOrd b.val)
      (by omega) (by omega) (by rw [hpc_a, hpc_b]; exact hl)
    exact Fin.ext (by rw [← hwa.2.2, ← hwb.2.2, show parentOrd a.val = parentOrd b.val by omega])
  | _ + 12 => omega

theorem frozenKey_injective : Function.Injective frozenKey := fun a b hab =>
  mappedKey_injective (by rw [← swapHeader_frozenKey a, ← swapHeader_frozenKey b, hab])

theorem frozenTrace_consistent : TraceConsistent frozenTrace := by
  intro k d₁ d₂ h₁ h₂
  rw [frozenTrace, List.mem_reverse, List.mem_ofFn] at h₁ h₂
  obtain ⟨i₁, hi₁⟩ := h₁; obtain ⟨i₂, hi₂⟩ := h₂
  have heq := frozenKey_injective ((Prod.mk.inj hi₁).1.trans (Prod.mk.inj hi₂).1.symm)
  subst heq; exact (Prod.mk.inj hi₁).2.symm.trans (Prod.mk.inj hi₂).2

theorem frozenTrace_leafInjective : LeafInjective (Pin3Wire.mapTrace frozenTrace) := by
  intro x y d hx hy _ _
  obtain ⟨i₁, rfl, hd₁⟩ := mem_mapTrace_frozenTrace_iff.mp hx
  obtain ⟨i₂, rfl, hd₂⟩ := mem_mapTrace_frozenTrace_iff.mp hy
  have heq := frozenDigest_inj (hd₁.trans hd₂.symm)
  subst heq; rfl

theorem mapTrace_keys_nodup : ((Pin3Wire.mapTrace frozenTrace).map Prod.fst).Nodup := by
  rw [mapTrace_frozenTrace_eq, List.map_reverse, List.nodup_reverse, List.map_ofFn]
  exact List.nodup_ofFn.mpr mappedKey_injective

theorem lookup_of_nodup {t : Exchange.Trace} (hnd : (t.map Prod.fst).Nodup)
    {k : Bytes} {d : Digest} (hmem : (k, d) ∈ t) : t.lookup k = some d := by
  induction t with
  | nil => cases hmem
  | cons a t ih =>
    obtain ⟨k₀, d₀⟩ := a
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; simp [List.lookup]
    · have hne : k ≠ k₀ := fun heq => hnd.1 (List.mem_map.mpr ⟨(k, d), htail, heq⟩)
      have hbeq : (k == k₀) = false := beq_eq_false_iff_ne.mpr hne
      simp only [List.lookup, hbeq]; exact ih hnd.2 htail

private theorem mem_of_lookup_eq_some {α β : Type _} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    obtain ⟨k₀, v₀⟩ := a
    simp only [List.lookup] at h
    cases hb : (k == k₀)
    · rw [hb] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [hb] at h; cases h; rw [beq_iff_eq.mp hb]; exact List.mem_cons_self

theorem mapTrace_lookup_eq (i : Fin 1287) :
    (Pin3Wire.mapTrace frozenTrace).lookup (mappedKey i) = some (frozenDigest i.val) :=
  lookup_of_nodup mapTrace_keys_nodup (mapTrace_frozenTrace_mem i)

theorem mapTrace_fresh (i : Fin 1287) :
    Fresh (Pin3Wire.mapTrace frozenTrace) i (mappedKey i) (frozenDigest i.val) := by
  refine ⟨mapTrace_frozenTrace_entry i, ?_⟩
  rw [List.lookup_eq_none_iff]
  intro p hp
  rw [bne_iff_ne]
  intro heq
  obtain ⟨j, hjk, _⟩ := mem_mapTrace_frozenTrace_iff.mp (List.mem_of_mem_drop hp)
  have hij : i = j := mappedKey_injective (heq.trans hjk.symm); subst hij
  have hdrop : (Pin3Wire.mapTrace frozenTrace).drop (1287 - (i.val + 1)) =
      (mappedKey i, frozenDigest i.val) :: beforeRead (Pin3Wire.mapTrace frozenTrace) i := by
    have h1 : ((Pin3Wire.mapTrace frozenTrace).drop (1287 - (i.val + 1))).head? = some (mappedKey i, frozenDigest i.val) :=
      mapTrace_frozenTrace_entry i
    unfold beforeRead
    rw [show 1287 - i.val = (1287 - (i.val + 1)) + 1 by omega, ← List.drop_drop]
    generalize (Pin3Wire.mapTrace frozenTrace).drop (1287 - (i.val + 1)) = rest at h1 ⊢
    cases rest with | nil => cases h1 | cons _ _ => cases h1; rfl
  have hnd_drop : (((Pin3Wire.mapTrace frozenTrace).drop (1287 - (i.val + 1))).map Prod.fst).Nodup := by
    rw [List.map_drop]; exact mapTrace_keys_nodup.drop
  rw [hdrop, List.map_cons, List.nodup_cons] at hnd_drop
  exact hnd_drop.1 (List.mem_map.mpr ⟨p, hp, hjk.symm⟩)

/-! ### 5. `OrderedStates`, `Uncontested`, and `CleanTrace 1287 frozenTrace` -/

private theorem not_framed_of_len {k : Bytes} (h : k.length ∈ [2139, 546, 194, 66]) :
    ∀ r, ¬ framed k r := by
  intro r ⟨tag, n, hsh, hlen, _⟩
  have hr : r < 56 := by by_contra hge; rw [shape_none_of_ge_56 (by omega)] at hsh; cases hsh
  have hp := List.all_eq_true.mp shape_props_56 r (List.mem_range.mpr hr)
  rw [hsh] at hp; have hok := of_decide_eq_true hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e | e | e | e <;> omega

theorem frozenTrace_ordered : OrderedStates (Pin3Wire.mapTrace frozenTrace) 1287 where
  size := mapTrace_frozenTrace_length
  first := by
    intro x d hl
    obtain ⟨i, hi1, hi2⟩ := mem_mapTrace_frozenTrace_iff.mp (mem_of_lookup_eq_some hl)
    rw [← hi1, ← hi2]
    exact ⟨i, mapTrace_fresh i⟩
  separate := by
    intro x y d hx hy _ _
    obtain ⟨i₁, rfl, hd₁⟩ := mem_mapTrace_frozenTrace_iff.mp hx
    obtain ⟨i₂, rfl, hd₂⟩ := mem_mapTrace_frozenTrace_iff.mp hy
    have heq := frozenDigest_inj (hd₁.trans hd₂.symm); subst heq; rfl
  earlier := by
    intro a b x y d hfa hfb _ hcons
    have hae := hfa.1; rw [mapTrace_frozenTrace_entry] at hae
    have hbe := hfb.1; rw [mapTrace_frozenTrace_entry] at hbe
    have hda : frozenDigest a.val = digest y 0 := (Prod.mk.inj (Option.some.inj hae)).2
    have hy : mappedKey b = y := (Prod.mk.inj (Option.some.inj hbe)).1; subst hy
    have hlt := specTag_lt_12 b
    have hwfb := specOk_all b.val b.isLt; unfold specOkAt at hwfb; dsimp only at hwfb
    have hnon_cons : ∀ (hlen : (mappedKey b).length ∈ [2139, 546, 194, 66]), False := fun hlen => by
      rcases hcons with ⟨r, hr⟩ | hadv | ⟨_, hle, _⟩
      · exact not_framed_of_len hlen r hr
      · have h := congrArg List.length hadv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
        rcases hlen with e | e | e | e <;> simp [e] at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
        rcases hlen with e | e | e | e <;> omega
    match htag : specTag b.val with
    | 0 =>
      exact (hnon_cons (by unfold mappedKey; rw [keyOfSpec_0 htag]; simp [Pin3Wire.header_length, fixturePubBytes_length, octets_length'])).elim
    | 1 =>
      rw [htag] at hwfb; have hw := of_decide_eq_true hwfb
      have hd : digest (mappedKey b) 0 = frozenDigest (specA b.val) := by
        unfold mappedKey; rw [keyOfSpec_1 htag]; exact digest_prefix _ _
      rw [hd] at hda; rw [frozenDigest_inj (b := ⟨specA b.val, by omega⟩) hda]; exact Fin.mk_lt_mk.mpr hw.2.2.1
    | 2 =>
      rw [htag] at hwfb; have hw := of_decide_eq_true hwfb
      have hd : digest (mappedKey b) 0 = frozenDigest (specA b.val) := by
        unfold mappedKey; rw [keyOfSpec_2 htag]; exact digest_prefix _ _
      rw [hd] at hda; rw [frozenDigest_inj (b := ⟨specA b.val, by omega⟩) hda]; exact Fin.mk_lt_mk.mpr hw.2.2.1
    | 3 =>
      rw [htag] at hwfb; have hw := of_decide_eq_true hwfb
      have hd : digest (mappedKey b) 0 = frozenDigest (specA b.val) := by
        unfold mappedKey; rw [keyOfSpec_3 htag]; exact digest_prefix _ _
      rw [hd] at hda; rw [frozenDigest_inj (b := ⟨specA b.val, by omega⟩) hda]; exact Fin.mk_lt_mk.mpr hw.2.2.1
    | 4 =>
      rw [htag] at hwfb; have hw := of_decide_eq_true hwfb
      have hd : digest (mappedKey b) 0 = frozenDigest (specA b.val) := by
        unfold mappedKey; rw [keyOfSpec_4 htag]; exact digest_prefix _ _
      rw [hd] at hda; rw [frozenDigest_inj (b := ⟨specA b.val, by omega⟩) hda]; exact Fin.mk_lt_mk.mpr hw.2.2.1
    | 5 =>
      rw [htag] at hwfb; have hw := of_decide_eq_true hwfb
      have hd : digest (mappedKey b) 0 = frozenDigest (specA b.val) := by
        unfold mappedKey; rw [keyOfSpec_5 htag]; exact digest_prefix _ _
      rw [hd] at hda; rw [frozenDigest_inj (b := ⟨specA b.val, by omega⟩) hda]; exact Fin.mk_lt_mk.mpr hw.2.2.1
    | 6 =>
      rw [htag] at hwfb; have hw := of_decide_eq_true hwfb
      have hd : digest (mappedKey b) 0 = frozenDigest (specA b.val) := by
        unfold mappedKey; rw [keyOfSpec_6 htag]; exact digest_prefix _ _
      rw [hd] at hda; rw [frozenDigest_inj (b := ⟨specA b.val, by omega⟩) hda]; exact Fin.mk_lt_mk.mpr hw.2.2.1
    | 7 =>
      exact (hnon_cons (by unfold mappedKey; rw [keyOfSpec_7 htag]; simp [reseed_length, octets_length'])).elim
    | 8 =>
      exact (hnon_cons (by unfold mappedKey; rw [keyOfSpec_8 htag]; simp [openingLeaf0_length])).elim
    | 9 =>
      exact (hnon_cons (by unfold mappedKey; rw [keyOfSpec_9 htag]; simp [openingLeaf1_length])).elim
    | 10 =>
      exact (hnon_cons (by unfold mappedKey; rw [keyOfSpec_10 htag]; simp [openingLeaf2_length])).elim
    | 11 =>
      exact (hnon_cons (by unfold mappedKey; rw [keyOfSpec_11 htag]; simp [branch, octets_length'])).elim
    | _ + 12 => omega

private theorem stateKey_of_tag (i : Fin 1287) (h : specTag i.val = 0 ∨ specTag i.val = 1 ∨ specTag i.val = 5) :
    StateKey (mappedKey i) := by
  have hwf := specOk_all i.val i.isLt; unfold specOkAt at hwf; dsimp only at hwf
  unfold mappedKey
  rcases h with ht | ht | ht
  · rw [keyOfSpec_0 ht]; simp only [Bool.false_eq_true, ↓reduceIte]; right; right
    refine ⟨by simp [Pin3Wire.header_length, fixturePubBytes_length, octets_length'], ?_⟩
    rw [List.append_assoc, List.take_left]
  · rw [ht] at hwf; rw [keyOfSpec_1 ht]; have hw := of_decide_eq_true hwf
    obtain ⟨⟨tag, n⟩, hsh⟩ := Option.isSome_iff_exists.mp hw.2.2.2.1
    left; refine ⟨specB i.val, tag, n, hsh, ?_, ?_⟩
    · unfold fixtureFrame; rw [hsh]; dsimp only; simp [octets_length', le32, fixtureFramePayload_length _ tag n hsh]; omega
    · unfold fixtureFrame; rw [hsh]; dsimp only
      have hl : (([0, (160 + specB i.val).toUInt8] ++ tag) ++ le32 n).length = 6 + tag.length := by simp [le32]; omega
      rw [List.drop_left' (octets_length' _), ← hl, List.take_left, List.append_assoc]
  · rw [keyOfSpec_5 ht]; right; left; rw [List.drop_left' (octets_length' _)]

private theorem producer_at {a b : Fin 1287} (hlt : a < b)
    (hsk : specTag a.val = 0 ∨ specTag a.val = 1 ∨ specTag a.val = 5) :
    producer (beforeRead (Pin3Wire.mapTrace frozenTrace) b) (frozenDigest a.val) =
      some (a.val, mappedKey a) :=
  first_state frozenTrace_ordered (mapTrace_fresh a) (stateKey_of_tag a hsk) hlt

private theorem route_none_of_non_sq (i : Fin 1287)
    (h : specTag i.val ≠ 2 ∧ specTag i.val ≠ 3 ∧ specTag i.val ≠ 4) :
    route basisF (Pin3Wire.mapTrace frozenTrace) i = none := by
  have hslot_none : ∀ r n, slot basisF r ((mappedKey i).drop 32) n = none := by
    intro r n
    suffices hp : position r ((mappedKey i).drop 32) n = none by unfold slot; rw [hp]; rfl
    have hlt := specTag_lt_12 i
    have hwf := specOk_all i.val i.isLt; unfold specOkAt at hwf; dsimp only at hwf
    have hlong : ∀ {xs : Bytes}, 4 ≤ xs.length → position r xs n = none := by
      intro xs h4
      cases xs with | nil => simp at h4 | cons a t1 =>
      cases t1 with | nil => simp at h4 | cons b t2 =>
      cases t2 with | nil => simp at h4 | cons c t3 =>
      cases t3 with | nil => simp at h4 | cons d t4 => simp [position]
    unfold mappedKey
    match ht : specTag i.val with
    | 0 => rw [keyOfSpec_0 ht]; exact hlong (by simp [Pin3Wire.header_length, fixturePubBytes_length, octets_length'])
    | 1 =>
      rw [ht] at hwf; rw [keyOfSpec_1 ht]
      obtain ⟨⟨tag, sz⟩, hsh⟩ := Option.isSome_iff_exists.mp (of_decide_eq_true hwf).2.2.2.1
      unfold fixtureFrame; rw [hsh, List.drop_left' (octets_length' _)]
      change position r (0 :: (160 + specB i.val).toUInt8 :: (tag ++ le32 sz ++ fixtureFramePayload (specB i.val))) n = none
      unfold position; rfl
    | 2 => exact (h.1 ht).elim
    | 3 => exact (h.2.1 ht).elim
    | 4 => exact (h.2.2 ht).elim
    | 5 => rw [keyOfSpec_5 ht, List.drop_left' (octets_length' _)]; rfl
    | 6 => rw [keyOfSpec_6 ht, List.drop_left' (octets_length' _)]; rfl
    | 7 => rw [keyOfSpec_7 ht]; exact hlong (by simp [reseed_length, octets_length'])
    | 8 => rw [keyOfSpec_8 ht]; exact hlong (by simp [openingLeaf0_length])
    | 9 => rw [keyOfSpec_9 ht]; exact hlong (by simp [openingLeaf1_length])
    | 10 => rw [keyOfSpec_10 ht]; exact hlong (by simp [openingLeaf2_length])
    | 11 => rw [keyOfSpec_11 ht]; exact hlong (by simp [branch, octets_length'])
    | _ + 12 => omega
  unfold route; rw [mapTrace_frozenTrace_entry i]; simp only [Option.bind_eq_bind, Option.bind_some]
  cases Exchange.locate (beforeRead (Pin3Wire.mapTrace frozenTrace) i) (digest (mappedKey i) 0) 0 8 with
  | none => rfl
  | some v => rcases v with ⟨j, r, n⟩; simp only [Option.bind_some]; rw [hslot_none r n]; rfl

private theorem framed_of_tag1 (idx : Fin 1287) (ht : specTag idx.val = 1) :
    framed (mappedKey idx) (specB idx.val) := by
  have hwf := specOk_all idx.val idx.isLt; unfold specOkAt at hwf; dsimp only at hwf; rw [ht] at hwf
  obtain ⟨⟨tag, n⟩, hsh⟩ := Option.isSome_iff_exists.mp (of_decide_eq_true hwf).2.2.2.1
  refine ⟨tag, n, hsh, ?_, ?_⟩
  · unfold mappedKey; rw [keyOfSpec_1 ht]; unfold fixtureFrame; rw [hsh]; dsimp only
    simp [octets_length', le32, fixtureFramePayload_length _ tag n hsh]; omega
  · unfold mappedKey; rw [keyOfSpec_1 ht]; unfold fixtureFrame; rw [hsh]; dsimp only
    have hl : (([0, (160 + specB idx.val).toUInt8] ++ tag) ++ le32 n).length = 6 + tag.length := by simp [le32]; omega
    rw [List.drop_left' (octets_length' _), ← hl, List.take_left, List.append_assoc]

private theorem backSpec_sound (b : Fin 1287) (start : ℕ) :
    ∀ (steps idx j : ℕ) (hlt : idx < b.val), backSpec start steps idx = some j →
      back (beforeRead (Pin3Wire.mapTrace frozenTrace) b) start steps idx (mappedKey ⟨idx, Nat.lt_trans hlt b.isLt⟩) = some j := by
  intro steps; induction steps with
  | zero =>
    intro idx j hlt hbs
    have hbLt : b.val < 1287 := b.isLt
    unfold backSpec at hbs
    split_ifs at hbs with h1 h0 hst
    · simp only [Option.some.injEq] at hbs; subst hbs
      have hwf := specOk_all idx (by omega); unfold specOkAt at hwf; dsimp only at hwf; rw [h1.1] at hwf
      have hw := of_decide_eq_true hwf
      have hfr : framed (mappedKey ⟨idx, Nat.lt_trans hlt b.isLt⟩) start := h1.2 ▸ framed_of_tag1 ⟨idx, Nat.lt_trans hlt b.isLt⟩ h1.1
      unfold back; rw [ite_eq_right (not_not.mpr hfr), ite_eq_left h0]
      have hdig : digest (mappedKey ⟨idx, Nat.lt_trans hlt b.isLt⟩) 0 = frozenDigest (specA idx) := by
        unfold mappedKey; rw [keyOfSpec_1 h1.1]; exact digest_prefix _ _
      rw [hdig, producer_at (a := ⟨specA idx, by omega⟩) (b := b) (Fin.mk_lt_mk.mpr (by omega)) (Or.inl hst)]
      simp only [Option.bind_eq_bind, Option.bind_some]
      have hparse : Exchange.parse (mappedKey ⟨specA idx, by omega⟩) =
          .ask .copy 0 (mappedKey ⟨specA idx, by omega⟩) 0 (digest (mappedKey ⟨specA idx, by omega⟩) (header.length + 2037)) := by
        unfold mappedKey; rw [keyOfSpec_0 hst]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold Exchange.parse
        have hlen : (header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0)).length = header.length + 2037 + 32 := by
          simp [fixturePubBytes_length, octets_length']
        have htk : (header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0)).take header.length = header := by
          rw [List.append_assoc, List.take_left]
        have hnb : ∀ l r, header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0) ≠ branch l r := by
          intro l r h; have := congrArg List.length h
          simp [branch, octets_length', Pin3Wire.header_length] at this; omega
        have hnl : ¬ leaf (header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp [Pin3Wire.header_length, fixturePubBytes_length, octets_length'] at h
        rw [ite_eq_right (hnb _ _), ite_eq_right hnl, ite_eq_left ⟨hlen, htk⟩]
      rw [hparse]; rfl
    · simp only [Option.some.injEq] at hbs; subst hbs
      have hfr : framed (mappedKey ⟨idx, Nat.lt_trans hlt b.isLt⟩) start := h1.2 ▸ framed_of_tag1 ⟨idx, Nat.lt_trans hlt b.isLt⟩ h1.1
      unfold back; rw [ite_eq_right (not_not.mpr hfr), ite_eq_right h0]
  | succ n ih =>
    intro idx j hlt hbs
    have hbLt : b.val < 1287 := b.isLt
    unfold backSpec at hbs
    split_ifs at hbs with h1
    have hwf := specOk_all idx (by omega); unfold specOkAt at hwf; dsimp only at hwf; rw [h1.1] at hwf
    have hw := of_decide_eq_true hwf
    have hwf2 := specOk_all (specA idx) (by omega); unfold specOkAt at hwf2; dsimp only at hwf2; rw [h1.2.2] at hwf2
    have hw2 := of_decide_eq_true hwf2
    have hfr : framed (mappedKey ⟨idx, Nat.lt_trans hlt b.isLt⟩) (start + n + 1) := h1.2.1 ▸ framed_of_tag1 ⟨idx, Nat.lt_trans hlt b.isLt⟩ h1.1
    unfold back; rw [ite_eq_right (not_not.mpr hfr)]
    have hdig1 : digest (mappedKey ⟨idx, Nat.lt_trans hlt b.isLt⟩) 0 = frozenDigest (specA idx) := by
      unfold mappedKey; rw [keyOfSpec_1 h1.1]; exact digest_prefix _ _
    rw [hdig1, producer_at (a := ⟨specA idx, by omega⟩) (b := b) (Fin.mk_lt_mk.mpr (by omega)) (Or.inr (Or.inr h1.2.2))]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hadv : (mappedKey ⟨specA idx, by omega⟩).drop 32 = [2] := by
      unfold mappedKey; rw [keyOfSpec_5 h1.2.2, List.drop_left' (octets_length' _)]
    rw [ite_eq_right (not_not.mpr hadv)]
    have hdig2 : digest (mappedKey ⟨specA idx, by omega⟩) 0 = frozenDigest (specA (specA idx)) := by
      unfold mappedKey; rw [keyOfSpec_5 h1.2.2]; exact digest_prefix _ _
    have htag2 : specTag (specA (specA idx)) = 1 := by
      cases n with
      | zero => unfold backSpec at hbs; split_ifs at hbs with h2 <;> first | exact h2.1 | cases hbs
      | succ _ => unfold backSpec at hbs; split_ifs at hbs with h2; exact h2.1
    rw [hdig2, producer_at (a := ⟨specA (specA idx), by omega⟩) (b := b) (Fin.mk_lt_mk.mpr (by omega)) (Or.inr (Or.inl htag2))]
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact ih (specA (specA idx)) j (by omega) hbs

private theorem locateSpec_sound (b : Fin 1287) :
    ∀ (fuel idx n : ℕ) (res : ℕ × ℕ × ℕ), idx < b.val → locateSpec idx n fuel = some res →
      Exchange.locate (beforeRead (Pin3Wire.mapTrace frozenTrace) b) (frozenDigest idx) n fuel = some res := by
  intro fuel; induction fuel with
  | zero => intro idx n res _ h; cases h
  | succ fuel ih =>
    intro idx n res hlt hloc
    have hbLt : b.val < 1287 := b.isLt
    unfold locateSpec at hloc
    by_cases h5 : specTag idx = 5
    · rw [ite_eq_left h5] at hloc
      have hwf := specOk_all idx (by omega); unfold specOkAt at hwf; dsimp only at hwf; rw [h5] at hwf
      have hw := of_decide_eq_true hwf
      unfold Exchange.locate
      rw [producer_at (a := ⟨idx, by omega⟩) (b := b) (Fin.mk_lt_mk.mpr hlt) (Or.inr (Or.inr h5))]
      simp only [Option.bind_eq_bind, Option.bind_some]
      have hadv : (mappedKey ⟨idx, by omega⟩).drop 32 = [2] := by
        unfold mappedKey; rw [keyOfSpec_5 h5, List.drop_left' (octets_length' _)]
      rw [ite_eq_left hadv]
      have hdig : digest (mappedKey ⟨idx, by omega⟩) 0 = frozenDigest (specA idx) := by
        unfold mappedKey; rw [keyOfSpec_5 h5]; exact digest_prefix _ _
      rw [hdig]; exact ih (specA idx) (n + 1) res (by omega) hloc
    · rw [ite_eq_right h5] at hloc
      by_cases h1 : specTag idx = 1
      · rw [ite_eq_left h1] at hloc; dsimp only at hloc
        have hwf := specOk_all idx (by omega); unfold specOkAt at hwf; dsimp only at hwf; rw [h1] at hwf
        have hw := of_decide_eq_true hwf
        obtain ⟨⟨tag, sz⟩, hsh⟩ := Option.isSome_iff_exists.mp hw.2.2.2.1
        unfold Exchange.locate
        rw [producer_at (a := ⟨idx, by omega⟩) (b := b) (Fin.mk_lt_mk.mpr hlt) (Or.inr (Or.inl h1))]
        simp only [Option.bind_eq_bind, Option.bind_some]
        have hdrop_ne : (mappedKey ⟨idx, by omega⟩).drop 32 ≠ [2] := by
          intro h; have h0 := congrArg (·[0]?) h
          unfold mappedKey at h0; rw [keyOfSpec_1 h1] at h0; unfold fixtureFrame at h0; rw [hsh] at h0
          rw [List.drop_left' (octets_length' _)] at h0; simp at h0
        rw [ite_eq_right hdrop_ne]
        have hrow : Exchange.row (mappedKey ⟨idx, by omega⟩) = specB idx := by
          unfold Exchange.row mappedKey; rw [keyOfSpec_1 h1]; unfold fixtureFrame; rw [hsh]
          rw [List.getElem?_append_right (by rw [octets_length']; omega), octets_length']
          simp only [show 33 - 32 = 1 by decide, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some, toUInt8_toNat_eq']
          have hr56 : specB idx < 56 := hw.2.2.2.2.1; omega
        have hfr := framed_of_tag1 ⟨idx, by omega⟩ h1
        rw [hrow]
        by_cases hbad : n ≠ 0 ∧ specB idx ≠ 34
        · rw [ite_eq_left hbad] at hloc; cases hloc
        · rw [ite_eq_right hbad] at hloc
          have hnb : ¬(¬framed (mappedKey ⟨idx, by omega⟩) (specB idx) ∨ n ≠ 0 ∧ specB idx ≠ 34) := by tauto
          rw [ite_eq_right hnb]
          by_cases hr3 : specB idx ≤ 3
          · rw [ite_eq_left hr3] at hloc ⊢
            cases hb : backSpec 0 (specB idx) idx with
            | none => rw [hb] at hloc; cases hloc
            | some j =>
              rw [hb] at hloc; simp only [Option.map_some, Option.some.injEq] at hloc; subst hloc
              rw [backSpec_sound b 0 (specB idx) idx j hlt hb]; rfl
          · rw [ite_eq_right hr3] at hloc ⊢
            by_cases hr14 : 6 ≤ specB idx ∧ specB idx ≤ 14
            · rw [ite_eq_left hr14] at hloc ⊢
              cases hb : backSpec 5 (specB idx - 5) idx with
              | none => rw [hb] at hloc; cases hloc
              | some j =>
                rw [hb] at hloc; simp only [Option.map_some, Option.some.injEq] at hloc; subst hloc
                rw [backSpec_sound b 5 (specB idx - 5) idx j hlt hb]; rfl
            · rw [ite_eq_right hr14] at hloc ⊢; exact hloc
      · rw [ite_eq_right h1] at hloc; cases hloc

theorem route_eq_of_sq (i : Fin 1287) (j st_id col off : ℕ)
    (hspec : routeSpec i.val = some (j, st_id, col, off)) :
    ∃ (r : Reservoir basisF 1287),
      route basisF (Pin3Wire.mapTrace frozenTrace) i = some r ∧
      r.1.val = j ∧ r.2.1.ctorIdx = st_id ∧ r.2.2.1.val = col ∧ r.2.2.2.val = off := by
  unfold routeSpec at hspec
  split_ifs at hspec with hsq
  have hwf := specOk_all i.val i.isLt; unfold specOkAt at hwf; dsimp only at hwf
  have hprops : specA i.val < i.val ∧ i.val < 190 ∧ (mappedKey i).drop 32 = sqSuffix i.val ∧
      digest (mappedKey i) 0 = frozenDigest (specA i.val) := by
    rcases hsq with ht | ht | ht
    · rw [ht] at hwf; have hw := of_decide_eq_true hwf
      refine ⟨hw.2.2.1, hw.2.1, ?_, ?_⟩
      · unfold mappedKey sqSuffix; rw [keyOfSpec_2 ht, ht, List.drop_left' (octets_length' _)]; rfl
      · unfold mappedKey; rw [keyOfSpec_2 ht]; exact digest_prefix _ _
    · rw [ht] at hwf; have hw := of_decide_eq_true hwf
      refine ⟨hw.2.2.1, hw.2.1, ?_, ?_⟩
      · unfold mappedKey sqSuffix; rw [keyOfSpec_3 ht, ht, List.drop_left' (octets_length' _)]; rfl
      · unfold mappedKey; rw [keyOfSpec_3 ht]; exact digest_prefix _ _
    · rw [ht] at hwf; have hw := of_decide_eq_true hwf
      refine ⟨hw.2.2.1, hw.2.1, ?_, ?_⟩
      · unfold mappedKey sqSuffix; rw [keyOfSpec_4 ht, ht, List.drop_left' (octets_length' _)]; rfl
      · unfold mappedKey; rw [keyOfSpec_4 ht]; exact digest_prefix _ _
  cases hloc : locateSpec (specA i.val) 0 8 with
  | none => rw [hloc] at hspec; cases hspec
  | some v =>
    rcases v with ⟨j', r, n⟩
    rw [hloc] at hspec; simp only [Option.bind_eq_bind, Option.bind_some] at hspec
    cases hpos : position r (sqSuffix i.val) n with
    | none => rw [hpos] at hspec; cases hspec
    | some co =>
      rcases co with ⟨c', o'⟩
      rw [hpos] at hspec; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hspec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hspec
      have hrok := List.all_eq_true.mp routeSpec_ok i.val (List.mem_range.mpr hprops.2.1)
      rw [ite_eq_left hsq] at hrok
      have hrt : routeSpec i.val = some (j', (stageOf r).1.ctorIdx, c', o') := by
        unfold routeSpec; rw [ite_eq_left hsq, hloc]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [hpos]; rfl
      rw [hrt] at hrok
      have hj_lt : j' < i.val := (of_decide_eq_true hrok).1
      have hloc_real := locateSpec_sound i 8 (specA i.val) 0 (j', r, n) hprops.1 hloc
      unfold route; rw [mapTrace_frozenTrace_entry i]; simp only [Option.bind_eq_bind, Option.bind_some]
      rw [hprops.2.2.2, hloc_real]; simp only [Option.bind_some]; rw [hprops.2.2.1]
      have hbounds : c' < (v2 basisF (stageOf r).1).count ∧ o' < width (stageOf r).1 := by
        have hk := List.all_eq_true.mp slotBounds_ok i.val (List.mem_range.mpr hprops.2.1)
        rw [ite_eq_left hsq, hloc] at hk; dsimp only at hk; rw [hpos] at hk; dsimp only at hk
        have hco := of_decide_eq_true hk
        have hcnt : ∀ s : Test, (v2 basisF s).count = match s with
          | .copy => 4 | .theta => 1 | .equality => 10 | .mu => 1 | .eta => 1
          | .masked => 10 | .ood => 3 | .affineBatch => 58 | .kappa => 1
          | .fold₀ => 2 | .fold₁ => 2 | .queries => 1 | .residual => 1
          | .finalBatch => 1 | .finalRounds => 6 := fun s => by cases s <;> rfl
        have hwid : ∀ s : Test, width s = match s with | .ood => 16 | .queries => 8 | _ => 1 :=
          fun s => by cases s <;> rfl
        rw [hcnt, hwid]
        cases ht : (stageOf r).1 <;> simp only [ht] at hco ⊢ <;> exact hco
      unfold slot; rw [hpos]; simp only [Option.bind_eq_bind, Option.bind_some]
      rw [dite_eq_left hbounds]; simp only [Option.bind_some]; rw [dite_eq_left hj_lt]
      exact ⟨⟨⟨j', by omega⟩, ⟨(stageOf r).1, ⟨c', hbounds.1⟩, ⟨o', hbounds.2⟩⟩⟩, rfl, rfl, rfl, rfl, rfl⟩

private theorem routeSpec_inj {a b : ℕ} (ha : a < 190) (hb : b < 190) {v : ℕ × ℕ × ℕ × ℕ}
    (hra : routeSpec a = some v) (hrb : routeSpec b = some v) : a = b := by
  have hsqa : specTag a = 2 ∨ specTag a = 3 ∨ specTag a = 4 := by
    unfold routeSpec at hra; split_ifs at hra with h; exact h
  have hsqb : specTag b = 2 ∨ specTag b = 3 ∨ specTag b = 4 := by
    unfold routeSpec at hrb; split_ifs at hrb with h; exact h
  have hoa := List.all_eq_true.mp routeSpec_ok a (List.mem_range.mpr ha)
  rw [ite_eq_left hsqa, hra] at hoa; have h1 := of_decide_eq_true hoa
  have hob := List.all_eq_true.mp routeSpec_ok b (List.mem_range.mpr hb)
  rw [ite_eq_left hsqb, hrb] at hob; have h2 := of_decide_eq_true hob
  have hcode : routeCode a = routeCode b := by unfold routeCode; rw [hra, hrb]
  have hstep : ∀ r, r + 1 < 104 → routeCode (sqUnrank r) < routeCode (sqUnrank (r + 1)) :=
    fun r hr => of_decide_eq_true (List.all_eq_true.mp sqMono_ok r (List.mem_range.mpr (by omega)))
  have hr : sqRank a = sqRank b := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h := strictMono_of_step (N := 104) (fun r => routeCode (sqUnrank r)) hstep _ _ hlt h2.2.1
      rw [h1.2.2, h2.2.2] at h; omega
    · have h := strictMono_of_step (N := 104) (fun r => routeCode (sqUnrank r)) hstep _ _ hgt h1.2.1
      rw [h1.2.2, h2.2.2] at h; omega
  rw [← h1.2.2, ← h2.2.2, hr]

theorem frozenTrace_uncontested : Uncontested basisF (Pin3Wire.mapTrace frozenTrace) 1287 := by
  intro a b res ha hb
  have hget : ∀ (k : Fin 1287), route basisF (Pin3Wire.mapTrace frozenTrace) k = some res →
      k.val < 190 ∧ ∃ j s c o, routeSpec k.val = some (j, s, c, o) := by
    intro k hk
    by_cases hsq : specTag k.val = 2 ∨ specTag k.val = 3 ∨ specTag k.val = 4
    · have hwf := specOk_all k.val k.isLt; unfold specOkAt at hwf; dsimp only at hwf
      have hk190 : k.val < 190 := by rcases hsq with ht | ht | ht <;> (rw [ht] at hwf; exact (of_decide_eq_true hwf).2.1)
      have hrok := List.all_eq_true.mp routeSpec_ok k.val (List.mem_range.mpr hk190)
      rw [ite_eq_left hsq] at hrok
      cases hrs : routeSpec k.val with
      | none => rw [hrs] at hrok; cases hrok
      | some v => rcases v with ⟨j, s, c, o⟩; exact ⟨hk190, j, s, c, o, rfl⟩
    · rw [route_none_of_non_sq k (by tauto)] at hk; cases hk
  obtain ⟨ha190, ja, sa, ca, oa, hra⟩ := hget a ha
  obtain ⟨hb190, jb, sb, cb, ob, hrb⟩ := hget b hb
  obtain ⟨ra, hrea, rfl, rfl, rfl, rfl⟩ := route_eq_of_sq a ja sa ca oa hra
  obtain ⟨rb, hreb, hjb, hsb, hcb, hob⟩ := route_eq_of_sq b jb sb cb ob hrb
  have heq_r : ra = rb := Option.some.inj (hrea.symm.trans (ha.trans (hb.symm.trans hreb)))
  subst heq_r
  have hveq : (ra.1.val, ra.2.1.ctorIdx, ra.2.2.1.val, ra.2.2.2.val) = (jb, sb, cb, ob) :=
    Prod.ext hjb (Prod.ext hsb (Prod.ext hcb hob))
  rw [hveq] at hra
  rw [Fin.ext (routeSpec_inj ha190 hb190 hra hrb)]

theorem fixture_cleanTrace : CleanTrace 1287 frozenTrace where
  consistent := frozenTrace_consistent
  ordered := frozenTrace_ordered
  uncontested := frozenTrace_uncontested
  leafInjective := frozenTrace_leafInjective

/-! ### 6. Unique parent-child mapping and `≤ 63` leaves (for `WithdrawalFailure` inhabitation) -/

theorem parent_mem_unique {l₁ r₁ p₁ l₂ r₂ p₂ : Digest}
    (h₁ : (branch l₁ r₁, p₁) ∈ Pin3Wire.mapTrace frozenTrace)
    (h₂ : (branch l₂ r₂, p₂) ∈ Pin3Wire.mapTrace frozenTrace)
    (hshared : l₁ = l₂ ∨ l₁ = r₂ ∨ r₁ = l₂ ∨ r₁ = r₂) :
    l₁ = l₂ ∧ r₁ = r₂ ∧ p₁ = p₂ ∧ l₁ ≠ r₁ := by
  obtain ⟨i₁, hk₁, hd₁⟩ := mem_mapTrace_frozenTrace_iff.mp h₁
  obtain ⟨i₂, hk₂, hd₂⟩ := mem_mapTrace_frozenTrace_iff.mp h₂
  have htag1 : keyTag (branch l₁ r₁) = 11 := by
    have htk : (branch l₁ r₁).take 2 = [0x52, 2] := by unfold branch; rw [List.append_assoc]; rfl
    unfold keyTag; simp [branch, octets_length', htk]
  have htag2 : keyTag (branch l₂ r₂) = 11 := by
    have htk : (branch l₂ r₂).take 2 = [0x52, 2] := by unfold branch; rw [List.append_assoc]; rfl
    unfold keyTag; simp [branch, octets_length', htk]
  have hp1 : specTag i₁.val = 11 := by rw [← keyTag_mappedKey i₁, hk₁, htag1]
  have hp2 : specTag i₂.val = 11 := by rw [← keyTag_mappedKey i₂, hk₂, htag2]
  have hl1 : nodeRefDigest (specA i₁.val) = l₁ := by
    have h := congrArg (fun xs => digest xs 2) hk₁; unfold mappedKey at h; rw [keyOfSpec_11 hp1] at h
    rwa [digest_branch_l, digest_branch_l] at h
  have hr1 : nodeRefDigest (specB i₁.val) = r₁ := by
    have h := congrArg (fun xs => digest xs 34) hk₁; unfold mappedKey at h; rw [keyOfSpec_11 hp1] at h
    rwa [digest_branch_r, digest_branch_r] at h
  have hl2 : nodeRefDigest (specA i₂.val) = l₂ := by
    have h := congrArg (fun xs => digest xs 2) hk₂; unfold mappedKey at h; rw [keyOfSpec_11 hp2] at h
    rwa [digest_branch_l, digest_branch_l] at h
  have hr2 : nodeRefDigest (specB i₂.val) = r₂ := by
    have h := congrArg (fun xs => digest xs 34) hk₂; unfold mappedKey at h; rw [keyOfSpec_11 hp2] at h
    rwa [digest_branch_r, digest_branch_r] at h
  have hpo1 := specOk_all i₁.val i₁.isLt; unfold specOkAt at hpo1; dsimp only at hpo1; rw [hp1] at hpo1
  have hpo2 := specOk_all i₂.val i₂.isLt; unfold specOkAt at hpo2; dsimp only at hpo2; rw [hp2] at hpo2
  have ho1 := of_decide_eq_true hpo1; have ho2 := of_decide_eq_true hpo2
  have hpcL1 : parentChildNat (2 * parentOrd i₁.val) = nodeRefNat (specA i₁.val) := by
    unfold parentChildNat; simp only [Nat.mul_div_right _ (by decide : 0 < 2), ho1.2.2, Nat.mul_mod_right, ↓reduceIte]
  have hpcR1 : parentChildNat (2 * parentOrd i₁.val + 1) = nodeRefNat (specB i₁.val) := by
    unfold parentChildNat
    rw [show (2 * parentOrd i₁.val + 1) / 2 = parentOrd i₁.val by omega, ho1.2.2,
        show (2 * parentOrd i₁.val + 1) % 2 = 1 by omega]; rfl
  have hpcL2 : parentChildNat (2 * parentOrd i₂.val) = nodeRefNat (specA i₂.val) := by
    unfold parentChildNat; simp only [Nat.mul_div_right _ (by decide : 0 < 2), ho2.2.2, Nat.mul_mod_right, ↓reduceIte]
  have hpcR2 : parentChildNat (2 * parentOrd i₂.val + 1) = nodeRefNat (specB i₂.val) := by
    unfold parentChildNat
    rw [show (2 * parentOrd i₂.val + 1) / 2 = parentOrd i₂.val by omega, ho2.2.2,
        show (2 * parentOrd i₂.val + 1) % 2 = 1 by omega]; rfl
  have hne_lr : l₁ ≠ r₁ := by
    intro heq
    have h := parentChild_injective (c₁ := 2 * parentOrd i₁.val) (c₂ := 2 * parentOrd i₁.val + 1)
      (by omega) (by omega) (by rw [hpcL1, hpcR1]; exact hl1.trans (heq.trans hr1.symm))
    omega
  have hi_eq : i₁ = i₂ := by
    rcases hshared with h | h | h | h
    · have hc := parentChild_injective (c₁ := 2 * parentOrd i₁.val) (c₂ := 2 * parentOrd i₂.val)
        (by omega) (by omega) (by rw [hpcL1, hpcL2]; exact hl1.trans (h.trans hl2.symm))
      exact Fin.ext (by rw [← ho1.2.2, ← ho2.2.2, show parentOrd i₁.val = parentOrd i₂.val by omega])
    · have hc := parentChild_injective (c₁ := 2 * parentOrd i₁.val) (c₂ := 2 * parentOrd i₂.val + 1)
        (by omega) (by omega) (by rw [hpcL1, hpcR2]; exact hl1.trans (h.trans hr2.symm))
      omega
    · have hc := parentChild_injective (c₁ := 2 * parentOrd i₁.val + 1) (c₂ := 2 * parentOrd i₂.val)
        (by omega) (by omega) (by rw [hpcR1, hpcL2]; exact hr1.trans (h.trans hl2.symm))
      omega
    · have hc := parentChild_injective (c₁ := 2 * parentOrd i₁.val + 1) (c₂ := 2 * parentOrd i₂.val + 1)
        (by omega) (by omega) (by rw [hpcR1, hpcR2]; exact hr1.trans (h.trans hr2.symm))
      exact Fin.ext (by rw [← ho1.2.2, ← ho2.2.2, show parentOrd i₁.val = parentOrd i₂.val by omega])
  subst hi_eq
  have hbr : branch l₁ r₁ = branch l₂ r₂ := hk₁.symm.trans hk₂
  exact ⟨by have h := congrArg (fun xs => digest xs 2) hbr; rwa [digest_branch_l, digest_branch_l] at h,
         by have h := congrArg (fun xs => digest xs 34) hbr; rwa [digest_branch_r, digest_branch_r] at h,
         hd₁.symm.trans hd₂, hne_lr⟩

theorem leaf_digests_card_le_63 (S : Finset Digest)
    (hS : ∀ d ∈ S, ∃ x, leaf x ∧ (x, d) ∈ Pin3Wire.mapTrace frozenTrace) :
    S.card ≤ 63 := by
  let leafDigs : Finset Digest := (((List.range 1287).filter isLeafSpec).map frozenDigest).toFinset
  have hsub : S ⊆ leafDigs := by
    intro d hd
    obtain ⟨x, hleaf, hmem⟩ := hS d hd
    obtain ⟨i, hki, rfl⟩ := mem_mapTrace_frozenTrace_iff.mp hmem
    have htag : keyTag x = 8 ∨ keyTag x = 9 ∨ keyTag x = 10 := by
      rcases hleaf with ⟨hl, ht⟩ | ⟨hl, ht | ht⟩
      · left; unfold keyTag; simp [hl, ht]
      · right; left; unfold keyTag; simp [hl, ht]
      · right; right; unfold keyTag; simp [hl, ht]
    have his : isLeafSpec i.val = true := by
      unfold isLeafSpec; rw [← keyTag_mappedKey i, hki]; exact decide_eq_true htag
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, his⟩, rfl⟩)
  calc S.card ≤ leafDigs.card := Finset.card_le_card hsub
    _ ≤ (((List.range 1287).filter isLeafSpec).map frozenDigest).length := List.toFinset_card_le _
    _ = ((List.range 1287).filter isLeafSpec).length := List.length_map _
    _ = 63 := leaf_spec_count

#print axioms frozenTrace_length
#print axioms frozenDigest_injective
#print axioms mappedKey_injective
#print axioms fixture_cleanTrace
#print axioms parent_mem_unique
#print axioms leaf_digests_card_le_63

end V2.Refine.Iff.Accepting
end
