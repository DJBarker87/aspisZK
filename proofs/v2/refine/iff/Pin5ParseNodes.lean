import iff.Pin5MerkleData
import ReadReservations

/-!
# Frozen V2-PIN-5 (`ae8c6915`) Recorded Transcript, `parseProof`, `StopsMinimal`, and `NodesOrd` (`iff.Pin5ParseNodes`)

Proves all non-algebraic components of `Rev.WireAcceptance` on the frozen V2-PIN-5 withdrawal
(`proofBytes37`, SHA-256 `ae8c6915...`, `ASPIS5F5`) and its `1,263`-query oracle log
(`frozenTrace`, `step3_withdrawal_C1_to_C2`):

1. `txRecorded : Run.Recorded (Pin3Wire.mapTrace frozenTrace) basisF txChain` (86-entry producer chain).
2. `fixture_parseProof_some : parseProof ... = some (frozenDigest 189)` (all 41 rows).
3. `fixture_stopsMinimal : StopsMinimal basisF (Pin3Wire.mapTrace frozenTrace) (script txRecorded) fixtureStops`.
4. `fixture_success`, `fixtureAttempt`, `fixtureOrd`, and `fixture_ord_eq`.
5. `fixture_nodesOrd : NodesOrd v2Geometry (Pin3Wire.mapTrace frozenTrace) fixtureAttempt fixtureOrd (Pin3Wire.swapMagic proofBytes37) c1Layers c2Layers vLayers` (all 63 leaves, 1,010 parents, 950 siblings, 3 roots, and 105 geometry inverse hints).
6. Exact `fixture_bodies` and `fixture_coin_probe` lemmas for `iff.Pin5Algebra`.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Iff.Accepting

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff
open V2.Refine.Iff.Fixture

local notation "mEx" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
private abbrev tM : Exchange.Trace := Pin3Wire.mapTrace frozenTrace
private abbrev xM : Bytes := Pin3Wire.swapMagic proofBytes37

def fixtureStops : Stops := ⟨fun _ => 0, 2⟩

/-! ### 1. Basic `input`, `output`, `key`, and `producerAt` lemmas on `tM` -/

theorem input_tM (i : Fin 1263) : input tM i = mappedKey i := by
  unfold input; rw [mapTrace_frozenTrace_entry i]; rfl

theorem output_tM (i : Fin 1263) : output tM i = frozenDigest i.val := by
  unfold output; rw [mapTrace_frozenTrace_entry i]; rfl

private theorem reseed_len' : Exchange.reseed.length = 34 := by decide

private theorem framed_tag1 (i : Fin 1263) (ht : specTag i.val = 1) :
    framed (mappedKey i) (specB i.val) ∧ Exchange.row (mappedKey i) = specB i.val := by
  have hwf := specOk_all i.val i.isLt; unfold specOkAt at hwf; dsimp only at hwf; rw [ht] at hwf
  have hw := of_decide_eq_true hwf
  obtain ⟨⟨tag, n⟩, hsh⟩ := Option.isSome_iff_exists.mp hw.2.2.2.1
  constructor
  · refine ⟨tag, n, hsh, ?_, ?_⟩
    · unfold mappedKey; rw [keyOfSpec_1 ht]; unfold fixtureFrame; rw [hsh]; dsimp only
      simp [octets_length', le32, fixtureFramePayload_length _ tag n hsh]; omega
    · unfold mappedKey; rw [keyOfSpec_1 ht]; unfold fixtureFrame; rw [hsh]; dsimp only
      have hl : (([0, (160 + specB i.val).toUInt8] ++ tag) ++ le32 n).length = 6 + tag.length := by
        simp [le32]; omega
      rw [List.drop_left' (octets_length' _), ← hl, List.take_left, List.append_assoc]
  · unfold Exchange.row mappedKey; rw [keyOfSpec_1 ht]; unfold fixtureFrame; rw [hsh]; dsimp only
    rw [List.getElem?_append_right (by rw [octets_length']; omega), octets_length']
    have h1 : 33 - 32 = 1 := by decide
    simp only [h1, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have hto : (160 + specB i.val).toUInt8.toNat = (160 + specB i.val) % 256 := by simp [Nat.toUInt8]
    rw [hto]; have hr56 : specB i.val < 56 := hw.2.2.2.2.1; omega

private theorem toUInt8_toNat_eq'' (n : ℕ) : n.toUInt8.toNat = n % 256 := by simp [Nat.toUInt8]

private theorem digest_prefix' (d : Digest) (rest : Bytes) : digest (octets d ++ rest) 0 = d := by
  unfold digest
  have hget : ∀ j : Fin 32, (octets d ++ rest)[0 + j.val]? = (octets d)[j.val]? := fun j => by
    simp only [Nat.zero_add]; exact List.getElem?_append_left (by rw [octets_length']; exact j.isLt)
  simp only [hget]
  have hsymm : (fun j : Fin 32 => (⟨((octets d)[j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩ : Fin 256)) =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm d := by
    funext j; apply Fin.ext
    simp only [octets, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some,
      toUInt8_toNat_eq'', Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm d j).isLt]
  rw [hsymm]; exact (finFunctionFinEquiv (m := 256) (n := 32)).apply_symm_apply d

private theorem digest_suffix_at' (pre : Bytes) (d : Digest) (post : Bytes) :
    digest (pre ++ octets d ++ post) pre.length = d := by
  unfold digest
  have hget : ∀ j : Fin 32, (pre ++ octets d ++ post)[pre.length + j.val]? = (octets d)[j.val]? := fun j => by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [octets_length']; exact j.isLt)]
  simp only [hget]
  have hsymm : (fun j : Fin 32 => (⟨((octets d)[j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩ : Fin 256)) =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm d := by
    funext j; apply Fin.ext
    simp only [octets, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some,
      toUInt8_toNat_eq'', Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm d j).isLt]
  rw [hsymm]; exact (finFunctionFinEquiv (m := 256) (n := 32)).apply_symm_apply d

theorem key_tM_tag0 (i : Fin 1263) (ht : specTag i.val = 0) :
    key tM i = .ask .copy 0 (mappedKey i) 0 (mkDigest withdrawalRoot0) := by
  unfold key; rw [input_tM i]; unfold mappedKey; rw [keyOfSpec_0 ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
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
  have hdig : digest (header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0)) (header.length + 2037) =
      mkDigest withdrawalRoot0 := by
    have hp : (header ++ fixturePubBytes).length = header.length + 2037 := by simp [fixturePubBytes_length]
    rw [← hp]
    simpa only [List.append_nil] using digest_suffix_at' (header ++ fixturePubBytes) (mkDigest withdrawalRoot0) []
  rw [hdig]

theorem key_tM_tag1 (i : Fin 1263) (ht : specTag i.val = 1) :
    key tM i = .ask (stageOf (specB i.val)).1 (stageOf (specB i.val)).2 (mappedKey i)
      (frozenDigest (specA i.val))
      (if specB i.val = 4 then mkDigest withdrawalRoot1
       else if specB i.val = 33 then mkDigest withdrawalRoot2 else 0) := by
  have hwf := specOk_all i.val i.isLt; unfold specOkAt at hwf; dsimp only at hwf; rw [ht] at hwf
  have hw := of_decide_eq_true hwf
  obtain ⟨hfr, hrow⟩ := framed_tag1 i ht
  have hb := fixtureFrame_length_bad (specB i.val)
  have hlen : (mappedKey i).length = 32 + (fixtureFrame (specB i.val)).length := by
    unfold mappedKey; rw [keyOfSpec_1 ht, List.length_append, octets_length']
  unfold key; rw [input_tM i]; unfold Exchange.parse
  have hnb : ∀ l r, mappedKey i ≠ branch l r := by
    intro l r h; have := congrArg List.length h; simp [hlen, branch, octets_length'] at this; exact hb.2.2.1 (by omega)
  have hnl : ¬ leaf (mappedKey i) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hb.2.2.2.1 (by omega); exact hb.2.2.2.2 (by omega)]
  have hni : ¬ ((mappedKey i).length = header.length + 2037 + 32 ∧ (mappedKey i).take header.length = header) := by
    rintro ⟨h, _⟩; rw [Pin3Wire.header_length] at h; exact hb.2.1 (by omega)
  have hnr : ¬ ((mappedKey i).length = 66 ∧ (mappedKey i).take 34 = Exchange.reseed) := by
    rintro ⟨h, _⟩; exact hb.2.2.1 (by omega)
  rw [ite_eq_right (hnb _ _), ite_eq_right hnl, ite_eq_right hni, ite_eq_right hnr, hrow, ite_eq_left hfr]
  have hd0 : digest (mappedKey i) 0 = frozenDigest (specA i.val) := by
    unfold mappedKey; rw [keyOfSpec_1 ht]; exact digest_prefix' _ _
  rw [hd0]
  have htail : (if specB i.val = 4 then digest (mappedKey i) 39 else if specB i.val = 33 then digest (mappedKey i) 38 else 0) =
      (if specB i.val = 4 then mkDigest withdrawalRoot1 else if specB i.val = 33 then mkDigest withdrawalRoot2 else 0) := by
    by_cases h4 : specB i.val = 4
    · rw [ite_eq_left h4, ite_eq_left h4]
      unfold mappedKey; rw [keyOfSpec_1 ht, h4]; unfold fixtureFrame
      have hs4 : shape 4 = some ([1], 32) := rfl
      rw [hs4]; dsimp only
      have hfp4 : fixtureFramePayload 4 = octets (mkDigest withdrawalRoot1) := rfl
      rw [hfp4]
      have hpre : (octets (frozenDigest (specA i.val)) ++ [(0 : UInt8), (160 + 4).toUInt8] ++ ([1] : Bytes) ++ le32 32).length = 39 := by
        simp [octets_length', le32]
      have hrew : octets (frozenDigest (specA i.val)) ++ ([(0 : UInt8), (160 + 4).toUInt8] ++ ([1] : Bytes) ++ le32 32 ++ octets (mkDigest withdrawalRoot1)) =
          (octets (frozenDigest (specA i.val)) ++ [(0 : UInt8), (160 + 4).toUInt8] ++ ([1] : Bytes) ++ le32 32) ++ octets (mkDigest withdrawalRoot1) ++ [] := by
        simp only [List.append_assoc, List.append_nil]
      rw [hrew, ← hpre, digest_suffix_at']
    · rw [ite_eq_right h4, ite_eq_right h4]
      by_cases h33 : specB i.val = 33
      · rw [ite_eq_left h33, ite_eq_left h33]
        unfold mappedKey; rw [keyOfSpec_1 ht, h33]; unfold fixtureFrame
        have hs33 : shape 33 = some ([], 272) := rfl
        rw [hs33]; dsimp only
        have hfp33 : fixtureFramePayload 33 = octets (mkDigest withdrawalRoot2) ++ encoded 240 (wordAt withdrawalFold2Nat) := by
          unfold fixtureFramePayload
          simp only [show ¬(33 : ℕ) = 4 by decide, show ¬(33 : ℕ) = 16 by decide,
            show ¬(17 ≤ (33 : ℕ) ∧ 33 ≤ 26) by decide, show ¬(33 : ℕ) = 27 by decide,
            show ¬(33 : ℕ) = 30 by decide, show ¬(33 : ℕ) = 31 by decide,
            show ¬(33 : ℕ) = 32 by decide, ↓reduceIte]
        rw [hfp33]
        have hpre : (octets (frozenDigest (specA i.val)) ++ [(0 : UInt8), (160 + 33).toUInt8] ++ ([] : Bytes) ++ le32 272).length = 38 := by
          simp [octets_length', le32]
        have hrew : octets (frozenDigest (specA i.val)) ++
            ([(0 : UInt8), (160 + 33).toUInt8] ++ ([] : Bytes) ++ le32 272 ++ (octets (mkDigest withdrawalRoot2) ++ encoded 240 (wordAt withdrawalFold2Nat))) =
            (octets (frozenDigest (specA i.val)) ++ [(0 : UInt8), (160 + 33).toUInt8] ++ ([] : Bytes) ++ le32 272) ++
              octets (mkDigest withdrawalRoot2) ++ encoded 240 (wordAt withdrawalFold2Nat) := by
          simp only [List.append_assoc]
        rw [hrew, ← hpre, digest_suffix_at']
      · rw [ite_eq_right h33, ite_eq_right h33]
  rw [htail]

theorem key_tM_tag5 (i : Fin 1263) (ht : specTag i.val = 5) :
    key tM i = .ask .copy 6 (mappedKey i) (frozenDigest (specA i.val)) 0 := by
  unfold key; rw [input_tM i]; unfold mappedKey; rw [keyOfSpec_5 ht]
  unfold Exchange.parse
  have hlen : (octets (frozenDigest (specA i.val)) ++ [2]).length = 33 := by simp [octets_length']
  have hnb : ∀ l r, octets (frozenDigest (specA i.val)) ++ [2] ≠ branch l r := by
    intro l r h; have := congrArg List.length h; simp [hlen, branch, octets_length'] at this
  have hnl : ¬ leaf (octets (frozenDigest (specA i.val)) ++ [2]) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
  have hni : ¬ ((octets (frozenDigest (specA i.val)) ++ [2]).length = header.length + 2037 + 32 ∧
      (octets (frozenDigest (specA i.val)) ++ [2]).take header.length = header) := by
    rintro ⟨h, _⟩; rw [Pin3Wire.header_length] at h; omega
  have hnr : ¬ ((octets (frozenDigest (specA i.val)) ++ [2]).length = 66 ∧
      (octets (frozenDigest (specA i.val)) ++ [2]).take 34 = Exchange.reseed) := by rintro ⟨h, _⟩; omega
  have hnf : ¬ framed (octets (frozenDigest (specA i.val)) ++ [2]) (Exchange.row (octets (frozenDigest (specA i.val)) ++ [2])) := by
    rintro ⟨_, _, _, hl, _⟩; omega
  have h32 : (octets (frozenDigest (specA i.val)) ++ [2])[32]? = some 2 := by
    rw [List.getElem?_append_right (by rw [octets_length']), octets_length']; rfl
  rw [ite_eq_right (hnb _ _), ite_eq_right hnl, ite_eq_right hni, ite_eq_right hnr, ite_eq_right hnf,
      ite_eq_left ⟨by omega, by omega, Or.inr h32⟩, digest_prefix']

theorem key_tM_tag6 (i : Fin 1263) (ht : specTag i.val = 6) :
    key tM i = .ask .copy 6 (mappedKey i) (frozenDigest (specA i.val)) 0 := by
  unfold key; rw [input_tM i]; unfold mappedKey; rw [keyOfSpec_6 ht]
  unfold Exchange.parse
  have hlen : (octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0]).length = 36 := by simp [octets_length']
  have hnb : ∀ l r, octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0] ≠ branch l r := by
    intro l r h; have := congrArg List.length h; simp [hlen, branch, octets_length'] at this
  have hnl : ¬ leaf (octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0]) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
  have hni : ¬ ((octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0]).length = header.length + 2037 + 32 ∧
      (octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0]).take header.length = header) := by
    rintro ⟨h, _⟩; rw [Pin3Wire.header_length] at h; omega
  have hnr : ¬ ((octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0]).length = 66 ∧
      (octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0]).take 34 = Exchange.reseed) := by rintro ⟨h, _⟩; omega
  have hnf : ¬ framed (octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0]) (Exchange.row (octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0])) := by
    rintro ⟨_, _, _, hl, _⟩; omega
  have h32 : (octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0])[32]? = some 2 := by
    rw [List.getElem?_append_right (by rw [octets_length']), octets_length']; rfl
  rw [ite_eq_right (hnb _ _), ite_eq_right hnl, ite_eq_right hni, ite_eq_right hnr, ite_eq_right hnf,
      ite_eq_left ⟨by omega, by omega, Or.inr h32⟩, digest_prefix']

theorem key_tM_tag7 (i : Fin 1263) (ht : specTag i.val = 7) :
    key tM i = .ask .copy 5 (mappedKey i) (frozenDigest (specA i.val)) 0 := by
  unfold key; rw [input_tM i]; unfold mappedKey; rw [keyOfSpec_7 ht]
  unfold Exchange.parse
  have hlen : (Exchange.reseed ++ octets (frozenDigest (specA i.val))).length = 66 := by
    simp [reseed_len', octets_length']
  have htk : (Exchange.reseed ++ octets (frozenDigest (specA i.val))).take 34 = Exchange.reseed := by
    rw [← reseed_len', List.take_left]
  have hnb : ∀ l r, Exchange.reseed ++ octets (frozenDigest (specA i.val)) ≠ branch l r := fun l r h =>
    Exchange.separated l r (octets (frozenDigest (specA i.val))) h.symm
  have hnl : ¬ leaf (Exchange.reseed ++ octets (frozenDigest (specA i.val))) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
  have hni : ¬ ((Exchange.reseed ++ octets (frozenDigest (specA i.val))).length = header.length + 2037 + 32 ∧
      (Exchange.reseed ++ octets (frozenDigest (specA i.val))).take header.length = header) := by
    rintro ⟨h, _⟩; rw [Pin3Wire.header_length] at h; omega
  rw [ite_eq_right (hnb _ _), ite_eq_right hnl, ite_eq_right hni, ite_eq_left ⟨hlen, htk⟩]
  have hdig : digest (Exchange.reseed ++ octets (frozenDigest (specA i.val))) 34 = frozenDigest (specA i.val) := by
    rw [← reseed_len']
    simpa only [List.append_nil] using digest_suffix_at' Exchange.reseed (frozenDigest (specA i.val)) []
  rw [hdig]

private theorem producerAt_of_non_sq (i : Fin 1263)
    (h : specTag i.val = 0 ∨ specTag i.val = 1 ∨ specTag i.val = 5 ∨ specTag i.val = 6 ∨ specTag i.val = 7) :
    producerAt bF tM i := by
  refine ⟨fun j hlt heq => ne_of_lt hlt (mappedKey_injective (by rwa [input_tM, input_tM] at heq)), ?_, ?_⟩
  · rw [input_tM i]; exact (mapTrace_fresh i).2
  · have hr_none : route bF tM i = none := by
      have hslot_none : ∀ r n, slot bF r ((mappedKey i).drop 32) n = none := by
        intro r n
        suffices hp : position r ((mappedKey i).drop 32) n = none by unfold slot; rw [hp]; rfl
        have hlong : ∀ {xs : Bytes}, 4 ≤ xs.length → position r xs n = none := by
          intro xs h4
          cases xs with | nil => simp at h4 | cons a t1 =>
          cases t1 with | nil => simp at h4 | cons b t2 =>
          cases t2 with | nil => simp at h4 | cons c t3 =>
          cases t3 with | nil => simp at h4 | cons d t4 => simp [position]
        unfold mappedKey
        rcases h with ht | ht | ht | ht | ht
        · rw [keyOfSpec_0 ht]; exact hlong (by simp [Pin3Wire.header_length, fixturePubBytes_length, octets_length'])
        · have hwf := specOk_all i.val i.isLt; unfold specOkAt at hwf; dsimp only at hwf; rw [ht] at hwf
          obtain ⟨⟨tag, sz⟩, hsh⟩ := Option.isSome_iff_exists.mp (of_decide_eq_true hwf).2.2.2.1
          rw [keyOfSpec_1 ht]; unfold fixtureFrame; rw [hsh]; dsimp only
          rw [List.drop_left' (octets_length' _)]
          change position r (0 :: (160 + specB i.val).toUInt8 :: (tag ++ le32 sz ++ fixtureFramePayload (specB i.val))) n = none
          unfold position; rfl
        · rw [keyOfSpec_5 ht, List.drop_left' (octets_length' _)]; rfl
        · rw [keyOfSpec_6 ht, List.drop_left' (octets_length' _)]; rfl
        · rw [keyOfSpec_7 ht]; exact hlong (by simp [reseed_len', octets_length'])
      unfold route; rw [mapTrace_frozenTrace_entry i]; simp only [Option.bind_eq_bind, Option.bind_some]
      cases Exchange.locate (beforeRead tM i) (digest (mappedKey i) 0) 0 8 with
      | none => rfl
      | some v => rcases v with ⟨j, r, n⟩; simp only [Option.bind_some]; rw [hslot_none r n]; rfl
    unfold assignment; split_ifs <;> [rfl; exact hr_none]

/-! ### 2. The 86-element producer chain `txChain` and `txRecorded` -/

def txChain : List (Fin 1263) := txChainList.map fun n => ⟨n % 1263, Nat.mod_lt _ (by decide)⟩

private theorem txChainList_lt : txChainList.all (· < 1263) = true := by decide

private theorem mem_parseRowIds_of_shape {r : ℕ} (hr : r < 56) (hs : (shape r).isSome = true) :
    r ∈ parseRowIds := by
  have hall : (List.range 56).all (fun r => if (shape r).isSome then parseRowIds.contains r else true) = true := by
    decide
  have h := List.all_eq_true.mp hall r (List.mem_range.mpr hr)
  rw [hs, if_pos rfl] at h
  exact List.contains_iff_mem.mp h

private theorem tickOfRow_eq_tick {r : ℕ} (hr : r ∈ parseRowIds) :
    ∀ i k, k < arity i → (stageOf r).1 = i → (stageOf r).2 = k → tick i k = tickOfRow r := by
  have hall : parseRowIds.all (fun r =>
    let s := stageOf r
    if s.2 < arity s.1 then decide (tick s.1 s.2 = tickOfRow r) else decide (tickOfRow r = 0)) = true := by
    decide
  intro i k hk h1 h2
  have h := List.all_eq_true.mp hall r hr
  dsimp only at h; rw [h1, h2, ite_eq_left hk] at h
  exact of_decide_eq_true h

private theorem tickOfRow_zero_iff {r : ℕ} (hr : r ∈ parseRowIds) :
    tickOfRow r = 0 → ¬ ((stageOf r).2 < arity (stageOf r).1) := by
  have hall : parseRowIds.all (fun r =>
    if tickOfRow r = 0 then decide (¬ ((stageOf r).2 < arity (stageOf r).1)) else true) = true := by
    decide
  intro hz
  have h := List.all_eq_true.mp hall r hr
  rw [ite_eq_left hz] at h
  exact of_decide_eq_true h

private theorem steps_of_chainValid : ∀ (l : List ℕ) (c : ℕ),
    chainValid l c = true →
    Steps bF tM c (l.map fun n => ⟨n % 1263, Nat.mod_lt _ (by decide)⟩)
  | [], c, h => by
    unfold chainValid at h; rw [of_decide_eq_true h]; exact Steps.nil
  | [a], c, h => by
    unfold chainValid at h; obtain ⟨rfl, ht0, rfl⟩ := of_decide_eq_true h
    refine Steps.push ⟨0, by decide⟩ Steps.nil (producerAt_of_non_sq _ (Or.inl ht0)) ?_ (by omega) ?_
    · rw [key_tM_tag0 _ ht0]; rfl
    · intro i k hk hlab
      rw [key_tM_tag0 _ ht0] at hlab; unfold label at hlab
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true hlab; decide
  | a :: b :: rest, c, h => by
    unfold chainValid at h
    dsimp only at h
    have hnext_lt : ∀ {c'}, chainValid (b :: rest) c' = true → b < 1263 := by
      intro c' htail
      cases rest with
      | nil => unfold chainValid at htail; have := of_decide_eq_true htail; omega
      | cons d ds =>
        unfold chainValid at htail; dsimp only at htail
        by_cases ht' : (if specTag b = 1 then tickOfRow (specB b) else 0) = 0
        · rw [ite_eq_left ht'] at htail; simp only [Bool.and_eq_true] at htail; have := of_decide_eq_true htail.1; omega
        · rw [ite_eq_right ht'] at htail; simp only [Bool.and_eq_true] at htail; have := of_decide_eq_true htail.1.1; omega
    by_cases htk0 : (if specTag a = 1 then tickOfRow (specB a) else 0) = 0
    · rw [ite_eq_left htk0] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hok, htail⟩ := h
      obtain ⟨ha190, htags, hprev⟩ := of_decide_eq_true hok
      have haLt : a < 1263 := by omega
      have hbLt : b < 1263 := hnext_lt htail
      have ha_mod : a % 1263 = a := Nat.mod_eq_of_lt haLt
      have hb_mod : b % 1263 = b := Nat.mod_eq_of_lt hbLt
      refine Steps.push ⟨a % 1263, Nat.mod_lt _ (by decide)⟩ (steps_of_chainValid (b :: rest) c htail)
        (producerAt_of_non_sq _ (by simp only [ha_mod]; exact Or.inr htags)) ?_ le_rfl ?_
      · simp only [List.map_cons, List.head?_cons, Option.map_some, output_tM, hb_mod]
        rcases htags with ht | ht | ht | ht
        · rw [key_tM_tag1 _ (by simpa [ha_mod] using ht)]; simp only [ha_mod, hprev]
          have hwf := specOk_all a haLt; unfold specOkAt at hwf; dsimp only at hwf; rw [ht] at hwf
          have hr56 : specB a < 56 := (of_decide_eq_true hwf).2.2.2.2.1
          have hns : (stageOf (specB a)).1 ≠ .copy ∨ (stageOf (specB a)).2 ≠ 0 := by
            have : (List.range 56).all (fun r => decide ((stageOf r).1 ≠ .copy ∨ (stageOf r).2 ≠ 0)) = true := by decide
            exact of_decide_eq_true (List.all_eq_true.mp this (specB a) (List.mem_range.mpr hr56))
          cases hs : (stageOf (specB a)).1 <;> cases hk : (stageOf (specB a)).2 <;> simp_all [previousState]
        · rw [key_tM_tag5 _ (by simpa [ha_mod] using ht)]; simp [previousState, ha_mod, hprev]
        · rw [key_tM_tag6 _ (by simpa [ha_mod] using ht)]; simp [previousState, ha_mod, hprev]
        · rw [key_tM_tag7 _ (by simpa [ha_mod] using ht)]; simp [previousState, ha_mod, hprev]
      · intro i k hk hlab
        rcases htags with ht | ht | ht | ht
        · rw [key_tM_tag1 _ (by simpa [ha_mod] using ht)] at hlab
          unfold label at hlab; obtain ⟨h1, h2⟩ := of_decide_eq_true hlab
          simp only [ha_mod] at h1 h2
          have hwf := specOk_all a haLt; unfold specOkAt at hwf; dsimp only at hwf; rw [ht] at hwf
          have hw := of_decide_eq_true hwf
          have hr_mem := mem_parseRowIds_of_shape hw.2.2.2.2.1 hw.2.2.2.1
          rw [ite_eq_left ht] at htk0
          exact ((tickOfRow_zero_iff hr_mem htk0) (h1 ▸ h2 ▸ hk)).elim
        · rw [key_tM_tag5 _ (by simpa [ha_mod] using ht)] at hlab
          unfold label at hlab; obtain ⟨rfl, rfl⟩ := of_decide_eq_true hlab; simp [arity] at hk
        · rw [key_tM_tag6 _ (by simpa [ha_mod] using ht)] at hlab
          unfold label at hlab; obtain ⟨rfl, rfl⟩ := of_decide_eq_true hlab; simp [arity] at hk
        · rw [key_tM_tag7 _ (by simpa [ha_mod] using ht)] at hlab
          unfold label at hlab; obtain ⟨rfl, rfl⟩ := of_decide_eq_true hlab; simp [arity] at hk
    · rw [ite_eq_right htk0] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hok, htk_eq⟩, hlt_c, htail⟩ := h
      obtain ⟨ha190, htags, hprev⟩ := of_decide_eq_true hok
      have ht1 : specTag a = 1 := by by_contra hne; rw [ite_eq_right hne] at htk0; exact htk0 rfl
      rw [ite_eq_left ht1] at htk_eq hlt_c
      have htk_c : tickOfRow (specB a) = c := of_decide_eq_true htk_eq
      have hpc_lt : maxTick (b :: rest) < tickOfRow (specB a) := of_decide_eq_true hlt_c
      have haLt : a < 1263 := by omega
      have hbLt : b < 1263 := hnext_lt htail
      have ha_mod : a % 1263 = a := Nat.mod_eq_of_lt haLt
      have hb_mod : b % 1263 = b := Nat.mod_eq_of_lt hbLt
      refine Steps.push ⟨a % 1263, Nat.mod_lt _ (by decide)⟩
        (steps_of_chainValid (b :: rest) (maxTick (b :: rest)) htail)
        (producerAt_of_non_sq _ (Or.inr (Or.inl (by simpa [ha_mod] using ht1)))) ?_ (by omega) ?_
      · simp only [List.map_cons, List.head?_cons, Option.map_some, output_tM, hb_mod]
        rw [key_tM_tag1 _ (by simpa [ha_mod] using ht1)]; simp only [ha_mod, hprev]
        have hwf := specOk_all a haLt; unfold specOkAt at hwf; dsimp only at hwf; rw [ht1] at hwf
        have hr56 : specB a < 56 := (of_decide_eq_true hwf).2.2.2.2.1
        have hns : (stageOf (specB a)).1 ≠ .copy ∨ (stageOf (specB a)).2 ≠ 0 := by
          have : (List.range 56).all (fun r => decide ((stageOf r).1 ≠ .copy ∨ (stageOf r).2 ≠ 0)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp this (specB a) (List.mem_range.mpr hr56))
        cases hs : (stageOf (specB a)).1 <;> cases hk : (stageOf (specB a)).2 <;> simp_all [previousState]
      · intro i k hk hlab
        rw [key_tM_tag1 _ (by simpa [ha_mod] using ht1)] at hlab
        unfold label at hlab; obtain ⟨h1, h2⟩ := of_decide_eq_true hlab
        simp only [ha_mod] at h1 h2
        have hwf := specOk_all a haLt; unfold specOkAt at hwf; dsimp only at hwf; rw [ht1] at hwf
        have hw := of_decide_eq_true hwf
        have hr_mem := mem_parseRowIds_of_shape hw.2.2.2.2.1 hw.2.2.2.1
        have heq := tickOfRow_eq_tick hr_mem i k hk h1 h2
        omega

theorem txSteps : Steps bF tM 146 txChain :=
  steps_of_chainValid txChainList 146 txChain_ok.1

/-- Computable analogue of `findSlot` on `txChainList` using `specTag`/`specB`. -/
private def findSlotNat (s_id k : ℕ) : List ℕ → Option (ℕ × ℕ × ℕ)
  | [] => none
  | a :: rest =>
    if specTag a = 0 then
      if s_id = 0 ∧ k = 0 then some (a, 0, withdrawalRoot0) else findSlotNat s_id k rest
    else if specTag a = 1 then
      let st := stageOf (specB a)
      if s_id = st.1.ctorIdx ∧ k = st.2 then
        some (a, frozenDigestNat (specA a),
          if specB a = 4 then withdrawalRoot1 else if specB a = 33 then withdrawalRoot2 else 0)
      else findSlotNat s_id k rest
    else if specTag a = 5 ∨ specTag a = 6 then
      if s_id = 0 ∧ k = 6 then some (a, frozenDigestNat (specA a), 0) else findSlotNat s_id k rest
    else if specTag a = 7 then
      if s_id = 0 ∧ k = 5 then some (a, frozenDigestNat (specA a), 0) else findSlotNat s_id k rest
    else findSlotNat s_id k rest

private theorem ctorIdx_eq_iff (a b : Test) : a.ctorIdx = b.ctorIdx ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem findSlot_cons_ask (t : Exchange.Trace) (i j : Test) (k n : ℕ) {Q : ℕ} (x : Fin Q) (rest : List (Fin Q))
    (data : Bytes) (d r : Digest) (hkey : key t x = .ask j n data d r) :
    findSlot t i k (x :: rest) =
      if i = j ∧ k = n ∧ data = input t x then some ⟨x, d, r, rest⟩ else findSlot t i k rest := by
  simp only [findSlot, hkey]

private theorem findSlot_of_nat (i : Test) (k : ℕ) :
    ∀ (l : List ℕ), (∀ x ∈ l, x < 1263 ∧ (specTag x = 0 ∨ specTag x = 1 ∨ specTag x = 5 ∨ specTag x = 6 ∨ specTag x = 7)) →
    ∀ a d r, findSlotNat i.ctorIdx k l = some (a, d, r) →
    ∃ path, findSlot tM i k (l.map fun n => ⟨n % 1263, Nat.mod_lt _ (by decide)⟩) =
      some ⟨⟨a % 1263, Nat.mod_lt _ (by decide)⟩, mkDigest d, mkDigest r, path⟩
  | [], _, _, _, _, h => by cases h
  | x :: rest, hmem, a, d, r, h => by
    have hx := hmem x List.mem_cons_self
    have hrest : ∀ y ∈ rest, y < 1263 ∧ (specTag y = 0 ∨ specTag y = 1 ∨ specTag y = 5 ∨ specTag y = 6 ∨ specTag y = 7) :=
      fun y hy => hmem y (List.mem_cons_of_mem _ hy)
    have hx_mod : x % 1263 = x := Nat.mod_eq_of_lt hx.1
    have ih := findSlot_of_nat i k rest hrest a d r
    rw [List.map_cons]
    unfold findSlotNat at h
    rcases hx.2 with ht | ht | ht | ht | ht
    · rw [findSlot_cons_ask tM _ _ _ _ _ _ _ _ _ (key_tM_tag0 _ (by simpa [hx_mod] using ht))]
      simp only [ht, ↓reduceIte] at h
      have heq : (i = .copy ∧ k = 0 ∧ mappedKey ⟨x % 1263, Nat.mod_lt _ (by decide)⟩ = input tM ⟨x % 1263, Nat.mod_lt _ (by decide)⟩) ↔
          (i.ctorIdx = 0 ∧ k = 0) := by
        rw [input_tM, ← ctorIdx_eq_iff]; simp [Test.ctorIdx]
      by_cases hc : i.ctorIdx = 0 ∧ k = 0
      · rw [ite_eq_left hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        rw [ite_eq_left (heq.mpr hc)]; exact ⟨_, rfl⟩
      · rw [ite_eq_right hc] at h
        rw [ite_eq_right (mt heq.mp hc)]; exact ih h
    · rw [findSlot_cons_ask tM _ _ _ _ _ _ _ _ _ (key_tM_tag1 _ (by simpa [hx_mod] using ht))]
      simp only [ht, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      have hfin : (⟨x % 1263, Nat.mod_lt _ (by decide)⟩ : Fin 1263) = ⟨x, hx.1⟩ := Fin.ext hx_mod
      rw [hfin]
      have heq : (i = (stageOf (specB x)).1 ∧ k = (stageOf (specB x)).2 ∧
          mappedKey ⟨x, hx.1⟩ = input tM ⟨x, hx.1⟩) ↔
          (i.ctorIdx = (stageOf (specB x)).1.ctorIdx ∧ k = (stageOf (specB x)).2) := by
        rw [input_tM, ← ctorIdx_eq_iff]; simp
      by_cases hc : i.ctorIdx = (stageOf (specB x)).1.ctorIdx ∧ k = (stageOf (specB x)).2
      · rw [ite_eq_left hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        rw [ite_eq_left (heq.mpr hc)]
        have hdig : frozenDigest (specA x) = mkDigest (frozenDigestNat (specA x)) := rfl
        refine ⟨List.map (fun n => ⟨n % 1263, Nat.mod_lt _ (by decide)⟩) rest, ?_⟩
        rw [← hfin]; congr 2; · simp only [hx_mod]; exact hdig
        · simp only [hx_mod]; split_ifs <;> rfl
      · rw [ite_eq_right hc] at h
        rw [ite_eq_right (mt heq.mp hc)]; exact ih h
    · rw [findSlot_cons_ask tM _ _ _ _ _ _ _ _ _ (key_tM_tag5 _ (by simpa [hx_mod] using ht))]
      simp only [ht, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, true_or, ↓reduceIte] at h
      have heq : (i = .copy ∧ k = 6 ∧ mappedKey ⟨x % 1263, Nat.mod_lt _ (by decide)⟩ = input tM ⟨x % 1263, Nat.mod_lt _ (by decide)⟩) ↔
          (i.ctorIdx = 0 ∧ k = 6) := by
        rw [input_tM, ← ctorIdx_eq_iff]; simp [Test.ctorIdx]
      by_cases hc : i.ctorIdx = 0 ∧ k = 6
      · rw [ite_eq_left hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        rw [ite_eq_left (heq.mpr hc)]
        refine ⟨List.map (fun n => ⟨n % 1263, Nat.mod_lt _ (by decide)⟩) rest, ?_⟩
        simp only [hx_mod]; rfl
      · rw [ite_eq_right hc] at h
        rw [ite_eq_right (mt heq.mp hc)]; exact ih h
    · rw [findSlot_cons_ask tM _ _ _ _ _ _ _ _ _ (key_tM_tag6 _ (by simpa [hx_mod] using ht))]
      simp only [ht, show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, or_true, ↓reduceIte] at h
      have heq : (i = .copy ∧ k = 6 ∧ mappedKey ⟨x % 1263, Nat.mod_lt _ (by decide)⟩ = input tM ⟨x % 1263, Nat.mod_lt _ (by decide)⟩) ↔
          (i.ctorIdx = 0 ∧ k = 6) := by
        rw [input_tM, ← ctorIdx_eq_iff]; simp [Test.ctorIdx]
      by_cases hc : i.ctorIdx = 0 ∧ k = 6
      · rw [ite_eq_left hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        rw [ite_eq_left (heq.mpr hc)]
        refine ⟨List.map (fun n => ⟨n % 1263, Nat.mod_lt _ (by decide)⟩) rest, ?_⟩
        simp only [hx_mod]; rfl
      · rw [ite_eq_right hc] at h
        rw [ite_eq_right (mt heq.mp hc)]; exact ih h
    · rw [findSlot_cons_ask tM _ _ _ _ _ _ _ _ _ (key_tM_tag7 _ (by simpa [hx_mod] using ht))]
      simp only [ht, show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 6 by decide, or_self, ↓reduceIte] at h
      have heq : (i = .copy ∧ k = 5 ∧ mappedKey ⟨x % 1263, Nat.mod_lt _ (by decide)⟩ = input tM ⟨x % 1263, Nat.mod_lt _ (by decide)⟩) ↔
          (i.ctorIdx = 0 ∧ k = 5) := by
        rw [input_tM, ← ctorIdx_eq_iff]; simp [Test.ctorIdx]
      by_cases hc : i.ctorIdx = 0 ∧ k = 5
      · rw [ite_eq_left hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        rw [ite_eq_left (heq.mpr hc)]
        refine ⟨List.map (fun n => ⟨n % 1263, Nat.mod_lt _ (by decide)⟩) rest, ?_⟩
        simp only [hx_mod]; rfl
      · rw [ite_eq_right hc] at h
        rw [ite_eq_right (mt heq.mp hc)]; exact ih h

private theorem txChainList_props :
    ∀ x ∈ txChainList, x < 1263 ∧ (specTag x = 0 ∨ specTag x = 1 ∨ specTag x = 5 ∨ specTag x = 6 ∨ specTag x = 7) := by
  have hall : txChainList.all (fun x => decide (x < 1263 ∧ (specTag x = 0 ∨ specTag x = 1 ∨ specTag x = 5 ∨ specTag x = 6 ∨ specTag x = 7))) = true := by
    decide
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp hall x hx)

private theorem findSlotNat_copy0 : findSlotNat 0 0 txChainList = some (0, 0, withdrawalRoot0) := by decide

private theorem findSlotNat_rows :
    parseRowIds.all (fun r =>
      let st := stageOf r
      let p := rowPosNat r
      let rt := if r = 4 then withdrawalRoot1 else if r = 33 then withdrawalRoot2 else 0
      decide (findSlotNat st.1.ctorIdx st.2 txChainList = some (p, frozenDigestNat (specA p), rt) ∧ p < 1263)) = true := by
  decide

private theorem findSlotNat_all_slots :
    (List.range 15).all (fun sid =>
      let ar := if sid = 5 then 10 else if sid = 14 then 6 else 1
      (List.range ar).all fun k => (findSlotNat sid k txChainList).isSome) = true := by
  decide

theorem txRecorded : Run.Recorded tM bF txChain where
  clock := ⟨146, txSteps⟩
  capacity := by rw [txChain, List.length_map, txChain_ok.2]; decide
  complete := by
    intro i k hk
    have hsid : i.ctorIdx < 15 := by cases i <;> decide
    have har : k < (if i.ctorIdx = 5 then 10 else if i.ctorIdx = 14 then 6 else 1) := by
      cases i <;> simpa [Test.ctorIdx, arity] using hk
    have h1 := List.all_eq_true.mp findSlotNat_all_slots i.ctorIdx (List.mem_range.mpr hsid)
    have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr har)
    obtain ⟨⟨a, d, r⟩, hfn⟩ := Option.isSome_iff_exists.mp h2
    obtain ⟨path, hfs⟩ := findSlot_of_nat i k txChainList txChainList_props a d r hfn
    rw [txChain, hfs]; rfl

private theorem option_getD_eq {α : Type} {o : Option α} {x : α} (h : o = some x) (d : α) :
    o.getD d = x := by rw [h]; rfl

theorem script_copy0 :
    (script txRecorded .copy 0).pos = ⟨0, by decide⟩ ∧
    (script txRecorded .copy 0).root = mkDigest withdrawalRoot0 := by
  obtain ⟨path, hfs⟩ := findSlot_of_nat .copy 0 txChainList txChainList_props 0 0 withdrawalRoot0 findSlotNat_copy0
  change findSlot tM .copy 0 txChain = _ at hfs
  have hsc : script txRecorded .copy 0 = ⟨⟨0 % 1263, Nat.mod_lt _ (by decide)⟩, mkDigest 0, mkDigest withdrawalRoot0, path⟩ :=
    option_getD_eq hfs _
  rw [hsc]; exact ⟨rfl, rfl⟩

theorem script_row {r : ℕ} (hr : r ∈ parseRowIds) :
    (script txRecorded (stageOf r).1 (stageOf r).2).pos = ⟨rowPosNat r % 1263, Nat.mod_lt _ (by decide)⟩ ∧
    (script txRecorded (stageOf r).1 (stageOf r).2).root =
      mkDigest (if r = 4 then withdrawalRoot1 else if r = 33 then withdrawalRoot2 else 0) ∧
    rowPosNat r < 1263 := by
  have h := of_decide_eq_true (List.all_eq_true.mp findSlotNat_rows r hr)
  obtain ⟨path, hfs⟩ := findSlot_of_nat (stageOf r).1 (stageOf r).2 txChainList txChainList_props
    (rowPosNat r) (frozenDigestNat (specA (rowPosNat r)))
    (if r = 4 then withdrawalRoot1 else if r = 33 then withdrawalRoot2 else 0) h.1
  change findSlot tM (stageOf r).1 (stageOf r).2 txChain = _ at hfs
  have hsc : script txRecorded (stageOf r).1 (stageOf r).2 =
      ⟨⟨rowPosNat r % 1263, Nat.mod_lt _ (by decide)⟩, mkDigest (frozenDigestNat (specA (rowPosNat r))),
        mkDigest (if r = 4 then withdrawalRoot1 else if r = 33 then withdrawalRoot2 else 0), path⟩ :=
    option_getD_eq hfs _
  rw [hsc]; exact ⟨rfl, rfl, h.2⟩

theorem script_theta0_root : (script txRecorded .theta 0).root = mkDigest withdrawalRoot1 := by
  have h := script_row (r := 4) (by decide); exact h.2.1

theorem script_fold1_root : (script txRecorded .fold₁ 0).root = mkDigest withdrawalRoot2 := by
  have h := script_row (r := 33) (by decide); exact h.2.1

/-! ### 3. Symbolic slices of `xM = Pin3Wire.swapMagic proofBytes37` & `fixture_parseProof_some` -/

private theorem drop_add_eq (a b : ℕ) (l : Bytes) : l.drop (a + b) = (l.drop a).drop b := by
  rw [List.drop_drop, Nat.add_comm]

private theorem slice_xM_body {off len : ℕ} (ho : 16 ≤ off) (hle : off + len ≤ 64952) :
    slice xM off len = slice proofBody (off - 16) len := by
  unfold xM; rw [swapMagic_proofBytes37_eq]
  have hhd : ("ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0).length = 16 := by decide
  unfold slice
  conv_lhs => rw [List.append_assoc, show off = 16 + (off - 16) by omega, drop_add_eq,
      List.drop_left' hhd,
      List.drop_append_of_le_length (by rw [body_size]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, body_size]; omega)]

private theorem slice_xM_hints {off len : ℕ} (ho : 64952 ≤ off) :
    slice xM off len = slice proofHints (off - 64952) len := by
  unfold xM; rw [swapMagic_proofBytes37_eq]
  have hhd : (("ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) ++ proofBody).length = 64952 := by
    rw [List.length_append, body_size]; decide
  unfold slice
  conv_lhs => rw [show off = 64952 + (off - 64952) by omega, drop_add_eq, List.drop_left' hhd]

private theorem slice_concat_left (a b : Bytes) {off len : ℕ} (hle : off + len ≤ a.length) :
    slice (a ++ b) off len = slice a off len := by
  unfold slice
  rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem slice_concat_right (a b : Bytes) {off len : ℕ} (hge : a.length ≤ off) :
    slice (a ++ b) off len = slice b (off - a.length) len := by
  unfold slice
  conv_lhs => rw [show off = a.length + (off - a.length) by omega, drop_add_eq, List.drop_left]

private theorem slice_self_eq (a : Bytes) {n : ℕ} (h : a.length = n) : slice a 0 n = a := by
  unfold slice; rw [List.drop_zero, ← h, List.take_length]

private theorem slice_xM_root0 : slice xM 16 32 = octets (mkDigest withdrawalRoot0) := by
  rw [slice_xM_body (by decide) (by decide)]
  unfold proofBody; simp only [List.append_assoc]
  rw [slice_concat_left _ _ (by rw [octets_length'])]
  exact slice_self_eq _ (octets_length' _)

private theorem slice_xM_semBlock {off len : ℕ} (hle : off + len ≤ 7992) :
    slice xM (48 + off) len = slice segSemBlock off len := by
  rw [slice_xM_body (by omega) (by omega)]
  unfold proofBody
  simp only [List.append_assoc]
  rw [slice_concat_right _ _ (by rw [octets_length']; omega)]
  rw [octets_length', show 48 + off - 16 - 32 = off by omega]
  exact slice_concat_left _ _ (by rw [segSemBlock_length]; exact hle)

private theorem slice_xM_root1 : slice xM 73 32 = octets (mkDigest withdrawalRoot1) := by
  have h := slice_xM_semBlock (off := 25) (len := 32) (by decide)
  change slice xM 73 32 = _ at h; rw [h]
  unfold segSemBlock
  have h4 : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten.length = 20 :=
    flatten_ofFn_const_len _ (fun _ => rfl)
  simp only [List.append_assoc]
  rw [slice_concat_right _ _ (by omega), h4, show 25 - 20 = 5 by decide]
  have h5 : ([1, 32, 0, 0, 0] : Bytes).length = 5 := rfl
  rw [slice_concat_right _ _ (by omega), h5, show (5 : ℕ) - 5 = 0 by decide]
  rw [slice_concat_left _ _ (by rw [octets_length'])]
  exact slice_self_eq _ (octets_length' _)

private def postSemBytes : Bytes :=
  encoded 1800 (wordAt withdrawalOodAnswersNat) ++
  encoded 40 (wordAt withdrawalG0Nat) ++
  encoded 240 (wordAt withdrawalFold1Nat) ++
  octets (mkDigest withdrawalRoot2) ++
  encoded 240 (wordAt withdrawalFold2Nat) ++
  encoded 2560 (wordAt withdrawalFinalTableNat) ++
  segOpenings ++
  segSibs 330 sibAt0 17 ++
  segSibs 330 sibAt1 17 ++
  segSibs 290 sibAt2 17 ++
  segFinalRounds

private theorem slice_xM_postSem {off len : ℕ} (hge : 8040 ≤ off) (hle : off + len ≤ 64952) :
    slice xM off len = slice postSemBytes (off - 8040) len := by
  rw [slice_xM_body (by omega) hle]
  have hp : (octets (mkDigest withdrawalRoot0) ++ segSemBlock).length = 8024 := by
    rw [List.length_append, octets_length', segSemBlock_length]
  have hr : proofBody = (octets (mkDigest withdrawalRoot0) ++ segSemBlock) ++ postSemBytes := by
    unfold proofBody postSemBytes; simp only [List.append_assoc]
  rw [hr, slice_concat_right _ _ (by rw [hp]; omega), hp, show off - 16 - 8024 = off - 8040 by omega]

private theorem slice_xM_root2 : slice xM 10120 32 = octets (mkDigest withdrawalRoot2) := by
  rw [slice_xM_postSem (by decide) (by decide)]
  have h1 : (encoded 1800 (wordAt withdrawalOodAnswersNat) ++
      encoded 40 (wordAt withdrawalG0Nat) ++
      encoded 240 (wordAt withdrawalFold1Nat)).length = 2080 := by simp [encoded_length]
  have hr : postSemBytes = (encoded 1800 (wordAt withdrawalOodAnswersNat) ++
      encoded 40 (wordAt withdrawalG0Nat) ++ encoded 240 (wordAt withdrawalFold1Nat)) ++
      octets (mkDigest withdrawalRoot2) ++
      (encoded 240 (wordAt withdrawalFold2Nat) ++ encoded 2560 (wordAt withdrawalFinalTableNat) ++
       segOpenings ++ segSibs 330 sibAt0 17 ++ segSibs 330 sibAt1 17 ++ segSibs 290 sibAt2 17 ++ segFinalRounds) := by
    unfold postSemBytes; simp only [List.append_assoc]
  rw [hr]; exact slice_append_mid _ _ _ h1 (octets_length' _)

private theorem slice_xM_row30 : slice xM 8040 1800 = encoded 1800 (wordAt withdrawalOodAnswersNat) := by
  rw [slice_xM_postSem (by decide) (by decide)]; unfold postSemBytes; simp only [List.append_assoc]
  rw [slice_concat_left _ _ (by rw [encoded_length])]; exact slice_self_eq _ (encoded_length 1800 _)

private theorem slice_xM_row31 : slice xM 9840 40 = encoded 40 (wordAt withdrawalG0Nat) := by
  rw [slice_xM_postSem (by decide) (by decide)]
  have hr : postSemBytes = encoded 1800 (wordAt withdrawalOodAnswersNat) ++
      encoded 40 (wordAt withdrawalG0Nat) ++
      (encoded 240 (wordAt withdrawalFold1Nat) ++ octets (mkDigest withdrawalRoot2) ++
       encoded 240 (wordAt withdrawalFold2Nat) ++ encoded 2560 (wordAt withdrawalFinalTableNat) ++
       segOpenings ++ segSibs 330 sibAt0 17 ++ segSibs 330 sibAt1 17 ++ segSibs 290 sibAt2 17 ++ segFinalRounds) := by
    unfold postSemBytes; simp only [List.append_assoc]
  rw [hr]; exact slice_append_mid _ _ _ (encoded_length 1800 _) (encoded_length 40 _)

private theorem slice_xM_row32 : slice xM 9880 240 = encoded 240 (wordAt withdrawalFold1Nat) := by
  rw [slice_xM_postSem (by decide) (by decide)]
  have hr : postSemBytes = (encoded 1800 (wordAt withdrawalOodAnswersNat) ++ encoded 40 (wordAt withdrawalG0Nat)) ++
      encoded 240 (wordAt withdrawalFold1Nat) ++
      (octets (mkDigest withdrawalRoot2) ++ encoded 240 (wordAt withdrawalFold2Nat) ++
       encoded 2560 (wordAt withdrawalFinalTableNat) ++ segOpenings ++
       segSibs 330 sibAt0 17 ++ segSibs 330 sibAt1 17 ++ segSibs 290 sibAt2 17 ++ segFinalRounds) := by
    unfold postSemBytes; simp only [List.append_assoc]
  rw [hr]; exact slice_append_mid _ _ _ (by simp [encoded_length]) (encoded_length 240 _)

private theorem slice_xM_row33 :
    slice xM 10120 272 = octets (mkDigest withdrawalRoot2) ++ encoded 240 (wordAt withdrawalFold2Nat) := by
  rw [slice_xM_postSem (by decide) (by decide)]
  have hr : postSemBytes = (encoded 1800 (wordAt withdrawalOodAnswersNat) ++ encoded 40 (wordAt withdrawalG0Nat) ++
      encoded 240 (wordAt withdrawalFold1Nat)) ++
      (octets (mkDigest withdrawalRoot2) ++ encoded 240 (wordAt withdrawalFold2Nat)) ++
      (encoded 2560 (wordAt withdrawalFinalTableNat) ++ segOpenings ++
       segSibs 330 sibAt0 17 ++ segSibs 330 sibAt1 17 ++ segSibs 290 sibAt2 17 ++ segFinalRounds) := by
    unfold postSemBytes; simp only [List.append_assoc]
  rw [hr]; exact slice_append_mid _ _ _ (by simp [encoded_length]) (by simp [octets_length', encoded_length])

private theorem slice_xM_row34 : slice xM 10392 2560 = encoded 2560 (wordAt withdrawalFinalTableNat) := by
  rw [slice_xM_postSem (by decide) (by decide)]
  have hr : postSemBytes = (encoded 1800 (wordAt withdrawalOodAnswersNat) ++ encoded 40 (wordAt withdrawalG0Nat) ++
      encoded 240 (wordAt withdrawalFold1Nat) ++ octets (mkDigest withdrawalRoot2) ++
      encoded 240 (wordAt withdrawalFold2Nat)) ++
      encoded 2560 (wordAt withdrawalFinalTableNat) ++
      (segOpenings ++ segSibs 330 sibAt0 17 ++ segSibs 330 sibAt1 17 ++ segSibs 290 sibAt2 17 ++ segFinalRounds) := by
    unfold postSemBytes; simp only [List.append_assoc]
  rw [hr]; exact slice_append_mid _ _ _ (by simp [octets_length', encoded_length]) (encoded_length 2560 _)

private def preOpenBytes : Bytes :=
  encoded 1800 (wordAt withdrawalOodAnswersNat) ++
  encoded 40 (wordAt withdrawalG0Nat) ++
  encoded 240 (wordAt withdrawalFold1Nat) ++
  octets (mkDigest withdrawalRoot2) ++
  encoded 240 (wordAt withdrawalFold2Nat) ++
  encoded 2560 (wordAt withdrawalFinalTableNat)

private theorem preOpenBytes_length : preOpenBytes.length = 4912 := by
  unfold preOpenBytes; simp [octets_length', encoded_length]

private theorem slice_xM_opening (k : Fin 21) :
    slice xM (12952 + 928 * k.val) 928 = segOpening k := by
  rw [slice_xM_postSem (by omega) (by have := k.isLt; omega)]
  obtain ⟨pre, post, hflat, hpre⟩ := flatten_ofFn_split segOpening segOpening_length k
  have htot : postSemBytes = (preOpenBytes ++ pre) ++ segOpening k ++
      (post ++ segSibs 330 sibAt0 17 ++ segSibs 330 sibAt1 17 ++ segSibs 290 sibAt2 17 ++ segFinalRounds) := by
    unfold postSemBytes preOpenBytes segOpenings; rw [hflat]; simp only [List.append_assoc]
  rw [htot]
  exact slice_append_mid _ _ _ (by rw [List.length_append, preOpenBytes_length, hpre]; omega) (segOpening_length k)

private theorem slice_xM_sibs :
    slice xM 32440 (32 * 347) = segSibs 330 sibAt0 17 ∧
    slice xM 43544 (32 * 347) = segSibs 330 sibAt1 17 ∧
    slice xM 54648 (32 * 307) = segSibs 290 sibAt2 17 := by
  have hpre : (preOpenBytes ++ segOpenings).length = 24400 := by
    rw [List.length_append, preOpenBytes_length, segOpenings_length]
  refine ⟨?_, ?_, ?_⟩
  · rw [slice_xM_postSem (by decide) (by decide)]
    have hr : postSemBytes = (preOpenBytes ++ segOpenings) ++ segSibs 330 sibAt0 17 ++
        (segSibs 330 sibAt1 17 ++ segSibs 290 sibAt2 17 ++ segFinalRounds) := by
      unfold postSemBytes preOpenBytes; simp only [List.append_assoc]
    rw [hr]; exact slice_append_mid _ _ _ hpre (by rw [segSibs_length])
  · rw [slice_xM_postSem (by decide) (by decide)]
    have hr : postSemBytes = (preOpenBytes ++ segOpenings ++ segSibs 330 sibAt0 17) ++ segSibs 330 sibAt1 17 ++
        (segSibs 290 sibAt2 17 ++ segFinalRounds) := by
      unfold postSemBytes preOpenBytes; simp only [List.append_assoc]
    rw [hr]; exact slice_append_mid _ _ _ (by rw [List.length_append, hpre, segSibs_length]) (by rw [segSibs_length])
  · rw [slice_xM_postSem (by decide) (by decide)]
    have hr : postSemBytes = (preOpenBytes ++ segOpenings ++ segSibs 330 sibAt0 17 ++ segSibs 330 sibAt1 17) ++
        segSibs 290 sibAt2 17 ++ segFinalRounds := by
      unfold postSemBytes preOpenBytes; simp only [List.append_assoc]
    rw [hr]
    exact slice_append_mid _ _ _ (by rw [List.length_append, List.length_append, hpre, segSibs_length, segSibs_length])
      (by rw [segSibs_length])

private theorem slice_xM_finalRound (k : Fin 6) :
    slice xM (64472 + 80 * k.val) 80 = segFinalRound k := by
  rw [slice_xM_postSem (by omega) (by have := k.isLt; omega)]
  have hpre : (preOpenBytes ++ segOpenings ++ segSibs 330 sibAt0 17 ++ segSibs 330 sibAt1 17 ++ segSibs 290 sibAt2 17).length = 56432 := by
    simp [preOpenBytes_length, segOpenings_length, segSibs_length]
  obtain ⟨pre, post, hflat, hpre2⟩ := flatten_ofFn_split segFinalRound segFinalRound_length k
  have hr : postSemBytes = ((preOpenBytes ++ segOpenings ++ segSibs 330 sibAt0 17 ++ segSibs 330 sibAt1 17 ++ segSibs 290 sibAt2 17) ++ pre) ++
      segFinalRound k ++ post := by
    unfold postSemBytes preOpenBytes segFinalRounds; rw [hflat]; simp only [List.append_assoc]
  rw [hr]
  exact slice_append_mid _ _ _ (by rw [List.length_append, hpre, hpre2]; omega) (segFinalRound_length k)

private theorem slice_xM_semRow_header_payload (r : ℕ) (hr : r ≤ 27) :
    ∃ tag n, shape r = some (tag, n) ∧
      slice xM (recordOffset r) 5 = tag ++ le32 n ∧
      slice xM (recordOffset r + 5) n = fixtureFramePayload r ∧
      (r ≠ 4 → wordsOK (fixtureFramePayload r) n) := by
  have h4 : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten.length = 20 :=
    flatten_ofFn_const_len _ (fun _ => rfl)
  have h11 : (List.ofFn fun _ : Fin 11 => segEmpty5).flatten.length = 55 :=
    flatten_ofFn_const_len _ (fun _ => rfl)
  have h10 : (List.ofFn segSemRound).flatten.length = 5450 :=
    flatten_ofFn_const_len segSemRound segSemRound_length
  by_cases hr4 : r < 4
  · refine ⟨[0], 0, by unfold shape; rw [ite_eq_left (by omega)], ?_, ?_, fun _ =>
      ⟨fixtureFramePayload_length r [0] 0 (by unfold shape; rw [ite_eq_left (by omega)]), fun i hi => by omega⟩⟩
    · have hoff : recordOffset r = 48 + 5 * r := by unfold recordOffset; split_ifs <;> omega
      rw [hoff, slice_xM_semBlock (by omega)]
      obtain ⟨pre, post, hflat, hpre⟩ := flatten_ofFn_split (fun _ : Fin 4 => segEmpty5) (fun _ => rfl) ⟨r, hr4⟩
      unfold segSemBlock; rw [hflat]
      have hr' : (pre ++ segEmpty5 ++ post) ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
          (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
          (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat)) =
          pre ++ segEmpty5 ++ (post ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
          (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
          (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat))) := by
        simp only [List.append_assoc]
      rw [hr']; exact slice_append_mid _ _ _ hpre rfl
    · unfold slice fixtureFramePayload; simp [show r ≠ 4 by omega, show r ≠ 16 by omega,
        show ¬(17 ≤ r ∧ r ≤ 26) by omega, show r ≠ 27 by omega, show r ≠ 30 by omega,
        show r ≠ 31 by omega, show r ≠ 32 by omega, show r ≠ 33 by omega, show r ≠ 34 by omega,
        show r ≠ 49 by omega, show ¬(50 ≤ r ∧ r ≤ 55) by omega]
  · by_cases he4 : r = 4
    · subst he4
      refine ⟨[1], 32, rfl, ?_, ?_, fun h => (h rfl).elim⟩
      · have hoff : recordOffset 4 = 48 + 20 := by decide
        rw [hoff, slice_xM_semBlock (by decide)]; unfold segSemBlock
        have hr' : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
            (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
            (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat)) =
            (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ [1, 32, 0, 0, 0] ++
            (octets (mkDigest withdrawalRoot1) ++ (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++
            ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
            (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat))) := by
          simp only [List.append_assoc]
        rw [hr']; exact slice_append_mid _ _ _ h4 rfl
      · have hoff : recordOffset 4 + 5 = 73 := by decide
        rw [hoff, slice_xM_root1]; rfl
    · by_cases hr15 : r ≤ 15
      · refine ⟨[0], 0, by unfold shape; rw [ite_eq_left (by omega)], ?_, ?_, fun _ =>
          ⟨fixtureFramePayload_length r [0] 0 (by unfold shape; rw [ite_eq_left (by omega)]), fun i hi => by omega⟩⟩
        · have hoff : recordOffset r = 48 + (57 + 5 * (r - 5)) := by unfold recordOffset; split_ifs <;> omega
          rw [hoff, slice_xM_semBlock (by omega)]
          obtain ⟨pre, post, hflat, hpre⟩ := flatten_ofFn_split (fun _ : Fin 11 => segEmpty5) (fun _ => rfl) ⟨r - 5, by omega⟩
          unfold segSemBlock; rw [hflat]
          have hp57 : ((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1))).length = 57 := by
            simp only [List.length_append, h4, octets_length', List.length_cons, List.length_nil]
          have hr' : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
              (pre ++ segEmpty5 ++ post) ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
              (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat)) =
              (((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1))) ++ pre) ++
              segEmpty5 ++ (post ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
              (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat))) := by
            simp only [List.append_assoc]
          rw [hr']; exact slice_append_mid _ _ _ (by rw [List.length_append, hp57, hpre]; change 57 + 5 * (r - 5) = 57 + 5 * (r - 5); rfl) rfl
        · unfold slice fixtureFramePayload; simp [show r ≠ 4 by omega, show r ≠ 16 by omega,
            show ¬(17 ≤ r ∧ r ≤ 26) by omega, show r ≠ 27 by omega, show r ≠ 30 by omega,
            show r ≠ 31 by omega, show r ≠ 32 by omega, show r ≠ 33 by omega, show r ≠ 34 by omega,
            show r ≠ 49 by omega, show ¬(50 ≤ r ∧ r ≤ 55) by omega]
      · by_cases he16 : r = 16
        · subst he16
          have hp112 : ((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
              (List.ofFn fun _ : Fin 11 => segEmpty5).flatten).length = 112 := by
            simp only [List.length_append, h4, h11, octets_length', List.length_cons, List.length_nil]
          have hfp16 : fixtureFramePayload 16 = encoded 20 (wordAt withdrawalSemTotalNat) := by
            unfold fixtureFramePayload; simp only [show ¬(16 : ℕ) = 4 by decide, ↓reduceIte]
          refine ⟨[2], 20, rfl, ?_, ?_, fun _ => by rw [hfp16]; exact encoded_wordsOK (by decide) _⟩
          · have hoff : recordOffset 16 = 48 + 112 := by decide
            rw [hoff, slice_xM_semBlock (by decide)]; unfold segSemBlock
            have hr' : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
                (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat)) =
                ((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                (List.ofFn fun _ : Fin 11 => segEmpty5).flatten) ++ [2, 20, 0, 0, 0] ++
                (encoded 20 (wordAt withdrawalSemTotalNat) ++ (List.ofFn segSemRound).flatten ++
                ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat))) := by simp only [List.append_assoc]
            rw [hr']; exact slice_append_mid _ _ _ hp112 rfl
          · have hoff : recordOffset 16 + 5 = 48 + 117 := by decide
            rw [hoff, slice_xM_semBlock (by decide), hfp16]; unfold segSemBlock
            have hr' : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
                (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat)) =
                ((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ [2, 20, 0, 0, 0]) ++
                encoded 20 (wordAt withdrawalSemTotalNat) ++
                ((List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat))) := by
              simp only [List.append_assoc]
            rw [hr']; exact slice_append_mid _ _ _ (by rw [List.length_append, hp112]; rfl) (encoded_length 20 _)
        · by_cases hr26 : r ≤ 26
          · have hp137 : ((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat))).length = 137 := by
              simp only [List.length_append, h4, h11, octets_length', encoded_length, List.length_cons, List.length_nil]
            obtain ⟨pre, post, hflat, hpre⟩ := flatten_ofFn_split segSemRound segSemRound_length ⟨r - 17, by omega⟩
            have hfp : fixtureFramePayload r = encoded 540 (wordAt (withdrawalSemRoundsNat.getD (r - 17) 0)) := by
              unfold fixtureFramePayload
              simp [show r ≠ 4 by omega, show r ≠ 16 by omega, show 17 ≤ r ∧ r ≤ 26 by omega]
            refine ⟨[2], 540, by unfold shape; simp [show ¬(r ≤ 3 ∨ 5 ≤ r ∧ r ≤ 15) by omega,
                show r ≠ 4 by omega, show r ≠ 16 by omega, show 17 ≤ r ∧ r ≤ 26 by omega],
              ?_, ?_, fun _ => by rw [hfp]; exact encoded_wordsOK (by decide) _⟩
            · have hoff : recordOffset r = 48 + (137 + 545 * (r - 17)) := by unfold recordOffset; split_ifs <;> omega
              rw [hoff, slice_xM_semBlock (by omega)]; unfold segSemBlock; rw [hflat]
              unfold segSemRound
              have hr' : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                  (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
                  (pre ++ ([2, 28, 2, 0, 0] ++ encoded 540 (wordAt (withdrawalSemRoundsNat.getD (r - 17) 0))) ++ post) ++
                  ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat)) =
                  (((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                  (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat))) ++ pre) ++
                  [2, 28, 2, 0, 0] ++ (encoded 540 (wordAt (withdrawalSemRoundsNat.getD (r - 17) 0)) ++ post ++
                  ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat))) := by simp only [List.append_assoc]
              rw [hr']; exact slice_append_mid _ _ _ (by rw [List.length_append, hp137, hpre]) rfl
            · have hoff : recordOffset r + 5 = 48 + (137 + 545 * (r - 17) + 5) := by unfold recordOffset; split_ifs <;> omega
              rw [hoff, slice_xM_semBlock (by omega), hfp]; unfold segSemBlock; rw [hflat]
              unfold segSemRound
              have hr' : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                  (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
                  (pre ++ ([2, 28, 2, 0, 0] ++ encoded 540 (wordAt (withdrawalSemRoundsNat.getD (r - 17) 0))) ++ post) ++
                  ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat)) =
                  ((((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                  (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat))) ++ pre) ++
                  [2, 28, 2, 0, 0]) ++ encoded 540 (wordAt (withdrawalSemRoundsNat.getD (r - 17) 0)) ++
                  (post ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat))) := by simp only [List.append_assoc]
              rw [hr']; exact slice_append_mid _ _ _ (by rw [List.length_append, List.length_append, hp137, hpre]; rfl) (encoded_length 540 _)
          · have he27 : r = 27 := by omega
            subst he27
            have hp5587 : ((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
                (List.ofFn segSemRound).flatten).length = 5587 := by
              simp only [List.length_append, h4, h11, h10, octets_length', encoded_length, List.length_cons, List.length_nil]
            have hfp27 : fixtureFramePayload 27 = encoded 2400 (wordAt withdrawalSemAnswersNat) := by
              unfold fixtureFramePayload; simp only [show ¬(27 : ℕ) = 4 by decide, show ¬(27 : ℕ) = 16 by decide,
                show ¬(17 ≤ (27 : ℕ) ∧ 27 ≤ 26) by decide, ↓reduceIte]
            refine ⟨[3], 2400, rfl, ?_, ?_, fun _ => by rw [hfp27]; exact encoded_wordsOK (by decide) _⟩
            · have hoff : recordOffset 27 = 48 + 5587 := by decide
              rw [hoff, slice_xM_semBlock (by decide)]; unfold segSemBlock
              have hr' : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                  (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
                  (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat)) =
                  ((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                  (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
                  (List.ofFn segSemRound).flatten) ++ [3, 96, 9, 0, 0] ++
                  encoded 2400 (wordAt withdrawalSemAnswersNat) := by simp only [List.append_assoc]
              rw [hr']; exact slice_append_mid _ _ _ hp5587 rfl
            · have hoff : recordOffset 27 + 5 = 48 + 5592 := by decide
              rw [hoff, slice_xM_semBlock (by decide), hfp27]; unfold segSemBlock
              have hr' : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                  (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
                  (List.ofFn segSemRound).flatten ++ ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat)) =
                  (((List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++ ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
                  (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++ ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
                  (List.ofFn segSemRound).flatten) ++ [3, 96, 9, 0, 0]) ++
                  encoded 2400 (wordAt withdrawalSemAnswersNat) ++ [] := by simp only [List.append_assoc, List.append_nil]
              rw [hr']; exact slice_append_mid _ _ _ (by rw [List.length_append, hp5587]; rfl) (encoded_length 2400 _)

private theorem pieces_30 (x c : Bytes) : Sequential.pieces x c 30 1800 = slice x 8040 1800 := rfl
private theorem pieces_31 (x c : Bytes) : Sequential.pieces x c 31 40 = slice x 9840 40 := rfl
private theorem pieces_32 (x c : Bytes) : Sequential.pieces x c 32 240 = slice x 9880 240 := rfl
private theorem pieces_33 (x c : Bytes) : Sequential.pieces x c 33 272 = slice x 10120 272 := rfl
private theorem pieces_34 (x c : Bytes) : Sequential.pieces x c 34 2560 = slice x 10392 2560 := rfl
private theorem pieces_35 (x c : Bytes) : Sequential.pieces x c 35 0 = [] := rfl
private theorem pieces_49 (x c : Bytes) : Sequential.pieces x c 49 80 = c := rfl

private theorem frameBytes_of_parts (r : ℕ) (tag : Bytes) (n : ℕ)
    (hsh : shape r = some (tag, n))
    (hp : Sequential.pieces xM frozenClaimsBytes r n = fixtureFramePayload r)
    (hcond : (r ≤ 27 → slice xM (recordOffset r) 5 = tag ++ le32 n) ∧
      (fixtureFramePayload r).length = n ∧
      (r ≠ 4 → if r = 33 then wordsOK ((fixtureFramePayload r).drop 32) 240 else wordsOK (fixtureFramePayload r) n)) :
    frameBytes xM frozenClaimsBytes r = some (fixtureFrame r) := by
  unfold frameBytes fixtureFrame; rw [hsh]; simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hp, ite_eq_left hcond]; simp only [List.append_assoc]

theorem frameBytes_xM {r : ℕ} (hr : r ∈ parseRowIds) :
    frameBytes xM frozenClaimsBytes r = some (fixtureFrame r) := by
  by_cases h27 : r ≤ 27
  · obtain ⟨tag, n, hsh, hhdr, hpay, hok⟩ := slice_xM_semRow_header_payload r h27
    exact frameBytes_of_parts r tag n hsh (by unfold Sequential.pieces; rw [ite_eq_left h27]; exact hpay)
      ⟨fun _ => hhdr, fixtureFramePayload_length r tag n hsh, fun hne => by rw [ite_eq_right (by omega)]; exact hok hne⟩
  · have hmem : r = 30 ∨ r = 31 ∨ r = 32 ∨ r = 33 ∨ r = 34 ∨ r = 35 ∨ r = 49 ∨ (50 ≤ r ∧ r ≤ 55) := by
      have hall : parseRowIds.all (fun x => decide (x ≤ 27 ∨ x = 30 ∨ x = 31 ∨ x = 32 ∨ x = 33 ∨ x = 34 ∨ x = 35 ∨ x = 49 ∨ (50 ≤ x ∧ x ≤ 55))) = true := by
        decide
      rcases of_decide_eq_true (List.all_eq_true.mp hall r hr) with hle | hrest
      · exact (h27 hle).elim
      · exact hrest
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h50, h55⟩
    · have hfp : fixtureFramePayload 30 = encoded 1800 (wordAt withdrawalOodAnswersNat) := by
        unfold fixtureFramePayload; simp only [show ¬(30 : ℕ) = 4 by decide, show ¬(30 : ℕ) = 16 by decide,
          show ¬(17 ≤ (30 : ℕ) ∧ 30 ≤ 26) by decide, show ¬(30 : ℕ) = 27 by decide, ↓reduceIte]
      exact frameBytes_of_parts 30 [] 1800 rfl (by rw [pieces_30, hfp]; exact slice_xM_row30)
        ⟨fun h => by omega, by rw [hfp]; exact encoded_length 1800 _,
         fun _ => by rw [ite_eq_right (by decide), hfp]; exact encoded_wordsOK (by decide) _⟩
    · have hfp : fixtureFramePayload 31 = encoded 40 (wordAt withdrawalG0Nat) := by
        unfold fixtureFramePayload; simp only [show ¬(31 : ℕ) = 4 by decide, show ¬(31 : ℕ) = 16 by decide,
          show ¬(17 ≤ (31 : ℕ) ∧ 31 ≤ 26) by decide, show ¬(31 : ℕ) = 27 by decide, show ¬(31 : ℕ) = 30 by decide, ↓reduceIte]
      exact frameBytes_of_parts 31 [] 40 rfl (by rw [pieces_31, hfp]; exact slice_xM_row31)
        ⟨fun h => by omega, by rw [hfp]; exact encoded_length 40 _,
         fun _ => by rw [ite_eq_right (by decide), hfp]; exact encoded_wordsOK (by decide) _⟩
    · have hfp : fixtureFramePayload 32 = encoded 240 (wordAt withdrawalFold1Nat) := by
        unfold fixtureFramePayload; simp only [show ¬(32 : ℕ) = 4 by decide, show ¬(32 : ℕ) = 16 by decide,
          show ¬(17 ≤ (32 : ℕ) ∧ 32 ≤ 26) by decide, show ¬(32 : ℕ) = 27 by decide, show ¬(32 : ℕ) = 30 by decide,
          show ¬(32 : ℕ) = 31 by decide, ↓reduceIte]
      exact frameBytes_of_parts 32 [] 240 rfl (by rw [pieces_32, hfp]; exact slice_xM_row32)
        ⟨fun h => by omega, by rw [hfp]; exact encoded_length 240 _,
         fun _ => by rw [ite_eq_right (by decide), hfp]; exact encoded_wordsOK (by decide) _⟩
    · have hfp : fixtureFramePayload 33 = octets (mkDigest withdrawalRoot2) ++ encoded 240 (wordAt withdrawalFold2Nat) := by
        unfold fixtureFramePayload; simp only [show ¬(33 : ℕ) = 4 by decide, show ¬(33 : ℕ) = 16 by decide,
          show ¬(17 ≤ (33 : ℕ) ∧ 33 ≤ 26) by decide, show ¬(33 : ℕ) = 27 by decide, show ¬(33 : ℕ) = 30 by decide,
          show ¬(33 : ℕ) = 31 by decide, show ¬(33 : ℕ) = 32 by decide, ↓reduceIte]
      exact frameBytes_of_parts 33 [] 272 rfl (by rw [pieces_33, hfp]; exact slice_xM_row33)
        ⟨fun h => by omega, by rw [hfp]; simp [octets_length', encoded_length],
         fun _ => by rw [ite_eq_left rfl, hfp, List.drop_left' (octets_length' _)]; exact encoded_wordsOK (by decide) _⟩
    · have hfp : fixtureFramePayload 34 = encoded 2560 (wordAt withdrawalFinalTableNat) := by
        unfold fixtureFramePayload; simp only [show ¬(34 : ℕ) = 4 by decide, show ¬(34 : ℕ) = 16 by decide,
          show ¬(17 ≤ (34 : ℕ) ∧ 34 ≤ 26) by decide, show ¬(34 : ℕ) = 27 by decide, show ¬(34 : ℕ) = 30 by decide,
          show ¬(34 : ℕ) = 31 by decide, show ¬(34 : ℕ) = 32 by decide, show ¬(34 : ℕ) = 33 by decide, ↓reduceIte]
      exact frameBytes_of_parts 34 [] 2560 rfl (by rw [pieces_34, hfp]; exact slice_xM_row34)
        ⟨fun h => by omega, by rw [hfp]; exact encoded_length 2560 _,
         fun _ => by rw [ite_eq_right (by decide), hfp]; exact encoded_wordsOK (by decide) _⟩
    · have hfp : fixtureFramePayload 35 = [] := by
        unfold fixtureFramePayload; simp only [show ¬(35 : ℕ) = 4 by decide, show ¬(35 : ℕ) = 16 by decide,
          show ¬(17 ≤ (35 : ℕ) ∧ 35 ≤ 26) by decide, show ¬(35 : ℕ) = 27 by decide, show ¬(35 : ℕ) = 30 by decide,
          show ¬(35 : ℕ) = 31 by decide, show ¬(35 : ℕ) = 32 by decide, show ¬(35 : ℕ) = 33 by decide,
          show ¬(35 : ℕ) = 34 by decide, show ¬(35 : ℕ) = 49 by decide, show ¬(50 ≤ (35 : ℕ) ∧ 35 ≤ 55) by decide, ↓reduceIte]
      exact frameBytes_of_parts 35 [] 0 rfl (by rw [pieces_35, hfp])
        ⟨fun h => by omega, by rw [hfp]; rfl, fun _ => by rw [ite_eq_right (by decide), hfp]; exact ⟨rfl, fun i hi => by omega⟩⟩
    · have hfp : fixtureFramePayload 49 = frozenClaimsBytes := by
        unfold fixtureFramePayload; simp only [show ¬(49 : ℕ) = 4 by decide, show ¬(49 : ℕ) = 16 by decide,
          show ¬(17 ≤ (49 : ℕ) ∧ 49 ≤ 26) by decide, show ¬(49 : ℕ) = 27 by decide, show ¬(49 : ℕ) = 30 by decide,
          show ¬(49 : ℕ) = 31 by decide, show ¬(49 : ℕ) = 32 by decide, show ¬(49 : ℕ) = 33 by decide,
          show ¬(49 : ℕ) = 34 by decide, ↓reduceIte]
      exact frameBytes_of_parts 49 [] 80 rfl (by rw [pieces_49, hfp])
        ⟨fun h => by omega, by rw [hfp]; exact frozenClaimsBytes_length,
         fun _ => by rw [ite_eq_right (by decide), hfp]; exact frozenClaimsBytes_wordsOK⟩
    · have hsh : shape r = some ([], 80) := by
        unfold shape; simp [show ¬(r ≤ 3 ∨ 5 ≤ r ∧ r ≤ 15) by omega, show r ≠ 4 by omega,
          show r ≠ 16 by omega, show ¬(17 ≤ r ∧ r ≤ 26) by omega, show r ≠ 27 by omega, h50, h55]
      have hfp : fixtureFramePayload r = segFinalRound ⟨r - 50, by omega⟩ := by
        unfold fixtureFramePayload segFinalRound
        simp [show r ≠ 4 by omega, show r ≠ 16 by omega, show ¬(17 ≤ r ∧ r ≤ 26) by omega,
          show r ≠ 27 by omega, show r ≠ 30 by omega, show r ≠ 31 by omega, show r ≠ 32 by omega,
          show r ≠ 33 by omega, show r ≠ 34 by omega, show r ≠ 49 by omega, h50, h55]
      have hp : Sequential.pieces xM frozenClaimsBytes r 80 = fixtureFramePayload r := by
        rw [hfp]; unfold Sequential.pieces; rw [ite_eq_right (by omega)]
        have hne : r ≠ 30 ∧ r ≠ 31 ∧ r ≠ 32 ∧ r ≠ 33 ∧ r ≠ 34 ∧ r ≠ 49 := by omega
        split <;> first | omega | (rw [ite_eq_left h50]; exact slice_xM_finalRound ⟨r - 50, by omega⟩)
      exact frameBytes_of_parts r [] 80 hsh hp
        ⟨fun h => by omega, by rw [hfp]; exact segFinalRound_length _,
         fun _ => by rw [ite_eq_right (by omega), hfp]; exact encoded_wordsOK (by decide) _⟩

private theorem lookup_tag2 (i : Fin 1263) (ht : specTag i.val = 2) :
    tM.lookup (octets (frozenDigest (specA i.val)) ++ [1]) = some (frozenDigest i.val) := by
  have h := mapTrace_lookup_eq i; unfold mappedKey at h; rwa [keyOfSpec_2 ht] at h

private theorem lookup_tag3 (i : Fin 1263) (ht : specTag i.val = 3) :
    tM.lookup (octets (frozenDigest (specA i.val)) ++ [1, (specB i.val).toUInt8]) = some (frozenDigest i.val) := by
  have h := mapTrace_lookup_eq i; unfold mappedKey at h; rwa [keyOfSpec_3 ht] at h

private theorem lookup_tag4 (i : Fin 1263) (ht : specTag i.val = 4) :
    tM.lookup (octets (frozenDigest (specA i.val)) ++ [1, (specB i.val).toUInt8, (specC i.val).toUInt8]) =
      some (frozenDigest i.val) := by
  have h := mapTrace_lookup_eq i; unfold mappedKey at h; rwa [keyOfSpec_4 ht] at h

private theorem lookup_tag5 (i : Fin 1263) (ht : specTag i.val = 5) :
    tM.lookup (octets (frozenDigest (specA i.val)) ++ [2]) = some (frozenDigest i.val) := by
  have h := mapTrace_lookup_eq i; unfold mappedKey at h; rwa [keyOfSpec_5 ht] at h

private theorem lookup_tag6 (i : Fin 1263) (ht : specTag i.val = 6) :
    tM.lookup (octets (frozenDigest (specA i.val)) ++ [2, 0, 0, 0]) = some (frozenDigest i.val) := by
  have h := mapTrace_lookup_eq i; unfold mappedKey at h; rwa [keyOfSpec_6 ht] at h

private theorem lookup_tag7 (i : Fin 1263) (ht : specTag i.val = 7) :
    tM.lookup (Exchange.reseed ++ octets (frozenDigest (specA i.val))) = some (frozenDigest i.val) := by
  have h := mapTrace_lookup_eq i; unfold mappedKey at h; rwa [keyOfSpec_7 ht] at h

private theorem option_guard_bind {P : Prop} {d : Decidable P} (hP : P) {α : Type} (f : Unit → Option α) :
    (@guard Option _ P d >>= f) = f () := by
  unfold guard; rw [ite_eq_left hP]; rfl

private theorem option_bind_some' {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem step_of_checkParseRow {st r st' : ℕ} (hr : r ∈ parseRowIds)
    (hchk : checkParseRow st r = some st') :
    step tM (script txRecorded) xM frozenClaimsBytes fixtureStops (frozenDigest st) r = some (frozenDigest st') := by
  unfold checkParseRow at hchk
  dsimp only at hchk
  by_cases hbad : !(decide (rowPosNat r < 190 ∧ specTag (rowPosNat r) = 1 ∧ specA (rowPosNat r) = st ∧ specB (rowPosNat r) = r))
  · rw [ite_eq_left hbad] at hchk; cases hchk
  · rw [ite_eq_right hbad] at hchk
    obtain ⟨hp190, htp, hAp, hBp⟩ := of_decide_eq_true (by simpa using hbad)
    obtain ⟨hpos, _, _⟩ := script_row hr
    have hp_fin : (⟨rowPosNat r % 1263, Nat.mod_lt _ (by decide)⟩ : Fin 1263) = ⟨rowPosNat r, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hkey : octets (frozenDigest st) ++ fixtureFrame r = mappedKey ⟨rowPosNat r, by omega⟩ := by
      unfold mappedKey; rw [keyOfSpec_1 htp, hAp, hBp]
    unfold Sequential.step; rw [frameBytes_xM hr]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hpos, hp_fin, input_tM, hkey]
    have hguard_eq : (guard (mappedKey ⟨rowPosNat r, by omega⟩ = mappedKey ⟨rowPosNat r, by omega⟩) : Option Unit) = some () := by
      simp [guard]
    rw [hguard_eq]; simp only [Option.bind_some]
    rw [mapTrace_lookup_eq]; simp only [Option.bind_some]
    by_cases hr34 : r = 34
    · rw [ite_eq_left hr34] at hchk
      split_ifs at hchk with h34ok
      simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨ha3, h1t, h1A, h2t, h2A, h3t, h3A, h4t, h4A, h5t, h5A, h6t, h6A, _⟩ := of_decide_eq_true h34ok
      unfold squeezeRow; rw [ite_eq_left hr34]; unfold fixtureStops; dsimp only
      change scanBlocks tM 3 (frozenDigest (rowPosNat r)) = _
      have hl1 := lookup_tag2 ⟨rowPosNat r + 1, by omega⟩ h1t; rw [h1A] at hl1
      have hl2 := lookup_tag5 ⟨rowPosNat r + 2, by omega⟩ h2t; rw [h2A] at hl2
      have hl3 := lookup_tag2 ⟨rowPosNat r + 3, by omega⟩ h3t; rw [h3A] at hl3
      have hl4 := lookup_tag5 ⟨rowPosNat r + 4, by omega⟩ h4t; rw [h4A] at hl4
      have hl5 := lookup_tag2 ⟨rowPosNat r + 5, by omega⟩ h5t; rw [h5A] at hl5
      have hl6 := lookup_tag5 ⟨rowPosNat r + 6, by omega⟩ h6t; rw [h6A] at hl6
      have hg1 : presentHash tM (frozenDigest (rowPosNat r)) [1] = true := by unfold presentHash; rw [hl1]; rfl
      have hg3 : presentHash tM (frozenDigest (rowPosNat r + 2)) [1] = true := by unfold presentHash; rw [hl3]; rfl
      have hg5 : presentHash tM (frozenDigest (rowPosNat r + 4)) [1] = true := by unfold presentHash; rw [hl5]; rfl
      have hsc0 : scanBlocks tM 0 (frozenDigest (rowPosNat r + 6)) = some (frozenDigest (rowPosNat r + 6)) := rfl
      have hsc1 : scanBlocks tM 1 (frozenDigest (rowPosNat r + 4)) = some (frozenDigest (rowPosNat r + 6)) := by
        unfold scanBlocks
        refine (option_guard_bind hg5 _).trans ?_
        change (advance tM (frozenDigest (rowPosNat r + 4)) [2] >>= fun d => scanBlocks tM 0 d) = _
        rw [show advance tM (frozenDigest (rowPosNat r + 4)) [2] = some (frozenDigest (rowPosNat r + 6)) from hl6, option_bind_some', hsc0]
      have hsc2 : scanBlocks tM 2 (frozenDigest (rowPosNat r + 2)) = some (frozenDigest (rowPosNat r + 6)) := by
        unfold scanBlocks
        refine (option_guard_bind hg3 _).trans ?_
        change (advance tM (frozenDigest (rowPosNat r + 2)) [2] >>= fun d => scanBlocks tM 1 d) = _
        rw [show advance tM (frozenDigest (rowPosNat r + 2)) [2] = some (frozenDigest (rowPosNat r + 4)) from hl4, option_bind_some', hsc1]
      unfold scanBlocks
      refine (option_guard_bind hg1 _).trans ?_
      change (advance tM (frozenDigest (rowPosNat r)) [2] >>= fun d => scanBlocks tM 2 d) = _
      rw [show advance tM (frozenDigest (rowPosNat r)) [2] = some (frozenDigest (rowPosNat r + 2)) from hl2, option_bind_some', hsc2]
    · rw [ite_eq_right hr34] at hchk
      by_cases hr27 : r = 27
      · rw [ite_eq_left hr27] at hchk
        split_ifs at hchk with h27ok
        simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hres, h1t, h1A, h1B, h1C, h2t, h2A, h2B, h2C, h3t, h3A, h3B, h3C, hat, haA, hrt, hrA, _⟩ :=
          of_decide_eq_true h27ok
        unfold squeezeRow; rw [ite_eq_right hr34, ite_eq_left hr27]
        have hgd : ∀ i : Fin 3, ∀ n ≤ (fixtureStops.outside i).val,
            presentHash tM (frozenDigest (rowPosNat r)) [1, i.val.toUInt8, n.toUInt8] = true := by
          intro i n hn
          have hn0 : n = 0 := by change n ≤ 0 at hn; omega
          subst hn0; unfold presentHash
          fin_cases i
          · have h := lookup_tag4 ⟨rowPosNat r + 1, by omega⟩ h1t; rw [h1A, h1B, h1C] at h; rw [h]; rfl
          · have h := lookup_tag4 ⟨rowPosNat r + 2, by omega⟩ h2t; rw [h2A, h2B, h2C] at h; rw [h]; rfl
          · have h := lookup_tag4 ⟨rowPosNat r + 3, by omega⟩ h3t; rw [h3A, h3B, h3C] at h; rw [h]; rfl
        have hadv : advance tM (frozenDigest (rowPosNat r))
            (2 :: List.ofFn (fun i => (fixtureStops.outside i).val.toUInt8)) = some (frozenDigest (rowPosNat r + 4)) := by
          have h := lookup_tag6 ⟨rowPosNat r + 4, by omega⟩ hat; rw [haA] at h; exact h
        have hreseed := lookup_tag7 ⟨rowPosNat r + 5, by omega⟩ hrt; rw [hrA] at hreseed
        refine (option_guard_bind hgd _).trans ?_
        rw [hadv, option_bind_some', hreseed]
      · rw [ite_eq_right hr27] at hchk
        by_cases hr30 : r = 30
        · subst hr30
          rw [ite_eq_left rfl] at hchk
          split_ifs at hchk with h30ok
          simp only [Option.some.injEq] at hchk; subst hchk
          simp only [Bool.and_eq_true] at h30ok
          obtain ⟨h30a, hall29⟩ := h30ok
          obtain ⟨hadvLt, hadvT, hadvA⟩ := of_decide_eq_true h30a
          simp only [squeezeRow, hr34, hr27, ↓reduceIte]
          have hgd : ∀ i : Fin 29, ∀ j : Fin 2,
              presentHash tM (frozenDigest (rowPosNat 30)) [1, (i.val + 1).toUInt8, j.val.toUInt8] = true := by
            intro i j
            have hi := of_decide_eq_true (List.all_eq_true.mp hall29 i.val (List.mem_range.mpr i.isLt))
            unfold presentHash
            fin_cases j
            · have h := lookup_tag4 ⟨rowPosNat 30 + 1 + 2 * i.val, by omega⟩ hi.1
              rw [hi.2.1, hi.2.2.1, hi.2.2.2.1] at h; rw [h]; rfl
            · have h := lookup_tag4 ⟨rowPosNat 30 + 2 + 2 * i.val, by omega⟩ hi.2.2.2.2.1
              rw [hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2] at h; rw [h]; rfl
          have hadv : advance tM (frozenDigest (rowPosNat 30)) [2] = some (frozenDigest (rowOutNat 30)) := by
            have h := lookup_tag5 ⟨rowOutNat 30, by omega⟩ hadvT; rw [hadvA] at h; exact h
          rw [option_guard_bind hgd]
          exact hadv
        · rw [ite_eq_right hr30] at hchk
          by_cases hr32 : r = 32 ∨ r = 33
          · rw [ite_eq_left hr32] at hchk
            split_ifs at hchk with h32ok
            simp only [Option.some.injEq] at hchk; subst hchk
            obtain ⟨hadvLt, hadvT, hadvA, h1t, h1A, h1B, h2t, h2A, h2B⟩ := of_decide_eq_true h32ok
            simp only [squeezeRow, hr34, hr27, hr30, hr32, ↓reduceIte]
            have hgd : ∀ j : Fin 2, presentHash tM (frozenDigest (rowPosNat r)) [1, j.val.toUInt8] = true := by
              intro j; unfold presentHash
              fin_cases j
              · have h := lookup_tag3 ⟨rowPosNat r + 1, by omega⟩ h1t; rw [h1A, h1B] at h; rw [h]; rfl
              · have h := lookup_tag3 ⟨rowPosNat r + 2, by omega⟩ h2t; rw [h2A, h2B] at h; rw [h]; rfl
            have hadv : advance tM (frozenDigest (rowPosNat r)) [2] = some (frozenDigest (rowOutNat r)) := by
              have h := lookup_tag5 ⟨rowOutNat r, by omega⟩ hadvT; rw [hadvA] at h; exact h
            exact (option_guard_bind hgd _).trans hadv
          · rw [ite_eq_right hr32] at hchk
            split_ifs at hchk with hother
            simp only [Option.some.injEq] at hchk; subst hchk
            obtain ⟨hadvLt, hadvT, hadvA, h1t, h1A⟩ := of_decide_eq_true hother
            simp only [squeezeRow, hr34, hr27, hr30, hr32, ↓reduceIte]
            have hgd : presentHash tM (frozenDigest (rowPosNat r)) [1] = true := by
              unfold presentHash; have h := lookup_tag2 ⟨rowPosNat r + 1, by omega⟩ h1t; rw [h1A] at h; rw [h]; rfl
            have hadv : advance tM (frozenDigest (rowPosNat r)) [2] = some (frozenDigest (rowOutNat r)) := by
              have h := lookup_tag5 ⟨rowOutNat r, by omega⟩ hadvT; rw [hadvA] at h; exact h
            exact (option_guard_bind hgd _).trans hadv

private theorem foldlM_rows_sound : ∀ (rs : List ℕ) (st st' : ℕ),
    (∀ r ∈ rs, r ∈ parseRowIds) →
    rs.foldlM checkParseRow st = some st' →
    rs.foldlM (step tM (script txRecorded) xM frozenClaimsBytes fixtureStops) (frozenDigest st) =
      some (frozenDigest st')
  | [], st, st', _, h => by
    simp only [List.foldlM_nil] at h ⊢
    change some st = some st' at h
    injection h with h; subst h; rfl
  | r :: rs, st, st', hmem, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨mid, h1, h2⟩ := h
    exact ⟨frozenDigest mid, step_of_checkParseRow (hmem r List.mem_cons_self) h1,
      foldlM_rows_sound rs mid st' (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) h2⟩

theorem fixture_parseProof_some :
    parseProof tM (script txRecorded) xM frozenClaimsBytes fixtureStops (publicBytes fixturePay fixtureEnv) =
      some (frozenDigest 189) := by
  unfold parseProof
  rw [fixture_publicBytes_eq, slice_xM_root0]
  have hg1 : fixturePubBytes.length = 2037 ∧ format xM := ⟨fixturePubBytes_length, format_swapMagic_proofBytes37⟩
  have hkey0 : header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0) = mappedKey ⟨0, by decide⟩ := by
    unfold mappedKey; rw [keyOfSpec_0 (by decide : specTag 0 = 0)]; rfl
  have hg2 : input tM (script txRecorded .copy 0).pos = header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0) := by
    rw [script_copy0.1, input_tM, hkey0]
  have hinit : tM.lookup (header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0)) = some (frozenDigest 0) := by
    rw [hkey0]; exact mapTrace_lookup_eq ⟨0, by decide⟩
  have hbind_some : ∀ (a : Digest) (f : Digest → Option Digest), (some a >>= f) = f a := fun _ _ => rfl
  rw [option_guard_bind hg1, option_guard_bind hg2, hinit, hbind_some]
  have hrows : Sequential.rows = parseRowIds := rfl
  rw [hrows]
  exact foldlM_rows_sound parseRowIds 0 189 (fun _ h => h) parseRows_ok

/-! ### 4. `fixture_stopsMinimal`, `fixture_success`, `fixtureAttempt`, and `fixtureOrd` -/

private theorem reduce_basisF_not_excluded (d : Digest) (hge : pNat ≤ d.val % pNat ^ 5) :
    RO.reduce bF d ∉ Record.excluded := by
  intro hmem
  rw [Record.excluded, Finset.mem_image] at hmem
  obtain ⟨m₀, _, hm⟩ := hmem
  rw [reduce_basis] at hm
  have hm_coords : Payload.quinticBasis (algebraMap M F m₀) = fun i : Fin 5 => if i = 0 then m₀ else 0 := by
    apply Payload.quinticBasis.symm.injective
    rw [Equiv.symm_apply_apply]
    unfold Payload.quinticBasis Payload.basis
    simp only [Equiv.symm_trans_apply, LinearEquiv.toEquiv_symm]
    change algebraMap M F m₀ = (AdjoinRoot.powerBasis quintic_irreducible.ne_zero).basis.equivFun.symm _
    rw [Module.Basis.equivFun_symm_apply]
    have h0lt : 0 < (AdjoinRoot.powerBasis quintic_irreducible.ne_zero).dim := by
      rw [AdjoinRoot.powerBasis_dim, degree_f]; decide
    have h0eq : (finCongr ((AdjoinRoot.powerBasis_dim quintic_irreducible.ne_zero).trans degree_f)) ⟨0, h0lt⟩ = 0 :=
      Fin.ext rfl
    rw [Finset.sum_eq_single (⟨0, h0lt⟩ : Fin _)]
    · simp only [Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm, Function.comp_apply,
        Equiv.refl_apply, Equiv.symm_symm, h0eq, ↓reduceIte, PowerBasis.coe_basis, pow_zero,
        Algebra.smul_def, mul_one]
    · intro i _ hi
      have hne : (finCongr ((AdjoinRoot.powerBasis_dim quintic_irreducible.ne_zero).trans degree_f)) i ≠ 0 := by
        intro h; apply hi; apply Fin.ext; simpa using congrArg Fin.val h
      simp only [Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm, Function.comp_apply,
        Equiv.refl_apply, Equiv.symm_symm, hne, ↓reduceIte, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsym := congrArg (fun x => (sampleBasis.symm x).val) hm
  rw [RO.reduce, Equiv.symm_apply_apply] at hsym
  have hfin_val : ∀ x : M, ((ZMod.finEquiv p).symm x).val = x.val := fun _ => rfl
  have hval_rhs : (sampleBasis.symm (algebraMap M F m₀)).val < p := by
    unfold sampleBasis
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.piCongrRight_apply, hm_coords,
      finFunctionFinEquiv_apply]
    have hsum : (∑ i : Fin 5, ((ZMod.finEquiv p).symm (if i = 0 then m₀ else 0)).val * p ^ i.val) = m₀.val := by
      rw [Fin.sum_univ_five]
      simp [hfin_val]
    change (∑ i : Fin 5, ((ZMod.finEquiv p).symm (if i = 0 then m₀ else 0)).val * p ^ i.val) < p
    rw [hsum]; exact m₀.isLt
  have hp : pNat = p := by unfold pNat p; decide
  rw [hp] at hge
  have hval_lhs : (⟨d.val % p ^ 5, Nat.mod_lt _ (by unfold p; decide)⟩ : Fin (p ^ 5)).val = d.val % p ^ 5 := rfl
  rw [hval_lhs] at hsym
  omega

private theorem absorbed_row (r : ℕ) (hr : r ∈ parseRowIds) :
    absorbed tM (script txRecorded) r = frozenDigest (rowPosNat r) := by
  unfold absorbed absorbPos
  obtain ⟨hpos, _, hlt⟩ := script_row hr
  change output tM (script txRecorded (stageOf r).1 (stageOf r).2).pos = _
  rw [hpos, output_tM]
  change frozenDigest (rowPosNat r % 1263) = frozenDigest (rowPosNat r)
  rw [Nat.mod_eq_of_lt hlt]

private theorem truncated_eq_withdrawal_blocks :
    OnlineProof.truncated tM (absorbed tM (script txRecorded) 34) fixtureStops.scan =
      fixtureScanBlocks := by
  have habs : absorbed tM (script txRecorded) 34 = frozenDigest 159 := by
    rw [absorbed_row 34 (by decide), scan_blocks_match.1]
  have hs0 : scanState tM (frozenDigest 159) 0 = frozenDigest 159 := rfl
  have hs1 : scanState tM (frozenDigest 159) 1 = frozenDigest 161 := by
    unfold scanState advance
    have h := lookup_tag5 ⟨161, by decide⟩ (by decide)
    change tM.lookup (octets (frozenDigest 159) ++ [2]) = some (frozenDigest 161) at h
    rw [hs0, h]; rfl
  have hs2 : scanState tM (frozenDigest 159) 2 = frozenDigest 163 := by
    unfold scanState advance
    have h := lookup_tag5 ⟨163, by decide⟩ (by decide)
    change tM.lookup (octets (frozenDigest 161) ++ [2]) = some (frozenDigest 163) at h
    rw [hs1, h]; rfl
  funext j
  unfold OnlineProof.truncated fixtureStops; dsimp only
  fin_cases j
  · rw [ite_eq_left (by decide), habs]; unfold scanWord; rw [hs0]
    have h := lookup_tag2 ⟨160, by decide⟩ (by decide)
    change tM.lookup (octets (frozenDigest 159) ++ [1]) = some (frozenDigest 160) at h
    rw [h]; apply congrArg some; apply Fin.ext; rw [frozenDigest_val ⟨160, by decide⟩]; exact scan_blocks_match.2.1
  · rw [ite_eq_left (by decide), habs]; unfold scanWord; rw [hs1]
    have h := lookup_tag2 ⟨162, by decide⟩ (by decide)
    change tM.lookup (octets (frozenDigest 161) ++ [1]) = some (frozenDigest 162) at h
    rw [h]; apply congrArg some; apply Fin.ext; rw [frozenDigest_val ⟨162, by decide⟩]; exact scan_blocks_match.2.2.1
  · rw [ite_eq_left (by decide), habs]; unfold scanWord; rw [hs2]
    have h := lookup_tag2 ⟨164, by decide⟩ (by decide)
    change tM.lookup (octets (frozenDigest 163) ++ [1]) = some (frozenDigest 164) at h
    rw [h]; apply congrArg some; apply Fin.ext; rw [frozenDigest_val ⟨164, by decide⟩]; exact scan_blocks_match.2.2.2
  · rw [ite_eq_right (by decide)]; rfl
  · rw [ite_eq_right (by decide)]; rfl
  · rw [ite_eq_right (by decide)]; rfl
  · rw [ite_eq_right (by decide)]; rfl
  · rw [ite_eq_right (by decide)]; rfl

private theorem le_of_div_mod_ne_zero {a b : ℕ} (h : (a / b) % b ≠ 0) : b ≤ a := by
  by_contra hlt
  have h0 : a / b = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
  rw [h0, Nat.zero_mod] at h; exact h rfl

private theorem partial_scan_stop_21 (n : ℕ) (stream : Fin n → Option Line₁)
    (acc : Finset Line₁) (hcard : acc.card = 21) :
    Partial.scan n stream acc = some acc := by
  cases n with
  | zero => rfl
  | succ n => simp only [Partial.scan, hcard, ↓reduceIte]

private theorem partial_scan_extend_21 {n m : ℕ} (hnm : n ≤ m)
    (f : Fin n → Option Line₁) (g : Fin m → Option Line₁)
    (hagree : ∀ i : Fin n, g ⟨i.val, by omega⟩ = f i)
    (acc : Finset Line₁) (S : Finset Line₁)
    (hscan : Partial.scan n f acc = some S) (hcard : S.card = 21) :
    Partial.scan m g acc = some S := by
  induction n generalizing m acc with
  | zero =>
    simp only [Partial.scan, Option.some.injEq] at hscan
    subst hscan
    exact partial_scan_stop_21 m g acc hcard
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m' =>
      unfold Partial.scan at hscan ⊢
      by_cases h21 : acc.card = 21
      · rw [ite_eq_left h21] at hscan ⊢; exact hscan
      · rw [ite_eq_right h21] at hscan ⊢
        have h0 : g 0 = f 0 := hagree 0
        rw [h0]
        cases hf0 : f 0 with
        | none => simp [hf0] at hscan
        | some a =>
          simp only [hf0, Option.bind_eq_bind, Option.bind_some] at hscan ⊢
          exact ih (by omega) (Fin.tail f) (Fin.tail g) (fun i => hagree i.succ) _ hscan

private theorem fixtureScan_sample_21 :
    Partial.scan 21 (fun i : Fin 21 => Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩) ∅ =
      some fixtureIndices.toFinset ∧
    fixtureIndices.toFinset.card = 21 := by
  have hnd : fixtureIndices.Nodup := by
    have : fixtureResidues.Nodup := by unfold fixtureResidues; decide
    exact this.map Exchange.line.symm.injective
  have hlen : fixtureIndices.length = 21 := by
    unfold fixtureIndices fixtureResidues; decide
  have hcard_idx : fixtureIndices.toFinset.card = 21 := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have hread21 : ∀ i : Fin 21,
      Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩ =
        some (fixtureIndices[i.val]'(by rw [hlen]; exact i.isLt)) := by
    intro i
    rw [fixtureScan_unpack_blocks]
    fin_cases i <;>
      (simp only [fixtureScanRaw, Option.bind_some, fixtureIndices, List.getElem_map,
        fixtureResidues, List.getElem_cons_zero, List.getElem_cons_succ];
       apply congrArg some; apply congrArg Exchange.line.symm; apply Fin.ext; decide)
  have hread : ∀ (k : ℕ) (stream : Fin k → Option Line₁) (acc : Finset Line₁) (xs : List Line₁)
      (hxl : xs.length = k), xs.Nodup → (∀ x ∈ xs, x ∉ acc) → acc.card + k ≤ 21 →
      (∀ i : Fin k, stream i = some (xs[i.val]'(by rw [hxl]; exact i.isLt))) →
      Partial.scan k stream acc = some (acc ∪ xs.toFinset) := by
    intro k; induction k with
    | zero =>
      intro stream acc xs hxl _ _ _ _
      cases xs with | nil => simp [Partial.scan] | cons _ _ => simp at hxl
    | succ k ih =>
      intro stream acc xs hxl hxnd hdisj hcard hst
      cases xs with
      | nil => simp at hxl
      | cons a xs =>
        have hlt21 : acc.card ≠ 21 := by omega
        have h0 : stream 0 = some a := by simpa using hst ⟨0, Nat.zero_lt_succ k⟩
        rw [Partial.scan, ite_eq_right hlt21, h0]
        simp only [Option.bind_eq_bind, Option.bind_some]
        have ha_not : a ∉ acc := hdisj a List.mem_cons_self
        have hcard' : (insert a acc).card + k ≤ 21 := by
          rw [Finset.card_insert_of_notMem ha_not]; omega
        have hdisj' : ∀ x ∈ xs, x ∉ insert a acc := by
          intro x hx hmem
          rcases Finset.mem_insert.mp hmem with rfl | hacc
          · exact (List.nodup_cons.mp hxnd).1 hx
          · exact hdisj x (List.mem_cons_of_mem _ hx) hacc
        have hrec := ih (Fin.tail stream) (insert a acc) xs (by simpa using hxl)
          (List.nodup_cons.mp hxnd).2 hdisj' hcard' (fun i => hst i.succ)
        have hstep : Partial.scan k (Fin.tail stream) (insert a acc) = some (insert a acc ∪ xs.toFinset) := by
          convert hrec using 2
        have heq : insert a acc ∪ xs.toFinset = acc ∪ (a :: xs).toFinset := by
          ext x
          rw [Finset.mem_union, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
            List.mem_toFinset, List.mem_cons]
          exact ⟨fun h => h.elim (fun h1 => h1.elim (fun ha => Or.inr (Or.inl ha)) Or.inl) (fun hx => Or.inr (Or.inr hx)),
                 fun h => h.elim (fun ha => Or.inl (Or.inr ha)) (fun h2 => h2.elim (fun ha => Or.inl (Or.inl ha)) Or.inr)⟩
        have hins : @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun x y => Classical.propDecidable (x = y)) a acc =
            @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun x y => instDecidableEqProd x y) a acc :=
          congrArg (fun (inst : DecidableEq Line₁) => @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ inst) a acc)
            (Subsingleton.elim _ _)
        exact (congrArg (Partial.scan k (Fin.tail stream)) hins).trans (hstep.trans (congrArg some heq))
  have h21_idx : Partial.scan 21 (fun i : Fin 21 => Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩) ∅ =
      some fixtureIndices.toFinset := by
    have h := hread 21 _ ∅ fixtureIndices hlen hnd (by simp) (by simp) hread21
    rwa [Finset.empty_union] at h
  exact ⟨h21_idx, hcard_idx⟩

private theorem fixtureScan_sample_64 :
    Partial.scan 64 (Partial.unpack fixtureScanBlocks) ∅ = some fixtureIndices.toFinset ∧
    fixtureIndices.toFinset.card = 21 :=
  ⟨partial_scan_extend_21 (by decide : 21 ≤ 64) _ _ (fun _ => rfl) ∅ fixtureIndices.toFinset
      fixtureScan_sample_21.1 fixtureScan_sample_21.2,
    fixtureScan_sample_21.2⟩

theorem fixture_stopsMinimal : StopsMinimal bF tM (script txRecorded) fixtureStops where
  valid := by
    refine ⟨?_, ?_⟩
    · intro k j hle
      have hj0 : j = 0 := by apply Fin.ext; unfold fixtureStops at hle; exact Nat.eq_zero_of_le_zero hle
      subst hj0
      have habs : absorbed tM (script txRecorded) 27 = frozenDigest 82 := by
        rw [absorbed_row 27 (by decide)]; rfl
      rw [habs]; unfold retryWord
      fin_cases k
      · have h := lookup_tag4 ⟨83, by decide⟩ (by decide)
        change tM.lookup (octets (frozenDigest 82) ++ [1, (0 : ℕ).toUInt8, (0 : ℕ).toUInt8]) = some (frozenDigest 83) at h
        refine ⟨frozenDigest 83, h, ?_⟩
        have hnot := reduce_basisF_not_excluded (frozenDigest 83) (by
          rw [frozenDigest_val ⟨83, by decide⟩]; exact le_of_div_mod_ne_zero ood_draws_nonconst.1)
        simp [hnot]; rfl
      · have h := lookup_tag4 ⟨84, by decide⟩ (by decide)
        change tM.lookup (octets (frozenDigest 82) ++ [1, (1 : ℕ).toUInt8, (0 : ℕ).toUInt8]) = some (frozenDigest 84) at h
        refine ⟨frozenDigest 84, h, ?_⟩
        have hnot := reduce_basisF_not_excluded (frozenDigest 84) (by
          rw [frozenDigest_val ⟨84, by decide⟩]; exact le_of_div_mod_ne_zero ood_draws_nonconst.2.1)
        simp [hnot]; rfl
      · have h := lookup_tag4 ⟨85, by decide⟩ (by decide)
        change tM.lookup (octets (frozenDigest 82) ++ [1, (2 : ℕ).toUInt8, (0 : ℕ).toUInt8]) = some (frozenDigest 85) at h
        refine ⟨frozenDigest 85, h, ?_⟩
        have hnot := reduce_basisF_not_excluded (frozenDigest 85) (by
          rw [frozenDigest_val ⟨85, by decide⟩]; exact le_of_div_mod_ne_zero ood_draws_nonconst.2.2)
        simp [hnot]; rfl
    · rw [truncated_eq_withdrawal_blocks]
      obtain ⟨hfull, hcard⟩ := fixtureScan_sample_64
      obtain ⟨q, hq⟩ := sample_mem hcard
      exact ⟨q, hq ▸ hfull⟩
  scanBefore := by
    intro j hlt
    rw [truncated_eq_withdrawal_blocks]
    have hj : j.val = 0 ∨ j.val = 1 := by unfold fixtureStops at hlt; change j.val < 2 at hlt; omega
    rcases hj with h0 | h1
    · have hj0 : j = 0 := Fin.ext h0; subst hj0
      convert fixture_stopsMinimal_scan.2.1 using 2
    · have hj1 : j = 1 := Fin.ext h1; subst hj1
      convert fixture_stopsMinimal_scan.2.2.1 using 2
  scanAt := by
    intro _
    rw [truncated_eq_withdrawal_blocks]
    exact ⟨fixtureIndices.toFinset,
      partial_scan_extend_21 (by decide : 21 ≤ 8 * fixtureStops.scan.val + 7)
        (fun i : Fin 21 => Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩)
        (fun i : Fin (8 * fixtureStops.scan.val + 7) => Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩)
        (fun _ => rfl) ∅ fixtureIndices.toFinset
        fixtureScan_sample_21.1 fixtureScan_sample_21.2,
      fixtureScan_sample_21.2⟩

theorem fixture_success :
    ∀ i, (Online.readCoins bF v2Geometry pack₀ tM txRecorded i).isSome :=
  reservations_read frozenTrace_ordered frozenTrace_uncontested fixture_parseProof_some
    fixture_stopsMinimal.valid v2Geometry pack₀

def fixtureLeaves : Leaves Bytes where
  first i := match realLocsList.idxOf? (Exchange.line i).val with
    | some k => openingLeaf0 k | none => []
  second i := match realLocsList.idxOf? (Exchange.line i).val with
    | some k => openingLeaf1 k | none => []
  folded f := match realFoldedLocsList.idxOf? f.val with
    | some k => openingLeaf2 k | none => []

def fixtureAttempt : Attempt v2Geometry 1263 :=
  Online.attempt bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves

def fixtureOrd : Fin 21 ≃ ↥(fixtureAttempt.w .queries : Sample).val :=
  OnlineV2.ordOf tM txRecorded (fixtureAttempt.w .queries)

theorem fixture_queries_val :
    (fixtureAttempt.w .queries : Sample).val = fixtureIndices.toFinset := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hq := hexec.groups .queries (by decide) (by decide)
  have hprobe : ∀ j : Fin 8, j.val ≤ 2 →
      probe bF tM (script txRecorded .queries 0).pos .queries (0 : Fin 1) j =
      fixtureScanBlocks j := by
    intro j hj
    rw [scan_slots frozenTrace_ordered frozenTrace_uncontested fixture_parseProof_some j hj]
    have htr := congrFun truncated_eq_withdrawal_blocks j
    unfold OnlineProof.truncated fixtureStops at htr
    rwa [ite_eq_left (show j ≤ (2 : Fin 8) from hj)] at htr
  have hscan := extend_scan (a := Partial.unpack fixtureScanBlocks)
    (b := Partial.unpack (probe bF tM (script txRecorded .queries 0).pos .queries (0 : Fin 1)))
    (fun i y hy => by
      unfold Partial.unpack at hy ⊢
      generalize (finProdFinEquiv (m := 8) (n := 8)).symm i = a at hy ⊢
      rcases a with ⟨a1, a2⟩
      dsimp only at hy ⊢
      by_cases ha : a1.val ≤ 2
      · rw [hprobe a1 ha]; exact hy
      · have hnone : fixtureScanBlocks a1 = none := by
          fin_cases a1 <;> dsimp only at ha ⊢ <;> first | omega | rfl
        rw [hnone] at hy; cases hy)
    fixtureScan_sample_64.1
  exact Option.some.inj (hq.symm.trans hscan)

theorem fixture_ord_eq (k : Fin 21) :
    (fixtureOrd k).val = fixtureIndices[k.val]'(by rw [fixtureIndices, List.length_map]; exact k.isLt) := by
  have hprobe : ∀ j : Fin 8, j.val ≤ 2 →
      probe bF tM (script txRecorded .queries 0).pos .queries (0 : Fin 1) j =
      fixtureScanBlocks j := by
    intro j hj
    rw [scan_slots frozenTrace_ordered frozenTrace_uncontested fixture_parseProof_some j hj]
    have htr := congrFun truncated_eq_withdrawal_blocks j
    unfold OnlineProof.truncated fixtureStops at htr
    rwa [ite_eq_left (show j ≤ (2 : Fin 8) from hj)] at htr
  have hscan : scanOrderProbe (probe bF tM (script txRecorded .queries 0).pos .queries (0 : Fin 1)) =
      some fixtureIndices := by
    apply scanList_extend 64 (Partial.unpack fixtureScanBlocks) _ [] fixtureIndices _ fixture_stopsMinimal_scan.1
    intro i y hy
    unfold Partial.unpack at hy ⊢
    generalize (finProdFinEquiv (m := 8) (n := 8)).symm i = a at hy ⊢
    rcases a with ⟨a1, a2⟩
    dsimp only at hy ⊢
    by_cases ha : a1.val ≤ 2
    · rw [hprobe a1 ha]; exact hy
    · have hnone : fixtureScanBlocks a1 = none := by
        fin_cases a1 <;> dsimp only at ha ⊢ <;> first | omega | rfl
      rw [hnone] at hy; cases hy
  exact scanOrderOrDefault_eq_list _ _ fixtureIndices hscan fixture_queries_val.symm k

theorem fixture_ord_line_val (k : Fin 21) :
    (Exchange.line (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k)).val = realLocsList.getD k.val 0 := by
  unfold indexOrd; rw [fixture_ord_eq k]
  have hres : ∀ j : Fin 21, (Exchange.line (fixtureIndices[j.val]'(by rw [fixtureIndices, List.length_map]; exact j.isLt))).val =
      realLocsList.getD j.val 0 := by
    intro j
    simp only [fixtureIndices, List.getElem_map, Equiv.apply_symm_apply]
    fin_cases j <;> decide
  exact hres k

/-! ### 5. `NodesOrd` on `frozenTrace` (`c1Layers`, `c2Layers`, `vLayers`) -/

def c1Layers : Layers := fun n i => nodeRefDigest (layerRef0 n i)
def c2Layers : Layers := fun n i => nodeRefDigest (layerRef1 n i)
def vLayers : Layers := fun n i => nodeRefDigest (layerRef2 n i)

private theorem openingsAt_xM (k : Fin 21) :
    openingsAt xM k = (openingLeaf0 k.val, openingLeaf1 k.val, openingLeaf2 k.val) := by
  have hseg := slice_xM_opening k
  have hsub : ∀ off len, off + len ≤ 928 →
      slice xM (12952 + 928 * k.val + off) len = slice (segOpening k) off len := by
    intro off len hle
    have h1 : slice xM (12952 + 928 * k.val + off) len =
        slice (slice xM (12952 + 928 * k.val) 928) off len := by
      unfold slice
      rw [List.drop_take, List.drop_drop, List.take_take, show min len (928 - off) = len by omega]
    rw [h1, hseg]
  have h0 := hsub 0 512 (by decide); rw [Nat.add_zero] at h0
  have h1 := hsub 512 160 (by decide)
  have h2 := hsub 672 32 (by decide)
  have h3 := hsub 704 32 (by decide)
  have h4 := hsub 736 160 (by decide)
  have h5 := hsub 896 32 (by decide)
  unfold openingsAt; dsimp only
  rw [h0, h1, h2, h3, h4, h5]
  let b0 := encoded 512 (wordAt (withdrawalOpenBaseNat.getD k.val 0))
  let b1 := encoded 160 (fun j => wordAt (withdrawalOpenBaseNat.getD k.val 0) (128 + j))
  let s0 := octets (mkDigest (withdrawalOpenSalt0.getD k.val 0))
  let s1 := octets (mkDigest (withdrawalOpenSalt1.getD k.val 0))
  let f2 := encoded 160 (wordAt (withdrawalOpenFoldNat.getD k.val 0))
  let s2 := octets (mkDigest (withdrawalOpenSalt2.getD k.val 0))
  have hb0 : b0.length = 512 := encoded_length 512 _
  have hb1 : b1.length = 160 := encoded_length 160 _
  have hs0l : s0.length = 32 := octets_length' _
  have hs1l : s1.length = 32 := octets_length' _
  have hf2l : f2.length = 160 := encoded_length 160 _
  have hs2l : s2.length = 32 := octets_length' _
  have hb_split : encoded 672 (wordAt (withdrawalOpenBaseNat.getD k.val 0)) = b0 ++ b1 := by
    apply List.ext_getElem
    · simp [encoded_length, hb0, hb1]
    · intro i hi _
      simp only [b0, b1, encoded, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      by_cases h512 : i < 512
      · rw [dite_eq_left h512]
      · rw [dite_eq_right h512]
        have hd : (i - 512) / 4 + 128 = i / 4 := by omega
        have hm : (i - 512) % 4 = i % 4 := by omega
        rw [Nat.add_comm 128 _, hd, hm]
  have hseg_eq : segOpening k = b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2 := by
    unfold segOpening; rw [hb_split]
  have ht512 : (encoded 672 (wordAt (withdrawalOpenBaseNat.getD k.val 0))).take 512 = b0 := by
    rw [hb_split, List.take_left' hb0]
  have hd512 : (encoded 672 (wordAt (withdrawalOpenBaseNat.getD k.val 0))).drop 512 = b1 := by
    rw [hb_split, List.drop_left' hb0]
  unfold openingLeaf0 openingLeaf1 openingLeaf2
  rw [hseg_eq, ht512, hd512]
  have hs0 : slice (b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2) 0 512 = b0 := by
    simp only [List.append_assoc]; rw [slice_concat_left _ _ (by rw [hb0])]; exact slice_self_eq b0 hb0
  have hs1 : slice (b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2) 512 160 = b1 := by
    have hr : b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2 = b0 ++ b1 ++ (s0 ++ s1 ++ f2 ++ s2) := by simp only [List.append_assoc]
    rw [hr]; exact slice_append_mid _ _ _ hb0 hb1
  have hs2 : slice (b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2) 672 32 = s0 := by
    have hr : b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2 = (b0 ++ b1) ++ s0 ++ (s1 ++ f2 ++ s2) := by simp only [List.append_assoc]
    rw [hr]; exact slice_append_mid _ _ _ (by rw [List.length_append, hb0, hb1]) hs0l
  have hs3 : slice (b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2) 704 32 = s1 := by
    have hr : b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2 = (b0 ++ b1 ++ s0) ++ s1 ++ (f2 ++ s2) := by simp only [List.append_assoc]
    rw [hr]; exact slice_append_mid _ _ _ (by simp [hb0, hb1, hs0l]) hs1l
  have hs4 : slice (b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2) 736 160 = f2 := by
    have hr : b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2 = (b0 ++ b1 ++ s0 ++ s1) ++ f2 ++ s2 := by simp only [List.append_assoc]
    rw [hr]; exact slice_append_mid _ _ _ (by simp [hb0, hb1, hs0l, hs1l]) hf2l
  have hs5 : slice (b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2) 896 32 = s2 := by
    have hr : b0 ++ b1 ++ s0 ++ s1 ++ f2 ++ s2 = (b0 ++ b1 ++ s0 ++ s1 ++ f2) ++ s2 ++ [] := by simp only [List.append_assoc, List.append_nil]
    rw [hr]; exact slice_append_mid _ _ _ (by simp [hb0, hb1, hs0l, hs1l, hf2l]) hs2l
  rw [hs0, hs1, hs2, hs3, hs4, hs5]

private theorem mem_insertSortNat (x : ℕ) : ∀ l : List ℕ, x ∈ insertSortNat l ↔ x ∈ l := by
  intro l; induction l with
  | nil => simp [insertSortNat]
  | cons a l ih =>
    simp only [insertSortNat]
    have hins : ∀ y ys, x ∈ insertSortNat.ins y ys ↔ x = y ∨ x ∈ ys := by
      intro y ys; induction ys with
      | nil => simp [insertSortNat.ins]
      | cons z zs ih2 =>
        unfold insertSortNat.ins; split_ifs with h1 h2
        · simp
        · subst h2; simp
        · simp [ih2]; tauto
    rw [hins, ih, List.mem_cons]

private theorem pairwise_insertSortNat : ∀ l : List ℕ, (insertSortNat l).Pairwise (· < ·) := by
  intro l; induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    simp only [insertSortNat]
    have hins : ∀ y ys, ys.Pairwise (· < ·) → (insertSortNat.ins y ys).Pairwise (· < ·) := by
      intro y ys hpw; induction ys with
      | nil => simp [insertSortNat.ins]
      | cons z zs ih2 =>
        rw [List.pairwise_cons] at hpw
        unfold insertSortNat.ins; split_ifs with h1 h2
        · rw [List.pairwise_cons]; refine ⟨fun u hu => ?_, List.pairwise_cons.mpr hpw⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact h1
          · exact lt_trans h1 (hpw.1 u hu)
        · exact List.pairwise_cons.mpr hpw
        · rw [List.pairwise_cons]; refine ⟨fun u hu => ?_, ih2 hpw.2⟩
          have hm : ∀ w ws, w ∈ insertSortNat.ins y ws ↔ w = y ∨ w ∈ ws := by
            intro w ws; induction ws with
            | nil => simp [insertSortNat.ins]
            | cons a' as' ih' =>
              unfold insertSortNat.ins; split_ifs with ha1 ha2
              · simp
              · subst ha2; simp
              · simp [ih']; tauto
          rcases (hm u zs).mp hu with rfl | hu
          · omega
          · exact hpw.1 u hu
    exact hins a _ ih

private theorem active_eq_activeList_toFinset (u : Locations) (locs : List ℕ)
    (hlen : locs.length = 21) (heq : ∀ k : Fin 21, ∃ j : Fin 21, u j = locs.getD k.val 0)
    (hrev : ∀ j : Fin 21, ∃ k : Fin 21, u j = locs.getD k.val 0) (n : ℕ) :
    active u n = (activeList locs n).toFinset := by
  ext x
  simp only [active, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, activeList, mem_insertSortNat, List.mem_map]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hrev j
    refine ⟨locs.getD k.val 0, ?_, hk.symm ▸ rfl⟩
    have hlt : k.val < locs.length := by have := k.isLt; omega
    have hget : locs.getD k.val 0 = locs[k.val]'hlt := by simp [List.getD, List.getElem?_eq_getElem hlt]
    rw [hget]; exact List.getElem_mem hlt
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj⟩ := heq ⟨idx, by omega⟩
    have hget : locs.getD idx 0 = locs[idx]'hidx := by simp [List.getD, List.getElem?_eq_getElem hidx]
    rw [hget] at hj; exact ⟨j, by rw [hj]⟩

private theorem sort_missing_eq_missList (u : Locations) (locs : List ℕ)
    (hlen : locs.length = 21) (heq : ∀ k : Fin 21, ∃ j : Fin 21, u j = locs.getD k.val 0)
    (hrev : ∀ j : Fin 21, ∃ k : Fin 21, u j = locs.getD k.val 0) (n : ℕ) :
    (((active u n).image sibling) \ active u n).sort (· ≤ ·) = missList locs n := by
  let S := ((active u n).image sibling) \ active u n
  have hnd1 : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hnd2 : (missList locs n).Nodup := (pairwise_insertSortNat _).imp (fun h => ne_of_lt h)
  have hmem : ∀ x, x ∈ S.sort (· ≤ ·) ↔ x ∈ missList locs n := by
    intro x
    rw [Finset.mem_sort, Finset.mem_sdiff, Finset.mem_image, active_eq_activeList_toFinset u locs hlen heq hrev n]
    simp only [missList, mem_insertSortNat, List.mem_filter, List.mem_map, List.mem_toFinset,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    have hsib : ∀ y, sibling y = sibOf y := fun y => rfl
    simp only [hsib]
  have hperm : (S.sort (· ≤ ·)).Perm (missList locs n) := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (S.pairwise_sort (· ≤ ·)) ((pairwise_insertSortNat _).imp (fun h => le_of_lt h))

private theorem flatMap_eq_flatten_map' {α β : Type} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap, ih]

private theorem list_flatMap_range_octets (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).flatMap (fun k => octets (mkDigest k)) =
      (List.ofFn fun i : Fin n => octets (mkDigest (f i.val))).flatten := by
  rw [List.flatMap_map, flatMap_eq_flatten_map']
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

private theorem hint_xM_eq (j : Fin 21) (k : Fin 5) :
    hint xM j k = hintWordNat j.val k.val := by
  unfold hint Payload.word
  have hget : ∀ m : ℕ, m < 4 → xM[64952 + 20 * j.val + 4 * k.val + m]? =
      some (withdrawalTail.getD (20 * j.val + 4 * k.val + m) 0).toUInt8 := by
    intro m hm
    have ho : 20 * j.val + 4 * k.val + m < 420 := by have := j.isLt; have := k.isLt; omega
    have htail : withdrawalTail.length = 420 := rfl
    have hsl := slice_xM_hints (off := 64952 + 20 * j.val + 4 * k.val + m) (len := 1) (by omega)
    have hidx : 64952 + 20 * j.val + 4 * k.val + m - 64952 = 20 * j.val + 4 * k.val + m := by omega
    rw [hidx] at hsl
    have hhead := congrArg List.head? hsl
    unfold slice at hhead
    rw [List.head?_take, if_neg (by decide), List.head?_drop, List.head?_take, if_neg (by decide),
        List.head?_drop] at hhead
    rw [hhead, proofHints, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (show 20 * j.val + 4 * k.val + m < withdrawalTail.length by omega)]
  have h0 := hget 0 (by decide); rw [Nat.add_zero] at h0
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  rw [h0, h1, h2, h3]
  simp only [Option.getD_some, Nat.add_zero]
  have hlt : ∀ m < 420, withdrawalTail.getD m 0 < 256 := by
    have hall : withdrawalTail.all (· < 256) = true := by decide
    intro m hm
    have hg : withdrawalTail.getD m 0 = withdrawalTail[m]'(by change m < 420; exact hm) := by
      simp [List.getD, List.getElem?_eq_getElem (show m < withdrawalTail.length from hm)]
    rw [hg]; exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem _))
  have hto : ∀ m < 420, (withdrawalTail.getD m 0).toUInt8.toNat = withdrawalTail.getD m 0 := fun m hm => by
    rw [toUInt8_toNat_eq'', Nat.mod_eq_of_lt (hlt m hm)]
  have hj := j.isLt; have hk := k.isLt
  rw [hto (20 * j.val + 4 * k.val) (by omega), hto (20 * j.val + 4 * k.val + 1) (by omega),
      hto (20 * j.val + 4 * k.val + 2) (by omega), hto (20 * j.val + 4 * k.val + 3) (by omega)]
  unfold hintWordNat; ring

private theorem line_pair_val (a : Fin (2 ^ 19)) (b : Fin 4) :
    (Exchange.line (a, b)).val = 4 * a.val + b.val := by
  change (finProdFinEquiv (a, b)).val = 4 * a.val + b.val
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; omega

private def divisorOfPts (c p0 p3 : ℕ × ℕ) (k : ℕ) : ℕ :=
  let nx0 := (2 * p0.1 * p0.1 + pNat - 1) % pNat
  match k with
  | 0 => c.1
  | 1 => c.2
  | 2 => nx0
  | 3 => (2 * p3.1 * p3.1 + pNat - 1) % pNat
  | _ => (2 * nx0 * nx0 + pNat - 1) % pNat

private theorem step_double_M (x : ℕ) : (((2 * x * x + pNat - 1) % pNat : ℕ) : M) = 2 * (x : M) ^ 2 - 1 := by
  have hge1 : 1 ≤ 2 * x * x + pNat := by unfold pNat; omega
  have hp : pNat = p := by unfold pNat p; decide
  have hp0 : ((pNat : ℕ) : M) = 0 := by rw [hp]; exact ZMod.natCast_self p
  have hm : ∀ n : ℕ, ((n % pNat : ℕ) : M) = (n : M) := fun n => by rw [hp]; exact ZMod.natCast_mod n p
  rw [hm, Nat.cast_sub hge1, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hp0, add_zero]
  push_cast; ring

private theorem divisor_0 (i : Line₁) : divisor i 0 = (V2.ZK.Honest.Trial.Domain.factored (Exchange.line i).val).1 := rfl
private theorem divisor_1 (i : Line₁) : divisor i 1 = (V2.ZK.Honest.Trial.Domain.factored (Exchange.line i).val).2 := rfl
private theorem divisor_2 (i : Line₁) : divisor i 2 = V2.ZK.Honest.Trial.Domain.node (i.1, 0) := rfl
private theorem divisor_3 (i : Line₁) : divisor i 3 = V2.ZK.Honest.Trial.Domain.node (i.1, 3) := rfl
private theorem divisor_4 (i : Line₁) : divisor i 4 = 2 * (V2.ZK.Honest.Trial.Domain.node (i.1, 0)) ^ 2 - 1 := rfl

private theorem divisorOfPts_0 (i : Line₁) (c : ℕ × ℕ)
    (hc : toPoint c = V2.ZK.Honest.Trial.Domain.factored (Exchange.line i).val) :
    (c.1 : M) = divisor i 0 := by
  rw [divisor_0]; exact congrArg Prod.fst hc

private theorem divisorOfPts_1 (i : Line₁) (c : ℕ × ℕ)
    (hc : toPoint c = V2.ZK.Honest.Trial.Domain.factored (Exchange.line i).val) :
    (c.2 : M) = divisor i 1 := by
  rw [divisor_1]; exact congrArg Prod.snd hc

private theorem divisorOfPts_2 (i : Line₁) (p0 : ℕ × ℕ)
    (h0 : toPoint p0 = V2.ZK.Honest.Trial.Domain.factored (((Exchange.line i).val / 4) * 4)) :
    (((2 * p0.1 * p0.1 + pNat - 1) % pNat : ℕ) : M) = divisor i 2 := by
  have hloc_lo : (Exchange.line (i.1, (0 : Fin 4))).val = ((Exchange.line i).val / 4) * 4 := by
    rcases i with ⟨a, b⟩; rw [line_pair_val, line_pair_val]; have := b.isLt; simp; omega
  rw [divisor_2, step_double_M, V2.ZK.Honest.Trial.Domain.node, hloc_lo, show (p0.1 : M) = _ from congrArg Prod.fst h0]

private theorem divisorOfPts_3 (i : Line₁) (p3 : ℕ × ℕ)
    (h3 : toPoint p3 = V2.ZK.Honest.Trial.Domain.factored (((Exchange.line i).val / 4) * 4 + 3)) :
    (((2 * p3.1 * p3.1 + pNat - 1) % pNat : ℕ) : M) = divisor i 3 := by
  have hloc_3 : (Exchange.line (i.1, (3 : Fin 4))).val = ((Exchange.line i).val / 4) * 4 + 3 := by
    rcases i with ⟨a, b⟩; rw [line_pair_val, line_pair_val]; have := b.isLt; simp; omega
  rw [divisor_3, step_double_M, V2.ZK.Honest.Trial.Domain.node, hloc_3, show (p3.1 : M) = _ from congrArg Prod.fst h3]

private theorem divisorOfPts_4 (i : Line₁) (p0 : ℕ × ℕ)
    (h0 : toPoint p0 = V2.ZK.Honest.Trial.Domain.factored (((Exchange.line i).val / 4) * 4)) :
    (((2 * ((2 * p0.1 * p0.1 + pNat - 1) % pNat) * ((2 * p0.1 * p0.1 + pNat - 1) % pNat) + pNat - 1) % pNat : ℕ) : M) = divisor i 4 := by
  have h2 := divisorOfPts_2 i p0 h0
  rw [divisor_2] at h2
  rw [divisor_4, step_double_M, h2]

private theorem all_divisorNat_match :
    (List.range 21).all (fun j =>
      let loc := realLocsList.getD j 0
      let c := fastPoint loc
      let p0 := fastPoint ((loc / 4) * 4)
      let p3 := fastPoint ((loc / 4) * 4 + 3)
      let nx0 := (2 * p0.1 * p0.1 + pNat - 1) % pNat
      decide (divisorNat loc 0 = c.1 ∧
              divisorNat loc 1 = c.2 ∧
              divisorNat loc 2 = nx0 ∧
              divisorNat loc 3 = (2 * p3.1 * p3.1 + pNat - 1) % pNat ∧
              divisorNat loc 4 = (2 * nx0 * nx0 + pNat - 1) % pNat)) = true := by
  decide

theorem fixture_nodesOrd :
    NodesOrd v2Geometry tM fixtureAttempt fixtureOrd xM c1Layers c2Layers vLayers := by
  let perm := (IOP.order (fixtureAttempt.w .queries)).trans fixtureOrd.symm
  have hord_j : ∀ j : Fin 21, index v2Geometry mEx fixtureAttempt.w j = indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd (perm j) := by
    intro j; unfold index indexOrd perm; exact congrArg Subtype.val (Equiv.apply_symm_apply fixtureOrd _).symm
  have hloc_j : ∀ j : Fin 21, loc v2Geometry fixtureAttempt j = realLocsList.getD (perm j).val 0 := by
    intro j; unfold loc; rw [hord_j j, fixture_ord_line_val (perm j)]
  have hfloc_j : ∀ j : Fin 21, foldedLoc v2Geometry fixtureAttempt j = realFoldedLocsList.getD (perm j).val 0 := by
    intro j; unfold foldedLoc; rw [hord_j j]
    have hdiv : (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd (perm j)).1.val =
        (Exchange.line (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd (perm j))).val / 4 := by
      rcases indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd (perm j) with ⟨a, b⟩
      rw [line_pair_val]; have hb := b.isLt
      rw [Nat.mul_add_div (by decide : 0 < 4), Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hdiv, fixture_ord_line_val (perm j)]
    have hall : (List.range 21).all (fun k => decide (realLocsList.getD k 0 / 4 = realFoldedLocsList.getD k 0)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall (perm j).val (List.mem_range.mpr (perm j).isLt))
  have hloc_surj : ∀ k : Fin 21, ∃ j : Fin 21, loc v2Geometry fixtureAttempt j = realLocsList.getD k.val 0 :=
    fun k => ⟨perm.symm k, by rw [hloc_j, Equiv.apply_symm_apply]⟩
  have hloc_rev : ∀ j : Fin 21, ∃ k : Fin 21, loc v2Geometry fixtureAttempt j = realLocsList.getD k.val 0 :=
    fun j => ⟨perm j, hloc_j j⟩
  have hfloc_surj : ∀ k : Fin 21, ∃ j : Fin 21, foldedLoc v2Geometry fixtureAttempt j = realFoldedLocsList.getD k.val 0 :=
    fun k => ⟨perm.symm k, by rw [hfloc_j, Equiv.apply_symm_apply]⟩
  have hfloc_rev : ∀ j : Fin 21, ∃ k : Fin 21, foldedLoc v2Geometry fixtureAttempt j = realFoldedLocsList.getD k.val 0 :=
    fun j => ⟨perm j, hfloc_j j⟩
  have hidx_loc : ∀ k : Fin 21, realLocsList.idxOf? (realLocsList.getD k.val 0) = some k.val := by
    have hall : (List.range 21).all (fun k => decide (realLocsList.idxOf? (realLocsList.getD k 0) = some k)) = true := by decide
    intro k; exact of_decide_eq_true (List.all_eq_true.mp hall k.val (List.mem_range.mpr k.isLt))
  have hidx_floc : ∀ k : Fin 21, realFoldedLocsList.idxOf? (realFoldedLocsList.getD k.val 0) = some k.val := by
    have hall : (List.range 21).all (fun k => decide (realFoldedLocsList.idxOf? (realFoldedLocsList.getD k 0) = some k)) = true := by decide
    intro k; exact of_decide_eq_true (List.all_eq_true.mp hall k.val (List.mem_range.mpr k.isLt))
  have hfold_div : ∀ k : Fin 21, (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd k).1.val = realFoldedLocsList.getD k.val 0 := by
    intro k
    have h := hfloc_j (perm.symm k)
    unfold foldedLoc at h; rw [hord_j (perm.symm k), Equiv.apply_symm_apply] at h; exact h
  have hleaf_mem : ∀ (k : Fin 21),
      (openingLeaf0 k.val, c1Layers 0 (realLocsList.getD k.val 0)) ∈ tM ∧
      (openingLeaf1 k.val, c2Layers 0 (realLocsList.getD k.val 0)) ∈ tM ∧
      (openingLeaf2 k.val, vLayers 0 (realFoldedLocsList.getD k.val 0)) ∈ tM := by
    intro k
    have hl := of_decide_eq_true (List.all_eq_true.mp merkle_leaves_ok k.val (List.mem_range.mpr k.isLt))
    have hlf : (List.range 21).all (fun k =>
      decide (leaf0Idx k < 1263 ∧ specTag (leaf0Idx k) = 8 ∧ specA (leaf0Idx k) = k ∧
              leaf1Idx k < 1263 ∧ specTag (leaf1Idx k) = 9 ∧ specA (leaf1Idx k) = k ∧
              leaf2Idx k < 1263 ∧ specTag (leaf2Idx k) = 10 ∧ specA (leaf2Idx k) = k)) = true := by decide
    have hm := of_decide_eq_true (List.all_eq_true.mp hlf k.val (List.mem_range.mpr k.isLt))
    have hlt0 : leaf0Idx k.val < 1263 := hm.1
    have ht0 : specTag (leaf0Idx k.val) = 8 := hm.2.1
    have ha0 : specA (leaf0Idx k.val) = k.val := hm.2.2.1
    have hlt1 : leaf1Idx k.val < 1263 := hm.2.2.2.1
    have ht1 : specTag (leaf1Idx k.val) = 9 := hm.2.2.2.2.1
    have ha1 : specA (leaf1Idx k.val) = k.val := hm.2.2.2.2.2.1
    have hlt2 : leaf2Idx k.val < 1263 := hm.2.2.2.2.2.2.1
    have ht2 : specTag (leaf2Idx k.val) = 10 := hm.2.2.2.2.2.2.2.1
    have ha2 : specA (leaf2Idx k.val) = k.val := hm.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · unfold c1Layers; rw [hl.1]; unfold nodeRefDigest nodeRefNat; rw [ite_eq_left hlt0]
      have h := mapTrace_frozenTrace_mem ⟨leaf0Idx k.val, hlt0⟩
      unfold mappedKey at h; rw [keyOfSpec_8 ht0, ha0] at h; exact h
    · unfold c2Layers; rw [hl.2.1]; unfold nodeRefDigest nodeRefNat; rw [ite_eq_left hlt1]
      have h := mapTrace_frozenTrace_mem ⟨leaf1Idx k.val, hlt1⟩
      unfold mappedKey at h; rw [keyOfSpec_9 ht1, ha1] at h; exact h
    · unfold vLayers; rw [hl.2.2]; unfold nodeRefDigest nodeRefNat; rw [ite_eq_left hlt2]
      have h := mapTrace_frozenTrace_mem ⟨leaf2Idx k.val, hlt2⟩
      unfold mappedKey at h; rw [keyOfSpec_10 ht2, ha2] at h; exact h
  have hparent_mem : ∀ (locs : List ℕ) (ref : ℕ → ℕ → ℕ),
      checkTreeParents locs ref = true →
      ∀ n < 21, ∀ i ∈ activeList locs (n + 1),
        (branch (nodeRefDigest (ref n (2 * i))) (nodeRefDigest (ref n (2 * i + 1))),
          nodeRefDigest (ref (n + 1) i)) ∈ tM := by
    intro locs ref hchk n hn i hi
    have h1 := List.all_eq_true.mp hchk n (List.mem_range.mpr hn)
    have h2 := of_decide_eq_true (List.all_eq_true.mp h1 i hi)
    have hltp : ref (n + 1) i < 1263 := h2.1
    have htp : specTag (ref (n + 1) i) = 11 := h2.2.1
    have hAp : specA (ref (n + 1) i) = ref n (2 * i) := h2.2.2.1
    have hBp : specB (ref (n + 1) i) = ref n (2 * i + 1) := h2.2.2.2
    have hm := mapTrace_frozenTrace_mem ⟨ref (n + 1) i, hltp⟩
    unfold mappedKey at hm; rw [keyOfSpec_11 htp, hAp, hBp] at hm
    unfold nodeRefDigest nodeRefNat; rw [ite_eq_left hltp]; exact hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- bytes
    intro k
    rw [openingsAt_xM k]
    change _ = (fixtureLeaves.first _, fixtureLeaves.second _, fixtureLeaves.folded _)
    unfold fixtureLeaves; dsimp only
    rw [fixture_ord_line_val k, hidx_loc k, hfold_div k, hidx_floc k]
  · -- first (C1 Merge)
    refine ⟨fun j => (Exchange.line _).isLt, fun j => ?_, fun n hn i hi => ?_, ?_⟩
    · rw [openingsAt_xM (perm j), hloc_j j]
      refine ⟨Or.inl ⟨openingLeaf0_length _, by unfold openingLeaf0; rw [List.append_assoc]; rfl⟩, (hleaf_mem (perm j)).1⟩
    · rw [active_eq_activeList_toFinset _ realLocsList rfl hloc_surj hloc_rev (n + 1), List.mem_toFinset] at hi
      exact hparent_mem realLocsList layerRef0 c1_parents_ok n hn i hi
    · change nodeRefDigest (layerRef0 21 0) = (script txRecorded .copy 0).root
      rw [script_copy0.2]; unfold nodeRefDigest nodeRefNat
      rw [ite_eq_left merkle_roots_ok.1, merkle_roots_ok.2.1]
  · -- second (C2 Merge)
    refine ⟨fun j => (Exchange.line _).isLt, fun j => ?_, fun n hn i hi => ?_, ?_⟩
    · rw [openingsAt_xM (perm j), hloc_j j]
      refine ⟨Or.inr ⟨openingLeaf1_length _, Or.inl (by unfold openingLeaf1; rw [List.append_assoc]; rfl)⟩, (hleaf_mem (perm j)).2.1⟩
    · rw [active_eq_activeList_toFinset _ realLocsList rfl hloc_surj hloc_rev (n + 1), List.mem_toFinset] at hi
      exact hparent_mem realLocsList layerRef1 c2_parents_ok n hn i hi
    · change nodeRefDigest (layerRef1 21 0) = (script txRecorded .theta 0).root
      rw [script_theta0_root]; unfold nodeRefDigest nodeRefNat
      rw [ite_eq_left merkle_roots_ok.2.2.1, merkle_roots_ok.2.2.2.1]
  · -- fold (V Merge)
    refine ⟨fun j => Nat.lt_trans (index v2Geometry mEx fixtureAttempt.w j).1.isLt (by decide), fun j => ?_, fun n hn i hi => ?_, ?_⟩
    · rw [openingsAt_xM (perm j), hfloc_j j]
      refine ⟨Or.inr ⟨openingLeaf2_length _, Or.inr (by unfold openingLeaf2; rw [List.append_assoc]; rfl)⟩, (hleaf_mem (perm j)).2.2⟩
    · rw [active_eq_activeList_toFinset _ realFoldedLocsList rfl hfloc_surj hfloc_rev (n + 1), List.mem_toFinset] at hi
      exact hparent_mem realFoldedLocsList layerRef2 v_parents_ok n hn i hi
    · change nodeRefDigest (layerRef2 21 0) = (script txRecorded .fold₁ 0).root
      rw [script_fold1_root]; unfold nodeRefDigest nodeRefNat
      rw [ite_eq_left merkle_roots_ok.2.2.2.2.1, merkle_roots_ok.2.2.2.2.2]
  · -- roots
    exact ⟨by change octets (script txRecorded .copy 0).root = _; rw [script_copy0.2, slice_xM_root0],
           by change octets (script txRecorded .theta 0).root = _; rw [script_theta0_root, slice_xM_root1],
           by change octets (script txRecorded .fold₁ 0).root = _; rw [script_fold1_root, slice_xM_root2]⟩
  · -- slots (area for C1, C2, V siblings)
    have hflat_eq : ∀ (u : Locations) (locs : List ℕ) (ref : ℕ → ℕ → ℕ)
        (hlen : locs.length = 21) (hs : ∀ k : Fin 21, ∃ j : Fin 21, u j = locs.getD k.val 0)
        (hr : ∀ j : Fin 21, ∃ k : Fin 21, u j = locs.getD k.val 0)
        (base cnt : ℕ) (sibFn : ℕ → ℕ)
        (hsib_list : ((List.range 21).flatMap fun n => (missList locs n).map (ref n)) = (List.range cnt).map (base + ·))
        (hnode : ∀ k < cnt, nodeRefDigest (base + k) = mkDigest (sibFn k)),
        siblings u (fun n i => nodeRefDigest (ref n i)) =
          (List.ofFn fun i : Fin cnt => octets (mkDigest (sibFn i.val))).flatten := by
      intro u locs ref hlen hs hr base cnt sibFn hsib_list hnode
      unfold siblings
      have hstep : ∀ n ∈ List.range 21,
          ((((active u n).image sibling) \ active u n).sort (· ≤ ·)).flatMap (fun i => octets (nodeRefDigest (ref n i))) =
            ((missList locs n).map (ref n)).flatMap (fun r => octets (nodeRefDigest r)) := by
        intro n _
        rw [sort_missing_eq_missList u locs hlen hs hr n, List.flatMap_map]
      rw [flatMap_eq_flatten_map', List.map_congr_left hstep, ← flatMap_eq_flatten_map',
          ← List.flatMap_assoc, hsib_list, List.flatMap_map]
      have hcongr : ∀ k ∈ List.range cnt, octets (nodeRefDigest (base + k)) = octets (mkDigest (sibFn k)) := by
        intro k hk; rw [hnode k (List.mem_range.mp hk)]
      rw [flatMap_eq_flatten_map', List.map_congr_left hcongr, ← flatMap_eq_flatten_map']
      simpa only [List.flatMap_map] using list_flatMap_range_octets sibFn cnt
    have hc1_eq : siblings (loc v2Geometry fixtureAttempt) c1Layers =
        (List.ofFn fun i : Fin 330 => octets (mkDigest (sibAt0 i.val))).flatten :=
      hflat_eq _ realLocsList layerRef0 rfl hloc_surj hloc_rev 1263 330 sibAt0 c1_sibs_ok (fun k hk => by
        unfold nodeRefDigest nodeRefNat
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show 1263 + k - 1263 = k by omega])
    have hc2_eq : siblings (loc v2Geometry fixtureAttempt) c2Layers =
        (List.ofFn fun i : Fin 330 => octets (mkDigest (sibAt1 i.val))).flatten :=
      hflat_eq _ realLocsList layerRef1 rfl hloc_surj hloc_rev 1593 330 sibAt1 c2_sibs_ok (fun k hk => by
        unfold nodeRefDigest nodeRefNat
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 1593 + k - 1593 = k by omega])
    have hv_eq : siblings (foldedLoc v2Geometry fixtureAttempt) vLayers =
        (List.ofFn fun i : Fin 290 => octets (mkDigest (sibAt2 i.val))).flatten :=
      hflat_eq _ realFoldedLocsList layerRef2 rfl hfloc_surj hfloc_rev 1923 290 sibAt2 v_sibs_ok (fun k hk => by
        unfold nodeRefDigest nodeRefNat
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 1923 + k - 1923 = k by omega])
    have hl0 : ((List.ofFn fun i : Fin 330 => octets (mkDigest (sibAt0 i.val))).flatten).length = 32 * 330 :=
      flatten_ofFn_const_len _ (fun _ => octets_length' _)
    have hl1 : ((List.ofFn fun i : Fin 330 => octets (mkDigest (sibAt1 i.val))).flatten).length = 32 * 330 :=
      flatten_ofFn_const_len _ (fun _ => octets_length' _)
    have hl2 : ((List.ofFn fun i : Fin 290 => octets (mkDigest (sibAt2 i.val))).flatten).length = 32 * 290 :=
      flatten_ofFn_const_len _ (fun _ => octets_length' _)
    have harea : ∀ (x : Bytes) off n m cap f, n + m = cap → slice x off (32 * cap) = segSibs n f m →
        area x off cap (List.ofFn fun i : Fin n => octets (mkDigest (f i.val))).flatten := by
      intro x off n m cap f hcap hs
      have hlen : (List.ofFn fun i : Fin n => octets (mkDigest (f i.val))).flatten.length = 32 * n :=
        flatten_ofFn_const_len _ (fun _ => octets_length' _)
      refine ⟨by rw [hlen]; omega, ?_⟩
      rw [hs, hlen, show 32 * cap - 32 * n = 32 * m by omega]; rfl
    exact ⟨hc1_eq ▸ harea xM 32440 330 17 347 sibAt0 rfl slice_xM_sibs.1,
           hc2_eq ▸ harea xM 43544 330 17 347 sibAt1 rfl slice_xM_sibs.2.1,
           hv_eq ▸ harea xM 54648 290 17 307 sibAt2 rfl slice_xM_sibs.2.2⟩
  · -- geometry (all 21 x 5 hints)
    intro j k
    have h1 := List.all_eq_true.mp all_hints_ok j.val (List.mem_range.mpr j.isLt)
    have h2 := of_decide_eq_true (List.all_eq_true.mp h1 k.val (List.mem_range.mpr k.isLt))
    have hd := of_decide_eq_true (List.all_eq_true.mp all_divisorNat_match j.val (List.mem_range.mpr j.isLt))
    rw [hint_xM_eq j k]
    have hp : pNat = p := by unfold pNat p; decide
    refine ⟨hp ▸ h2.1, ?_⟩
    have hloc := fixture_ord_line_val j
    have hdiv_eq : (divisorNat (realLocsList.getD j.val 0) k.val : M) =
        divisor (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) k := by
      rcases k with ⟨kv, hkv⟩
      have hk : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · rw [show (⟨0, hkv⟩ : Fin 5) = 0 from rfl]; change (divisorNat _ 0 : M) = _; rw [hd.1]
        exact divisorOfPts_0 _ _ (hloc ▸ fastPoint_spec _)
      · rw [show (⟨1, hkv⟩ : Fin 5) = 1 from rfl]; change (divisorNat _ 1 : M) = _; rw [hd.2.1]
        exact divisorOfPts_1 _ _ (hloc ▸ fastPoint_spec _)
      · rw [show (⟨2, hkv⟩ : Fin 5) = 2 from rfl]; change (divisorNat _ 2 : M) = _; rw [hd.2.2.1]
        exact divisorOfPts_2 _ _ (hloc ▸ fastPoint_spec _)
      · rw [show (⟨3, hkv⟩ : Fin 5) = 3 from rfl]; change (divisorNat _ 3 : M) = _; rw [hd.2.2.2.1]
        exact divisorOfPts_3 _ _ (hloc ▸ fastPoint_spec _)
      · rw [show (⟨4, hkv⟩ : Fin 5) = 4 from rfl]; change (divisorNat _ 4 : M) = _; rw [hd.2.2.2.2]
        exact divisorOfPts_4 _ _ (hloc ▸ fastPoint_spec _)
    rw [← hdiv_eq]
    have hm : (((hintWordNat j.val k.val * divisorNat (realLocsList.getD j.val 0) k.val) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
      have h2p : hintWordNat j.val k.val * divisorNat (realLocsList.getD j.val 0) k.val % p = 1 := hp ▸ h2.2
      rw [h2p, Nat.cast_one]
    rw [ZMod.natCast_mod, Nat.cast_mul] at hm
    exact hm

/-! ### 6. Exported `bodies` and `probe` equalities for `iff.Pin5Algebra` -/

theorem fixture_bodies_row {r : ℕ} (hr : r ∈ parseRowIds) (hr_ar : (stageOf r).2 < arity (stageOf r).1) :
    Sequential.bodies tM (script txRecorded) (stageOf r).1 (stageOf r).2 = fixtureFramePayload r := by
  unfold Sequential.bodies; rw [ite_eq_left hr_ar]
  obtain ⟨hpos, _, hlt⟩ := script_row hr
  rw [hpos, input_tM]
  have hwf := specOk_all (rowPosNat r) hlt; unfold specOkAt at hwf; dsimp only at hwf
  have hchk_r : specTag (rowPosNat r) = 1 ∧ specB (rowPosNat r) = r := by
    have hall : parseRowIds.all (fun r => decide (specTag (rowPosNat r) = 1 ∧ specB (rowPosNat r) = r)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  rw [hchk_r.1] at hwf
  obtain ⟨⟨tag, n⟩, hsh⟩ := Option.isSome_iff_exists.mp (of_decide_eq_true hwf).2.2.2.1
  rw [hchk_r.2] at hsh
  unfold Sequential.payload mappedKey
  have hfin : (⟨rowPosNat r % 1263, Nat.mod_lt _ (by decide)⟩ : Fin 1263) = ⟨rowPosNat r, hlt⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hlt)
  rw [hfin]; dsimp only
  rw [keyOfSpec_1 hchk_r.1, hchk_r.2]; unfold fixtureFrame; rw [hsh]; dsimp only
  have htag_len : tag.length = if (stageOf r).1.ctorIdx ≤ Test.ood.ctorIdx then 1 else 0 := by
    have hall : parseRowIds.all (fun r =>
      match shape r with
      | some (tag, _) => decide (tag.length = if (stageOf r).1.ctorIdx ≤ Test.ood.ctorIdx then 1 else 0)
      | none => false) = true := by decide
    have h := List.all_eq_true.mp hall r hr; rw [hsh] at h; exact of_decide_eq_true h
  have hpre : (octets (frozenDigest (specA (rowPosNat r))) ++ [0, (160 + r).toUInt8] ++ tag ++ le32 n).length =
      if (stageOf r).1.ctorIdx ≤ Test.ood.ctorIdx then 39 else 38 := by
    simp [octets_length', le32, htag_len]; split_ifs <;> omega
  have hrw : octets (frozenDigest (specA (rowPosNat r))) ++
      ([0, (160 + r).toUInt8] ++ tag ++ le32 n ++ fixtureFramePayload r) =
      (octets (frozenDigest (specA (rowPosNat r))) ++ [0, (160 + r).toUInt8] ++ tag ++ le32 n) ++
      fixtureFramePayload r := by simp only [List.append_assoc]
  rw [hrw, List.drop_left' hpre]

#print axioms txRecorded
#print axioms fixture_parseProof_some
#print axioms fixture_stopsMinimal
#print axioms fixture_success
#print axioms fixture_nodesOrd
#print axioms fixture_bodies_row

end V2.Refine.Iff.Accepting
end