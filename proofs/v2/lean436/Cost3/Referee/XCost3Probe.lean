import Cost3.NonVacuity
import GeomDec.Soundness
import Lean

/-!
# Independent Referee Probes for `docs/v2-128/lean436/Cost3/*` and `XCOST3.md`

Checks all six items of the independent referee brief (`gm-v2xcost3ref`) directly against
the compiled `Cost3/*` modules and `GeomDec/*`:

1. **Scaled layout everywhere, no unscaled layout in the extractor cone**:
   - Metaprogramming environment probe (`#probe_cost3_cones`) verifies that neither
     `V2.Sound.Geom.v2Layout` nor `V2.Cost2.decodeLeavesV2M` appears anywhere in the
     transitive constant cone of `extractFromTrieV3M`, `extractCampaignV3M`,
     `extractFromByteIndexV3M`, or `extractByteCampaignV3M`, nor in the statement cones
     (outside `v2ScaledLayout`'s own `Prop` proof fields) of `v2ScaledCampaignWin`,
     `v2CostedScaledCampaignWireFailure`, `v2FullByteCampaignFailure`, and all headline
     theorems, while `V2.Sound.GeomDec.v2ScaledLayout` appears in every one of those
     statements.
   - Proves exact value and cost equality between `decodeLeavesV3M` and `decodeLeavesV2ScaledM`
     (`decodeLeavesV3M_eq_decodeLeavesV2ScaledM`) and strict disagreement with unscaled
     `decodeLeavesV2M` on the pinned leaves (`decodeLeavesV3M_ne_unscaled_on_pinned`).
2. **Pinned `546 / 194 / 194`-byte leaf lengths and salt offsets against `GeomDec`**:
   - Proves `c1SaltOff = 514`, `c2SaltOff = 162`, exact agreement with
     `GeomDec.decode{C1,C2,Fold}LeafStrict`, constructive salt-sensitivity and payload-isolation
     probes (flipping salt byte `514`/`162` changes `.val.2` and `GeomDec`'s strict salt
     while preserving lanes; flipping payload byte `513`/`161` leaves `.val.2` unchanged),
     and proves `parseMerkleKeyM` accepts pinned `546 / 194 / 194` leaves while rejecting
     `Cost2`'s `514 / 162 / 162` leaves as `.other`.
3. **Functional `replayByteTranscriptM` sensitivity probe**:
   - Constructs a valid concrete `(synthPub, synthX, synthClaims, synthStops)` and concrete
     `synthTrace vAff0 vRow4 : Exchange.Trace` on which `replayByteTranscriptM` succeeds and
     returns `some rc`.
   - Proves constructively that:
     (a) modifying ONE digest in `synthTrace` (row-30 affine squeeze `k = 0`, or row-4
         absorption) changes `rc.gCoeff 0` (resp. `rc.roots.secondAns`);
     (b) dropping ONE required entry from `synthTrace` causes `replayByteTranscriptM`,
         `extractFromByteIndexV3M`, and `extractByteCampaignV3M` to return `none`;
     (c) corrupting one magic byte or setting one opening M31 word to `p` causes
         `replayByteTranscriptM` and `extractFromByteIndexV3M` to return `none`.
4. **Trace indexing and digest extraction inside `CostM` with proved costs counted in the bound**:
   - Proves strictly positive lower bounds on every stage (`indexByteTraceM`,
     `replayByteTranscriptM`), exact cost totals (`5,912` ops/entry, `906,120` replay ops,
     `99,014,419,355 < 2^37` per acceptance), and exact delta (`270,771` ops vs
     `perAcceptanceCost3`).
5. **Exact rational check & BCH hypothesis audit**:
   - `#probe_cost3_cones` verifies mechanically that all five headline/composition theorems in
     `Cost3` still take `V2.Sound.BCH25_Theorem_4_6` as an explicit hypothesis rather than
     consuming `BCHLINK`'s proved `v2_proximity`.
   - Proves `1 / 2^96 < RO.factor - 1 < 1 / 2^95` (refuting `XCOST3.md` line 77's claim
     `exact 2^-117.870717`) and proves that `poseidonBound` is strictly unclamped (`< 1`)
     across all proved `Cost3/Security.lean` theorems.
6. **Non-vacuity on real V2 data**:
   - Extends `Cost3/NonVacuity.lean` by proving `indexByteTraceM` also populates `idx.val.merkle`
     with `.leaf pinnedC1Leaf`, `.leaf pinnedC2Leaf`, and `.leaf pinnedFoldLeaf` at indices
     `0, 1, 2`.
-/

namespace V2.Cost3.Referee

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost2.Security V2.Cost2.NonVacuity
open V2.Cost3 V2.Cost3.Security V2.Cost3.NonVacuity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### 1. Metaprogramming environment audit (Checks 1 and 5) -/

section MetaAudit

open Lean Elab Command

private partial def collectCone (env : Environment) (stopAt : NameSet) (followValues : Bool)
    (roots : List Name) : NameSet :=
  let rec go (todo : List Name) (seen : NameSet) : NameSet :=
    match todo with
    | [] => seen
    | n :: rest =>
      if seen.contains n then go rest seen
      else
        let seen' := seen.insert n
        if stopAt.contains n then go rest seen'
        else
          match env.find? n with
          | none => go rest seen'
          | some ci =>
            let fromType := ci.type.getUsedConstants.toList
            let fromVal :=
              if followValues then
                match ci.value? with
                | some v => v.getUsedConstants.toList
                | none => []
              else []
            go (fromType ++ fromVal ++ rest) seen'
  go roots {}

elab "#probe_cost3_cones" : command => do
  let env ← getEnv
  let unscaled : List Name := [`V2.Sound.Geom.v2Layout, `V2.Cost2.decodeLeavesV2M]
  let extractors : List Name := [
    `V2.Cost3.extractFromTrieV3M,
    `V2.Cost3.extractCampaignV3M,
    `V2.Cost3.extractFromByteIndexV3M,
    `V2.Cost3.extractByteCampaignV3M
  ]
  for nm in extractors do
    let cone := collectCone env {} true [nm]
    for bad in unscaled do
      if cone.contains bad then
        throwError "FAIL Check 1: extractor {nm} transitively references {bad}"
    if !cone.contains `V2.Cost3.decodeLeavesV3M then
      throwError "FAIL Check 1: extractor {nm} does not reference decodeLeavesV3M"
  let stopScaled : NameSet := ({} : NameSet).insert `V2.Sound.GeomDec.v2ScaledLayout
  let statements : List Name := [
    `V2.Cost3.v2ScaledCampaignWin,
    `V2.Cost3.v2CostedScaledCampaignWireFailure,
    `V2.Cost3.v2FullByteCampaignFailure,
    `V2.Cost3.v2_costed_scaled_campaign_transform,
    `V2.Cost3.v2_costed_scaled_campaign_byteOracle,
    `V2.Cost3.v2_costed_full_byteOracle,
    `V2.Cost3.Security.byteOracle_security_with_extractor3,
    `V2.Cost3.Security.full_byteOracle_security_with_extractor3
  ]
  for nm in statements do
    let some ci := env.find? nm
      | throwError "Missing declaration {nm}"
    let roots := ci.type.getUsedConstants.toList
    let cone := collectCone env stopScaled true (if nm == `V2.Cost3.v2ScaledCampaignWin ||
        nm == `V2.Cost3.v2CostedScaledCampaignWireFailure ||
        nm == `V2.Cost3.v2FullByteCampaignFailure then [nm] else roots)
    for bad in unscaled do
      if cone.contains bad then
        throwError "FAIL Check 1: statement {nm} references unscaled {bad}"
    if !cone.contains `V2.Sound.GeomDec.v2ScaledLayout then
      throwError "FAIL Check 1: statement {nm} does not reference GeomDec.v2ScaledLayout"
  let bchTargets : List Name := [
    `V2.Cost3.v2_costed_scaled_campaign_transform,
    `V2.Cost3.v2_costed_scaled_campaign_byteOracle,
    `V2.Cost3.v2_costed_full_byteOracle,
    `V2.Cost3.Security.byteOracle_security_with_extractor3,
    `V2.Cost3.Security.full_byteOracle_security_with_extractor3
  ]
  for nm in bchTargets do
    let some ci := env.find? nm
      | throwError "Missing declaration {nm}"
    let direct := ci.type.getUsedConstants
    if !direct.contains `V2.Sound.BCH25_Theorem_4_6 then
      throwError "UNEXPECTED Check 5: {nm} no longer takes BCH25_Theorem_4_6 as a hypothesis"
  logInfo "PASS #probe_cost3_cones: 4/4 extractors clean of v2Layout/decodeLeavesV2M and call decodeLeavesV3M; 8/8 statements use v2ScaledLayout only; 5/5 soundness/composition theorems still take BCH25_Theorem_4_6 as hypothesis."

#probe_cost3_cones

end MetaAudit

/-! ### 2. Check 1: `decodeLeavesV3M` equals `decodeLeavesV2ScaledM` and disagrees with unscaled -/

theorem decodeLeavesV3M_eq_decodeLeavesV2ScaledM (leaves : Leaves Exchange.Bytes) :
    (decodeLeavesV3M v2TableA v2TableB leaves).val =
      (decodeLeavesV2ScaledM v2TableA v2TableB leaves).val ∧
    (decodeLeavesV3M v2TableA v2TableB leaves).cost =
      (decodeLeavesV2ScaledM v2TableA v2TableB leaves).cost := by
  constructor
  · have h3 := decodeLeavesV3M_eq_v2ScaledLayout leaves
    have h2 := V2.Cost2.Referee.decodeLeavesV2ScaledM_eq_v2ScaledLayout leaves
    dsimp only at h3 h2
    cases hv3 : (decodeLeavesV3M v2TableA v2TableB leaves).val with
    | mk b3 m3 hp3 v3 =>
      cases hv2 : (decodeLeavesV2ScaledM v2TableA v2TableB leaves).val with
      | mk b2 m2 hp2 v2 =>
        rw [hv3] at h3; rw [hv2] at h2
        dsimp only at h3 h2
        congr 1
        · funext c j; exact (h3.1 c j).trans (h2.1 c j).symm
        · funext c; exact F5.toF_injective ((h3.2.1 c).trans (h2.2.1 c).symm)
        · funext c h; exact F5.toF_injective ((h3.2.2.1 c h).trans (h2.2.2.1 c h).symm)
        · funext u; exact G10.toG_injective ((h3.2.2.2 u).trans (h2.2.2.2 u).symm)
  · rw [decodeLeavesV3M_cost, decodeLeavesV2ScaledM_cost]

private def pinnedLeaves : Leaves Exchange.Bytes :=
  ⟨fun _ => pinnedC1Leaf, fun _ => pinnedC2Leaf, fun _ => pinnedFoldLeaf⟩

/-- On the pinned leaves (`pinnedC1Leaf`, `pinnedC2Leaf`), `decodeLeavesV3M` genuinely scales
the base, mask, and helper values by `dFactor u s ≠ 1` and strictly disagrees with unscaled
`decodeLeavesV2M`. -/
theorem decodeLeavesV3M_ne_unscaled_on_pinned :
    (decodeLeavesV3M v2TableA v2TableB pinnedLeaves).val.baseWord ((0, 0), 0) 0 ≠
      (decodeLeavesV2M pinnedLeaves).val.baseWord ((0, 0), 0) 0 ∧
    (decodeLeavesV3M v2TableA v2TableB pinnedLeaves).val.maskWord ((0, 0), 0) ≠
      (decodeLeavesV2M pinnedLeaves).val.maskWord ((0, 0), 0) ∧
    (decodeLeavesV3M v2TableA v2TableB pinnedLeaves).val.helperWord ((0, 0), 0) 0 ≠
      (decodeLeavesV2M pinnedLeaves).val.helperWord ((0, 0), 0) 0 := by
  have h3 := decodeLeavesV3M_eq_v2ScaledLayout pinnedLeaves
  have h2 := decodeLeavesV2M_matches_v2Layout pinnedLeaves
  have hd : dFactor (0, 0) 0 ≠ 1 := dFactor_ne_one (0, 0) 0
  have hst := nonvac_pinned_strict_leaves
  -- Base word: via `v2Layout` (no unfolding of `decodeLeavesV2M`!)
  have hb_v2 : (Geom.v2Layout.c1 pinnedC1Leaf 0).1 0 = (7 : M) := by
    have h1 := hst.2.2.2.1
    unfold decodeC1LeafStrict at h1
    split_ifs at h1 with hc
    have hv := congrArg (fun p => (p.1 0).1 0) (Option.some.inj h1)
    dsimp only [pinnedC1Vals] at hv
    exact hv
  have hb_un : (decodeLeavesV2M pinnedLeaves).val.baseWord ((0, 0), 0) 0 = (7 : M) :=
    (h2.1 ((0, 0), 0) 0).trans hb_v2
  have hb_sc : (decodeLeavesV3M v2TableA v2TableB pinnedLeaves).val.baseWord ((0, 0), 0) 0 =
      dFactor (0, 0) 0 * (7 : M) := by
    rw [h3.1 ((0, 0), 0) 0]
    exact congrArg (dFactor (0, 0) 0 * ·) hb_v2
  have hb_ne : (decodeLeavesV3M v2TableA v2TableB pinnedLeaves).val.baseWord ((0, 0), 0) 0 ≠
      (decodeLeavesV2M pinnedLeaves).val.baseWord ((0, 0), 0) 0 := by
    rw [hb_sc, hb_un]
    intro heq
    have h7 : (7 : M) ≠ 0 := by decide
    have hmul : (dFactor (0, 0) 0 - 1) * (7 : M) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact hd (sub_eq_zero.mp h0)
    · exact h7 h0
  -- Mask word: `Geom.decodeFAt pinnedC1Leaf 110 ≠ 0`
  have hm_eq : Geom.decodeFAt pinnedC1Leaf 110 = ((decodeC1LeafM3 pinnedC1Leaf).val.1 0).2.toF := by
    rw [← decodeF5M_toF pinnedC1Leaf 110]
    simp only [decodeC1LeafM3, readByteM, bind_val, mk_pure_val, tabM_val]
    rfl
  have hm_nz : Geom.decodeFAt pinnedC1Leaf 110 ≠ 0 := by
    intro hz
    have hf0 : ((decodeC1LeafM3 pinnedC1Leaf).val.1 0).2.toF = F5.zero.toF := by
      rw [← hm_eq, hz, F5.toF_zero]
    have h0 : ((decodeC1LeafM3 pinnedC1Leaf).val.1 0).2 = F5.zero := F5.toF_injective hf0
    have hc0 : ((decodeC1LeafM3 pinnedC1Leaf).val.1 0).2.toVec 0 = (0 : M) := by rw [h0]; rfl
    rw [hst.2.2.2.2.2.2.2.1] at hc0
    exact (by decide : (11 : M) ≠ 0) hc0
  have hm_ne : (decodeLeavesV3M v2TableA v2TableB pinnedLeaves).val.maskWord ((0, 0), 0) ≠
      (decodeLeavesV2M pinnedLeaves).val.maskWord ((0, 0), 0) := by
    intro heq
    have hf := congrArg F5.toF heq
    rw [h3.2.1 ((0, 0), 0), h2.2.1 ((0, 0), 0)] at hf
    dsimp only [v2ScaledLayout, Geom.v2Layout, pinnedLeaves] at hf
    have hmul : (Geom.bHom (dFactor (0, 0) 0) - 1) * Geom.decodeFAt pinnedC1Leaf 110 = 0 := by
      linear_combination hf
    rcases mul_eq_zero.mp hmul with h0 | h0
    · have hb1 : Geom.bHom (dFactor (0, 0) 0) = Geom.bHom 1 := by
        rw [map_one]; exact sub_eq_zero.mp h0
      exact hd (Geom.bHom.injective hb1)
    · exact hm_nz h0
  -- Helper word: `Geom.decodeFAt pinnedC2Leaf 2 ≠ 0`
  have hh_eq : Geom.decodeFAt pinnedC2Leaf 2 = ((decodeC2LeafM3 pinnedC2Leaf).val.1 0 0).toF := by
    rw [← decodeF5M_toF pinnedC2Leaf 2]
    simp only [decodeC2LeafM3, readByteM, bind_val, mk_pure_val, tabM_val]
    rfl
  have hh_nz : Geom.decodeFAt pinnedC2Leaf 2 ≠ 0 := by
    intro hz
    have hf0 : ((decodeC2LeafM3 pinnedC2Leaf).val.1 0 0).toF = F5.zero.toF := by
      rw [← hh_eq, hz, F5.toF_zero]
    have h0 : ((decodeC2LeafM3 pinnedC2Leaf).val.1 0 0) = F5.zero := F5.toF_injective hf0
    have hc0 : ((decodeC2LeafM3 pinnedC2Leaf).val.1 0 0).toVec 0 = (0 : M) := by rw [h0]; rfl
    rw [hst.2.2.2.2.2.2.2.2.2.1] at hc0
    exact (by decide : (5 : M) ≠ 0) hc0
  have hh_ne : (decodeLeavesV3M v2TableA v2TableB pinnedLeaves).val.helperWord ((0, 0), 0) 0 ≠
      (decodeLeavesV2M pinnedLeaves).val.helperWord ((0, 0), 0) 0 := by
    intro heq
    have hf := congrArg F5.toF heq
    rw [h3.2.2.1 ((0, 0), 0) 0, h2.2.2.1 ((0, 0), 0) 0] at hf
    dsimp only [v2ScaledLayout, Geom.v2Layout, pinnedLeaves] at hf
    have hmul : (Geom.bHom (dFactor (0, 0) 0) - 1) * Geom.decodeFAt pinnedC2Leaf 2 = 0 := by
      linear_combination hf
    rcases mul_eq_zero.mp hmul with h0 | h0
    · have hb1 : Geom.bHom (dFactor (0, 0) 0) = Geom.bHom 1 := by
        rw [map_one]; exact sub_eq_zero.mp h0
      exact hd (Geom.bHom.injective hb1)
    · exact hh_nz h0
  exact ⟨hb_ne, hm_ne, hh_ne⟩

/-! ### 3. Check 2: Pinned `546 / 194 / 194` leaf lengths, salt sensitivity, and `parseMerkleKeyM` -/

def altSaltC1 : Exchange.Bytes := List.ofFn fun i : Fin 32 => (i.val + 99 : ℕ).toUInt8
def altSaltC2 : Exchange.Bytes := List.ofFn fun i : Fin 32 => (i.val + 131 : ℕ).toUInt8
def altSaltFold : Exchange.Bytes := List.ofFn fun i : Fin 32 => (i.val + 163 : ℕ).toUInt8

def altC1Vals : Lane → (Fin 27 → M) × (Fin 5 → M) := fun s =>
  if s.val = 3 then (fun _ => 0, fun k => if k.val = 4 then (1 : M) else 0)
  else pinnedC1Vals s

def altC2Vals : Lane → Fin 2 → Fin 5 → M := fun s h k =>
  if s.val = 3 ∧ h.val = 1 ∧ k.val = 4 then (1 : M) else pinnedC2Vals s h k

def altFoldVals : Lane → Fin 2 → Fin 5 → M := fun s j k =>
  if s.val = 3 ∧ j.val = 1 ∧ k.val = 4 then (1 : M) else pinnedFoldVals s j k

/-- Constructive salt-offset sensitivity and payload-isolation proof against `GeomDec`. -/
theorem salt_offsets_pinned_and_isolated :
    let c1FlipSalt := encodeC1Leaf pinnedC1Vals altSaltC1
    let c1FlipPay  := encodeC1Leaf altC1Vals pinnedSaltC1
    let c2FlipSalt := encodeC2Leaf pinnedC2Vals altSaltC2
    let c2FlipPay  := encodeC2Leaf altC2Vals pinnedSaltC2
    let fFlipSalt  := encodeFoldLeaf pinnedFoldVals altSaltFold
    let fFlipPay   := encodeFoldLeaf altFoldVals pinnedSaltFold
    c1SaltOff = 514 ∧ c2SaltOff = 162 ∧ c1SaltOff + 32 = 546 ∧ c2SaltOff + 32 = 194 ∧
    (decodeC1LeafM3 c1FlipSalt).val.2 = altSaltC1 ∧
    (decodeC1LeafM3 c1FlipSalt).val.2 ≠ (decodeC1LeafM3 pinnedC1Leaf).val.2 ∧
    (decodeC1LeafM3 c1FlipPay).val.2 = pinnedSaltC1 ∧
    (decodeC2LeafM3 c2FlipSalt).val.2 = altSaltC2 ∧
    (decodeC2LeafM3 c2FlipSalt).val.2 ≠ (decodeC2LeafM3 pinnedC2Leaf).val.2 ∧
    (decodeC2LeafM3 c2FlipPay).val.2 = pinnedSaltC2 ∧
    (decodeFoldLeafM3 fFlipSalt).val.2 = altSaltFold ∧
    (decodeFoldLeafM3 fFlipSalt).val.2 ≠ (decodeFoldLeafM3 pinnedFoldLeaf).val.2 ∧
    (decodeFoldLeafM3 fFlipPay).val.2 = pinnedSaltFold := by
  dsimp only
  have ha1 : altSaltC1.length = 32 := List.length_ofFn
  have ha2 : altSaltC2.length = 32 := List.length_ofFn
  have ha3 : altSaltFold.length = 32 := List.length_ofFn
  have hs1 := decodeC1LeafM3_eq_strict _ _ _ (decodeC1LeafStrict_encodeC1Leaf pinnedC1Vals altSaltC1 ha1)
  have hp1 := decodeC1LeafM3_eq_strict _ _ _ (decodeC1LeafStrict_encodeC1Leaf altC1Vals pinnedSaltC1 pinnedSalt_lengths.1)
  have hs2 := decodeC2LeafM3_eq_strict _ _ _ (decodeC2LeafStrict_encodeC2Leaf pinnedC2Vals altSaltC2 ha2)
  have hp2 := decodeC2LeafM3_eq_strict _ _ _ (decodeC2LeafStrict_encodeC2Leaf altC2Vals pinnedSaltC2 pinnedSalt_lengths.2.1)
  have hs3 := decodeFoldLeafM3_eq_strict _ _ _ (decodeFoldLeafStrict_encodeFoldLeaf pinnedFoldVals altSaltFold ha3)
  have hp3 := decodeFoldLeafM3_eq_strict _ _ _ (decodeFoldLeafStrict_encodeFoldLeaf altFoldVals pinnedSaltFold pinnedSalt_lengths.2.2)
  have hst := nonvac_pinned_strict_leaves
  have hne1 : altSaltC1 ≠ pinnedSaltC1 := by
    intro h; have := congrArg (fun l => l[0]?) h; revert this; decide
  have hne2 : altSaltC2 ≠ pinnedSaltC2 := by
    intro h; have := congrArg (fun l => l[0]?) h; revert this; decide
  have hne3 : altSaltFold ≠ pinnedSaltFold := by
    intro h; have := congrArg (fun l => l[0]?) h; revert this; decide
  exact ⟨rfl, rfl, rfl, rfl,
    hs1.2.2.1, by rw [hs1.2.2.1, hst.2.2.2.2.2.2.2.2.1]; exact hne1, hp1.2.2.1,
    hs2.2.1, by rw [hs2.2.1, hst.2.2.2.2.2.2.2.2.2.2.1]; exact hne2, hp2.2.1,
    hs3.2.2.1, by rw [hs3.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hne3, hp3.2.2.1⟩

/-- `parseMerkleKeyM` accepts the pinned `546 / 194 / 194`-byte leaves as `.leaf` and rejects
`Cost2/NonVacuity`'s `514 / 162 / 162`-byte leaves as `.other`. -/
theorem parseMerkleKeyM_pinned_vs_cost2 :
    (parseMerkleKeyM pinnedC1Leaf).val = .leaf pinnedC1Leaf ∧
    (parseMerkleKeyM pinnedC2Leaf).val = .leaf pinnedC2Leaf ∧
    (parseMerkleKeyM pinnedFoldLeaf).val = .leaf pinnedFoldLeaf ∧
    (parseMerkleKeyM realC1Leaf).val = .other realC1Leaf ∧
    (parseMerkleKeyM realC2Leaf).val = .other realC2Leaf ∧
    (parseMerkleKeyM realFoldLeaf).val = .other realFoldLeaf := by
  have hleaf : ∀ x, Exchange.leaf x → (parseMerkleKeyM x).val = .leaf x := fun x hx => by
    have hnb : x ≠ Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34) := by
      intro hb
      have hlen : x.length = 66 := by rw [hb]; simp [Exchange.branch, Exchange.octets]
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hp : Exchange.parse x = .leaf x := by
      unfold Exchange.parse
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnb), ite_eq_left_of_eq_true _ _ (eq_true hx)]
    exact (parseMerkleKeyM_eq_leaf x x).mpr hp
  have hother : ∀ x, x.length ≠ 66 → x.length ≠ 546 → x.length ≠ 194 →
      (parseMerkleKeyM x).val = .other x := by
    intro x h66 h546 h194
    unfold parseMerkleKeyM
    rw [bind_val, bind_val, bind_val, bind_val, bind_val]
    have hc1 : ¬ (x.length = 66 ∧ (readByteM x 0).val = 0x52 ∧ (readByteM x 1).val = 2) :=
      fun h => h66 h.1
    have hc2 : ¬ ((x.length = 546 ∧ (readByteM x 0).val = 0x10 ∧ (readByteM x 1).val = 0x71) ∨
        (x.length = 194 ∧ (readByteM x 0).val = 0x10 ∧
          ((readByteM x 1).val = 0xf1 ∨ (readByteM x 1).val = 0x72))) := by
      rintro (h | h)
      · exact h546 h.1
      · exact h194 h.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2)]
    rfl
  exact ⟨hleaf _ pinnedLeaf_valid_tags.1, hleaf _ pinnedLeaf_valid_tags.2.1,
    hleaf _ pinnedLeaf_valid_tags.2.2,
    hother realC1Leaf (by rw [realLeaf_lengths.1]; decide) (by rw [realLeaf_lengths.1]; decide)
      (by rw [realLeaf_lengths.1]; decide),
    hother realC2Leaf (by rw [realLeaf_lengths.2.1]; decide) (by rw [realLeaf_lengths.2.1]; decide)
      (by rw [realLeaf_lengths.2.1]; decide),
    hother realFoldLeaf (by rw [realLeaf_lengths.2.2]; decide) (by rw [realLeaf_lengths.2.2]; decide)
      (by rw [realLeaf_lengths.2.2]; decide)⟩

/-! ### 4. Check 3: Functional `replayByteTranscriptM` constructive sensitivity probe -/

section FunctionalReplay

private def synthPub : Exchange.Bytes := List.replicate 2037 0
private def synthClaims : Exchange.Bytes := List.replicate 80 0
private def synthStops : Exchange.Strict.Sequential.Stops := ⟨fun _ => 0, 0⟩

private def synthHeaderByte (i : ℕ) : UInt8 :=
  match (List.range 28).find? fun r =>
      decide (Exchange.Strict.Sequential.recordOffset r ≤ i ∧
        i < Exchange.Strict.Sequential.recordOffset r + 5) with
  | none => 0
  | some r =>
    match Exchange.shape r with
    | some (tag, n) => (tag ++ Exchange.le32 n)[i - Exchange.Strict.Sequential.recordOffset r]?.getD 0
    | none => 0

private def synthProofByte (i : ℕ) : UInt8 :=
  if i < 16 then magicPrefix[i]?.getD 0
  else if 48 ≤ i ∧ i < 5640 then synthHeaderByte i
  else 0

private def synthX : Exchange.Bytes := List.ofFn fun i : Fin 65372 => synthProofByte i.val

private theorem synthX_length : synthX.length = 65372 := by
  rw [synthX, List.length_ofFn]

private theorem synthX_getElem (i : ℕ) (hi : i < 65372) :
    synthX[i]'(by rw [synthX_length]; exact hi) = synthProofByte i := by
  simp only [synthX, List.getElem_ofFn]

attribute [local irreducible] synthX

private theorem synthProofByte_zero_ge_5640 (i : ℕ) (hi : 5640 ≤ i) : synthProofByte i = 0 := by
  unfold synthProofByte
  have h1 : ¬ (i < 16) := by omega
  have h2 : ¬ (48 ≤ i ∧ i < 5640) := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

private theorem slice_zeros_of_ge_5640 (off n : ℕ) (h1 : 5640 ≤ off) (h2 : off + n ≤ 65372) :
    Exchange.Strict.Sequential.slice synthX off n = List.replicate n 0 := by
  apply List.ext_getElem
  · simp [Exchange.Strict.Sequential.slice, synthX_length]; omega
  · intro k hk1 hk2
    have hkn : k < n := by simp at hk2; exact hk2
    simp only [Exchange.Strict.Sequential.slice, List.getElem_take, List.getElem_drop,
      List.getElem_replicate]
    rw [synthX_getElem (off + k) (by omega), synthProofByte_zero_ge_5640 (off + k) (by omega)]

private theorem wordsOK_replicate_zero (n : ℕ) :
    Exchange.Strict.Sequential.wordsOK (List.replicate n 0) n := by
  refine ⟨List.length_replicate, fun i _ => ?_⟩
  unfold Exchange.Payload.word
  have hget : ∀ m : ℕ, (List.replicate n (0 : UInt8))[m]?.getD 0 = 0 := by
    intro m
    by_cases hm : m < n
    · rw [List.getElem?_eq_getElem (by simp [hm]), List.getElem_replicate, Option.getD_some]
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
  rw [hget, hget, hget, hget]
  decide

private theorem synthX_format : Exchange.Strict.Sequential.format synthX := by
  refine ⟨synthX_length, ?_, fun i hi => ?_⟩
  · have hmagic : "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 = magicPrefix := by
      decide
    rw [hmagic]
    apply List.ext_getElem
    · simp [synthX_length, magicPrefix]
    · intro k hk1 hk2
      have hk16 : k < 16 := by simp [magicPrefix] at hk2; exact hk2
      rw [List.getElem_take, synthX_getElem k (by omega)]
      simp only [synthProofByte, hk16, ↓reduceIte]
      rw [List.getElem?_eq_getElem hk2, Option.getD_some]
  · refine ⟨?_, ?_⟩
    · rw [slice_zeros_of_ge_5640 (12952 + 928 * i) 672 (by omega) (by omega)]
      exact wordsOK_replicate_zero 672
    · rw [slice_zeros_of_ge_5640 (12952 + 928 * i + 736) 160 (by omega) (by omega)]
      exact wordsOK_replicate_zero 160

private theorem synth_checkFormat_true : (checkFormatM synthPub synthX).val = true :=
  (checkFormatM_val_eq_true synthPub synthX).mpr ⟨List.length_replicate, synthX_format⟩

private def synthHdr (r : ℕ) : Exchange.Bytes :=
  match Exchange.shape r with
  | some (tag, n) => tag ++ Exchange.le32 n
  | none => []

private def synthLen (r : ℕ) : ℕ :=
  match Exchange.shape r with
  | some (_, n) => n
  | none => 0

private def synthFrame (r : ℕ) : Exchange.Bytes :=
  [0, (160 + r).toUInt8] ++ synthHdr r ++ List.replicate (synthLen r) 0

private theorem synthHeaderByte_at_rec :
    ∀ r : Fin 28, ∀ k : Fin 5,
      synthHeaderByte (Exchange.Strict.Sequential.recordOffset r.val + k.val) =
        (synthHdr r.val)[k.val]?.getD 0 := by
  intro r k
  have hrec_inc : ∀ a : Fin 27,
      Exchange.Strict.Sequential.recordOffset a.val + 5 ≤
        Exchange.Strict.Sequential.recordOffset (a.val + 1) := by decide
  have hlt_mono : ∀ a b : ℕ, a < b → b < 28 →
      Exchange.Strict.Sequential.recordOffset a + 5 ≤
        Exchange.Strict.Sequential.recordOffset b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ m ih =>
      have hm := hrec_inc ⟨m, by omega⟩
      dsimp only at hm
      by_cases ham : a = m
      · subst ham; exact hm
      · exact le_trans (ih (by omega) (by omega)) (by omega)
  have hfind : ((List.range 28).find? fun r' =>
      decide (Exchange.Strict.Sequential.recordOffset r' ≤
        Exchange.Strict.Sequential.recordOffset r.val + k.val ∧
        Exchange.Strict.Sequential.recordOffset r.val + k.val <
        Exchange.Strict.Sequential.recordOffset r' + 5)) = some r.val := by
    cases hf : ((List.range 28).find? fun r' =>
        decide (Exchange.Strict.Sequential.recordOffset r' ≤
          Exchange.Strict.Sequential.recordOffset r.val + k.val ∧
          Exchange.Strict.Sequential.recordOffset r.val + k.val <
          Exchange.Strict.Sequential.recordOffset r' + 5)) with
    | none =>
      have hn := List.find?_eq_none.mp hf r.val (List.mem_range.mpr r.isLt)
      simp only [decide_eq_true_eq] at hn
      exact absurd ⟨Nat.le_add_right _ _, by omega⟩ hn
    | some r' =>
      have hr'_lt : r' < 28 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hp := decide_eq_true_eq.mp (List.find?_some (p := fun r' =>
        decide (Exchange.Strict.Sequential.recordOffset r' ≤
          Exchange.Strict.Sequential.recordOffset r.val + k.val ∧
          Exchange.Strict.Sequential.recordOffset r.val + k.val <
          Exchange.Strict.Sequential.recordOffset r' + 5)) hf)
      have heq : r' = r.val := by
        rcases lt_trichotomy r' r.val with h1 | h2 | h3
        · have := hlt_mono r' r.val h1 r.isLt; omega
        · exact h2
        · have := hlt_mono r.val r' h3 hr'_lt; omega
      rw [heq]
  unfold synthHeaderByte synthHdr
  rw [hfind]
  dsimp only
  rw [Nat.add_sub_cancel_left]
  cases Exchange.shape r.val <;> rfl

private theorem synthHeaderByte_zero_on_payload :
    ∀ r : Fin 28, ∀ k : ℕ, k < synthLen r.val →
      synthHeaderByte (Exchange.Strict.Sequential.recordOffset r.val + 5 + k) = 0 := by
  intro r k hk
  have hstep : ∀ a : Fin 27,
      Exchange.Strict.Sequential.recordOffset a.val + 5 + synthLen a.val =
        Exchange.Strict.Sequential.recordOffset (a.val + 1) := by decide
  have hmono : ∀ a b : ℕ, a < b → b < 28 →
      Exchange.Strict.Sequential.recordOffset a + 5 + synthLen a ≤
        Exchange.Strict.Sequential.recordOffset b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ m ih =>
      have hm := hstep ⟨m, by omega⟩
      dsimp only at hm
      by_cases ham : a = m
      · subst ham; exact le_of_eq hm
      · have := ih (by omega) (by omega); omega
  have hmono5 : ∀ a b : ℕ, a ≤ b → b < 28 →
      Exchange.Strict.Sequential.recordOffset a ≤ Exchange.Strict.Sequential.recordOffset b := by
    intro a b hab hb
    by_cases heq : a = b
    · subst heq; exact le_refl _
    · have := hmono a b (by omega) hb; omega
  unfold synthHeaderByte
  have hnone : ((List.range 28).find? fun r' =>
      decide (Exchange.Strict.Sequential.recordOffset r' ≤
        Exchange.Strict.Sequential.recordOffset r.val + 5 + k ∧
        Exchange.Strict.Sequential.recordOffset r.val + 5 + k <
        Exchange.Strict.Sequential.recordOffset r' + 5)) = none := by
    rw [List.find?_eq_none]
    intro r' hr'
    have hr'lt : r' < 28 := List.mem_range.mp hr'
    simp only [decide_eq_true_eq]
    by_cases hle : r' ≤ r.val
    · have := hmono5 r' r.val hle r.isLt; omega
    · have := hmono r.val r' (by omega) hr'lt; omega
  rw [hnone]

private theorem synthX_slice_hdr (r : ℕ) (hr : r ≤ 27) :
    Exchange.Strict.Sequential.slice synthX (Exchange.Strict.Sequential.recordOffset r) 5 =
      synthHdr r := by
  have hlo : 48 ≤ Exchange.Strict.Sequential.recordOffset r := by
    unfold Exchange.Strict.Sequential.recordOffset; omega
  have hhi : Exchange.Strict.Sequential.recordOffset r + 5 ≤ 5640 := by
    have : ∀ a : Fin 28, Exchange.Strict.Sequential.recordOffset a.val + 5 ≤ 5640 := by decide
    exact this ⟨r, by omega⟩
  have hlen : (synthHdr r).length = 5 := by
    have : ∀ a : Fin 28, (synthHdr a.val).length = 5 := by decide
    exact this ⟨r, by omega⟩
  apply List.ext_getElem
  · simp [Exchange.Strict.Sequential.slice, synthX_length, hlen]; omega
  · intro k hk1 hk2
    have hk5 : k < 5 := by omega
    simp only [Exchange.Strict.Sequential.slice, List.getElem_take, List.getElem_drop]
    rw [synthX_getElem _ (by omega)]
    have hnot16 : ¬ (Exchange.Strict.Sequential.recordOffset r + k < 16) := by omega
    have hin : 48 ≤ Exchange.Strict.Sequential.recordOffset r + k ∧
        Exchange.Strict.Sequential.recordOffset r + k < 5640 := by omega
    simp only [synthProofByte, hnot16, ↓reduceIte, hin, and_self]
    have hhb := synthHeaderByte_at_rec ⟨r, by omega⟩ ⟨k, hk5⟩
    dsimp only at hhb
    rw [hhb, List.getElem?_eq_getElem hk2, Option.getD_some]

private theorem pieces_eq_of_gt27 (x claims : Exchange.Bytes) :
    Exchange.Strict.Sequential.pieces x claims 30 (synthLen 30) = Exchange.Strict.Sequential.slice x 8040 1800 ∧
    Exchange.Strict.Sequential.pieces x claims 31 (synthLen 31) = Exchange.Strict.Sequential.slice x 9840 40 ∧
    Exchange.Strict.Sequential.pieces x claims 32 (synthLen 32) = Exchange.Strict.Sequential.slice x 9880 240 ∧
    Exchange.Strict.Sequential.pieces x claims 33 (synthLen 33) = Exchange.Strict.Sequential.slice x 10120 272 ∧
    Exchange.Strict.Sequential.pieces x claims 34 (synthLen 34) = Exchange.Strict.Sequential.slice x 10392 2560 ∧
    Exchange.Strict.Sequential.pieces x claims 35 (synthLen 35) = [] ∧
    Exchange.Strict.Sequential.pieces x claims 49 (synthLen 49) = claims ∧
    Exchange.Strict.Sequential.pieces x claims 50 (synthLen 50) = Exchange.Strict.Sequential.slice x 64472 80 ∧
    Exchange.Strict.Sequential.pieces x claims 51 (synthLen 51) = Exchange.Strict.Sequential.slice x 64552 80 ∧
    Exchange.Strict.Sequential.pieces x claims 52 (synthLen 52) = Exchange.Strict.Sequential.slice x 64632 80 ∧
    Exchange.Strict.Sequential.pieces x claims 53 (synthLen 53) = Exchange.Strict.Sequential.slice x 64712 80 ∧
    Exchange.Strict.Sequential.pieces x claims 54 (synthLen 54) = Exchange.Strict.Sequential.slice x 64792 80 ∧
    Exchange.Strict.Sequential.pieces x claims 55 (synthLen 55) = Exchange.Strict.Sequential.slice x 64872 80 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem synth_pieces_zero (r : ℕ) (hr : r ∈ Exchange.Strict.Sequential.rows) :
    Exchange.Strict.Sequential.pieces synthX synthClaims r (synthLen r) =
      List.replicate (synthLen r) 0 := by
  by_cases h27 : r ≤ 27
  · unfold Exchange.Strict.Sequential.pieces
    rw [ite_eq_left_of_eq_true _ _ (eq_true h27)]
    have hlo : 48 ≤ Exchange.Strict.Sequential.recordOffset r + 5 := by
      unfold Exchange.Strict.Sequential.recordOffset; omega
    have hhi : Exchange.Strict.Sequential.recordOffset r + 5 + synthLen r ≤ 8040 := by
      have : ∀ a : Fin 28, Exchange.Strict.Sequential.recordOffset a.val + 5 + synthLen a.val ≤ 8040 := by
        decide
      exact this ⟨r, by omega⟩
    apply List.ext_getElem
    · simp [Exchange.Strict.Sequential.slice, synthX_length]; omega
    · intro k hk1 hk2
      have hk : k < synthLen r := by simp at hk2; exact hk2
      simp only [Exchange.Strict.Sequential.slice, List.getElem_take, List.getElem_drop,
        List.getElem_replicate]
      rw [synthX_getElem _ (by omega)]
      by_cases h5640 : Exchange.Strict.Sequential.recordOffset r + 5 + k < 5640
      · have hnot16 : ¬ (Exchange.Strict.Sequential.recordOffset r + 5 + k < 16) := by omega
        have hin : 48 ≤ Exchange.Strict.Sequential.recordOffset r + 5 + k ∧
            Exchange.Strict.Sequential.recordOffset r + 5 + k < 5640 := by omega
        simp only [synthProofByte, hnot16, ↓reduceIte, hin, and_self]
        exact synthHeaderByte_zero_on_payload ⟨r, by omega⟩ k hk
      · exact synthProofByte_zero_ge_5640 _ (by omega)
  · have hcases : r = 30 ∨ r = 31 ∨ r = 32 ∨ r = 33 ∨ r = 34 ∨ r = 35 ∨
        r = 49 ∨ r = 50 ∨ r = 51 ∨ r = 52 ∨ r = 53 ∨ r = 54 ∨ r = 55 := by
      have : ∀ x ∈ Exchange.Strict.Sequential.rows, x ≤ 27 ∨
          x = 30 ∨ x = 31 ∨ x = 32 ∨ x = 33 ∨ x = 34 ∨ x = 35 ∨
          x = 49 ∨ x = 50 ∨ x = 51 ∨ x = 52 ∨ x = 53 ∨ x = 54 ∨ x = 55 := by decide
      rcases this r hr with hle | hrest
      · exact absurd hle h27
      · exact hrest
    obtain ⟨h30, h31, h32, h33, h34, h35, h49, h50, h51, h52, h53, h54, h55⟩ :=
      pieces_eq_of_gt27 synthX synthClaims
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h30, show synthLen 30 = 1800 from rfl]; exact slice_zeros_of_ge_5640 8040 1800 (by decide) (by decide)
    · rw [h31, show synthLen 31 = 40 from rfl]; exact slice_zeros_of_ge_5640 9840 40 (by decide) (by decide)
    · rw [h32, show synthLen 32 = 240 from rfl]; exact slice_zeros_of_ge_5640 9880 240 (by decide) (by decide)
    · rw [h33, show synthLen 33 = 272 from rfl]; exact slice_zeros_of_ge_5640 10120 272 (by decide) (by decide)
    · rw [h34, show synthLen 34 = 2560 from rfl]; exact slice_zeros_of_ge_5640 10392 2560 (by decide) (by decide)
    · rw [h35, show synthLen 35 = 0 from rfl]; rfl
    · rw [h49, show synthLen 49 = 80 from rfl]; rfl
    · rw [h50, show synthLen 50 = 80 from rfl]; exact slice_zeros_of_ge_5640 64472 80 (by decide) (by decide)
    · rw [h51, show synthLen 51 = 80 from rfl]; exact slice_zeros_of_ge_5640 64552 80 (by decide) (by decide)
    · rw [h52, show synthLen 52 = 80 from rfl]; exact slice_zeros_of_ge_5640 64632 80 (by decide) (by decide)
    · rw [h53, show synthLen 53 = 80 from rfl]; exact slice_zeros_of_ge_5640 64712 80 (by decide) (by decide)
    · rw [h54, show synthLen 54 = 80 from rfl]; exact slice_zeros_of_ge_5640 64792 80 (by decide) (by decide)
    · rw [h55, show synthLen 55 = 80 from rfl]; exact slice_zeros_of_ge_5640 64872 80 (by decide) (by decide)

private theorem synth_frameBytesM (r : ℕ) (hr : r ∈ Exchange.Strict.Sequential.rows) :
    (frameBytesM synthX synthClaims r).val = some (synthFrame r) := by
  rw [frameBytesM_val]
  have hsh : ∃ tag, Exchange.shape r = some (tag, synthLen r) := by
    have : ∀ r ∈ Exchange.Strict.Sequential.rows, (Exchange.shape r).isSome := by decide
    obtain ⟨⟨tag, n⟩, h⟩ := Option.isSome_iff_exists.mp (this r hr)
    exact ⟨tag, by simp [synthLen, h]⟩
  obtain ⟨tag, htag⟩ := hsh
  have hhdr : synthHdr r = tag ++ Exchange.le32 (synthLen r) := by
    simp [synthHdr, htag]
  unfold Exchange.Strict.Sequential.frameBytes
  rw [htag]
  simp only [Option.bind_eq_bind, Option.bind_some, synth_pieces_zero r hr]
  have hc : (r ≤ 27 → Exchange.Strict.Sequential.slice synthX
        (Exchange.Strict.Sequential.recordOffset r) 5 = tag ++ Exchange.le32 (synthLen r)) ∧
      (List.replicate (synthLen r) (0 : UInt8)).length = synthLen r ∧
      (r ≠ 4 → if r = 33 then
        Exchange.Strict.Sequential.wordsOK ((List.replicate (synthLen r) (0 : UInt8)).drop 32) 240
       else Exchange.Strict.Sequential.wordsOK (List.replicate (synthLen r) (0 : UInt8)) (synthLen r)) := by
    refine ⟨fun h27 => (synthX_slice_hdr r h27).trans hhdr, List.length_replicate, fun _ => ?_⟩
    split_ifs with h33
    · subst h33
      have hdrop : (List.replicate (synthLen 33) (0 : UInt8)).drop 32 = List.replicate 240 0 := by
        rw [show synthLen 33 = 272 from rfl, List.drop_replicate]
      rw [hdrop]; exact wordsOK_replicate_zero 240
    · exact wordsOK_replicate_zero (synthLen r)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc), synthFrame, hhdr]

/-- Wide injectivity helper for `v2Digest` (avoids `Fin.ofNat radix` kernel unfolding). -/
private theorem v2Digest_val_wide {k : ℕ} (hk : k < 2000) : (v2Digest k).val = k + 1 := by
  unfold v2Digest radix
  exact Nat.mod_eq_of_lt (by omega)

private theorem v2Digest_inj_wide {j k : ℕ} (hj : j < 2000) (hk : k < 2000)
    (h : v2Digest j = v2Digest k) : j = k := by
  have hv := congrArg Fin.val h
  rw [v2Digest_val_wide hj, v2Digest_val_wide hk] at hv
  omega

/-- Concrete deterministic digests per transcript row. -/
private def dInit : Digest := v2Digest 0
private def dAbs (vRow4 : Digest) (r : ℕ) : Digest :=
  if r = 4 then vRow4 else v2Digest (100 + r)
private def dAdv (r : ℕ) : Digest := v2Digest (200 + r)
private def dRes : Digest := v2Digest 300
private def dZero : Digest := v2Digest 999

private theorem dAbs_val_of_ne4 (vRow4 : Digest) (r : ℕ) (h4 : r ≠ 4) (hr : r < 56) :
    (dAbs vRow4 r).val = 100 + r + 1 := by
  simp only [dAbs, h4, ↓reduceIte]
  exact v2Digest_val_wide (by omega)

private def prevId (r : ℕ) : ℕ :=
  if r = 0 then 0
  else if r ≤ 27 then 200 + (r - 1)
  else if r = 30 then 300
  else if r ≤ 35 then 200 + (r - 1)
  else if r = 49 then 200 + 35
  else 200 + (r - 1)

private def prevState (r : ℕ) : Digest := v2Digest (prevId r)

private def synthKey0 : Exchange.Bytes :=
  Exchange.header ++ synthPub ++ Exchange.Strict.Sequential.slice synthX 16 32

private noncomputable def rowKeys (vRow4 : Digest) (r : ℕ) : List Exchange.Bytes :=
  let absKey := Exchange.octets (prevState r) ++ synthFrame r
  let st := Exchange.octets (dAbs vRow4 r)
  let sqKeys : List Exchange.Bytes :=
    if r = 34 then [st ++ [1], st ++ [2]]
    else if r = 27 then
      [st ++ [1, 0, 0], st ++ [1, 1, 0], st ++ [1, 2, 0],
       st ++ [2, 0, 0, 0], Exchange.reseed ++ Exchange.octets (dAdv 27)]
    else if r = 30 then
      (List.ofFn fun k : Fin 58 =>
        st ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) ++ [st ++ [2]]
    else if r = 32 ∨ r = 33 then
      [st ++ [1, 0], st ++ [1, 1], st ++ [2]]
    else
      [st ++ [1], st ++ [2]]
  absKey :: sqKeys

private noncomputable def synthAllKeys (vRow4 : Digest) : List Exchange.Bytes :=
  synthKey0 :: (Exchange.Strict.Sequential.rows.map (rowKeys vRow4)).flatten

private noncomputable def synthAns (vAff0 vRow4 : Digest) (k : Exchange.Bytes) : Digest :=
  if k = synthKey0 then dInit
  else if k = Exchange.octets (dAbs vRow4 30) ++ [1, 1, 0] then vAff0
  else if k = Exchange.reseed ++ Exchange.octets (dAdv 27) then dRes
  else if k.length ≤ 36 then
    if k[32]? = some 2 then
      match Exchange.Strict.Sequential.rows.find? fun r => k.take 32 == Exchange.octets (dAbs vRow4 r) with
      | some r => dAdv r
      | none => dZero
    else dZero
  else if k[33]? = some (160 + 4 : ℕ).toUInt8 then vRow4
  else v2Digest (100 + ((k[33]?.getD 0).toNat - 160))

/-- Concrete synthetic raw byte-oracle trace parameterised by the row-30 affine squeeze digest
`vAff0` and the row-4 absorption digest `vRow4`. -/
noncomputable def synthTrace (vAff0 vRow4 : Digest) : Exchange.Trace :=
  (synthAllKeys vRow4).map fun k => (k, synthAns vAff0 vRow4 k)

private theorem lookup_map_pair {α β : Type} [BEq α] [LawfulBEq α]
    (L : List α) (f : α → β) (k : α) (hk : k ∈ L) :
    (L.map fun x => (x, f x)).lookup k = some (f k) := by
  induction L with
  | nil => simp at hk
  | cons a as ih =>
    simp only [List.map_cons, List.lookup]
    by_cases hka : k = a
    · subst hka; simp
    · rw [beq_false_of_ne hka]
      rcases List.mem_cons.mp hk with heq | htl
      · exact absurd heq hka
      · exact ih htl

private theorem lookup_filter_drop {α β : Type} [BEq α] [LawfulBEq α]
    (z : List (α × β)) (kDrop : α) :
    (z.filter fun p => p.1 != kDrop).lookup kDrop = none := by
  induction z with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.filter_cons]
    by_cases h : a = kDrop
    · subst h; simp [ih]
    · have hne : (a != kDrop) = true := bne_iff_ne.mpr h
      rw [hne]; simp only [↓reduceIte, List.lookup, beq_false_of_ne (Ne.symm h)]; exact ih

private theorem octets_len (d : Digest) : (Exchange.octets d).length = 32 := by
  unfold Exchange.octets; exact List.length_ofFn

private theorem octets_inj {d₁ d₂ : Digest} (h : Exchange.octets d₁ = Exchange.octets d₂) :
    d₁ = d₂ := by
  apply (finFunctionFinEquiv (m := 256) (n := 32)).symm.injective
  funext j
  have hj := congrArg (fun l => l[j.val]?) h
  rw [List.getElem?_eq_getElem (by rw [octets_len]; exact j.isLt),
      List.getElem?_eq_getElem (by rw [octets_len]; exact j.isLt)] at hj
  simp only [Exchange.octets, List.getElem_ofFn, Option.some.injEq] at hj
  have hnat := congrArg UInt8.toNat hj
  simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at hnat
  rw [Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm d₁ j).isLt,
      Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm d₂ j).isLt] at hnat
  exact Fin.ext hnat

private theorem synthKey0_len : synthKey0.length = 2139 := by
  have hh : Exchange.header.length = 70 := by decide
  have hp : synthPub.length = 2037 := List.length_replicate
  have hs : (Exchange.Strict.Sequential.slice synthX 16 32).length = 32 := by
    simp [Exchange.Strict.Sequential.slice, synthX_length]
  simp [synthKey0, hh, hp, hs]

private theorem reseedKey_len : (Exchange.reseed ++ Exchange.octets (dAdv 27)).length = 66 := by
  have hr : Exchange.reseed.length = 34 := by decide
  rw [List.length_append, hr, octets_len]

private theorem synthFrame_length (r : ℕ) :
    (synthFrame r).length = 2 + (synthHdr r).length + synthLen r := by
  simp only [synthFrame, List.length_append, List.length_cons, List.length_nil, List.length_replicate]

private theorem synthFrame_len_bounds (r : ℕ) (hr : r ∈ Exchange.Strict.Sequential.rows) :
    6 ≤ (synthFrame r).length ∧ (synthFrame r).length ≤ 2566 ∧
    (synthFrame r).length ≠ 34 ∧ (synthFrame r).length ≠ 2107 := by
  rw [synthFrame_length]
  have : ∀ r ∈ Exchange.Strict.Sequential.rows,
      6 ≤ 2 + (synthHdr r).length + synthLen r ∧
      2 + (synthHdr r).length + synthLen r ≤ 2566 ∧
      2 + (synthHdr r).length + synthLen r ≠ 34 ∧
      2 + (synthHdr r).length + synthLen r ≠ 2107 := by decide
  exact this r hr

private theorem row_lt_56 (r : ℕ) (hr : r ∈ Exchange.Strict.Sequential.rows) : r < 56 := by
  have : ∀ x ∈ Exchange.Strict.Sequential.rows, x < 56 := by decide
  exact this r hr

private theorem dAbs_inj_on_rows (vRow4 : Digest) (hv4 : 200 ≤ vRow4.val)
    (r r' : ℕ) (hr : r ∈ Exchange.Strict.Sequential.rows) (hr' : r' ∈ Exchange.Strict.Sequential.rows)
    (heq : dAbs vRow4 r = dAbs vRow4 r') : r = r' := by
  have hr_lt := row_lt_56 r hr
  have hr'_lt := row_lt_56 r' hr'
  by_cases h1 : r = 4 <;> by_cases h2 : r' = 4
  · omega
  · have hv := congrArg Fin.val heq
    rw [dAbs_val_of_ne4 vRow4 r' h2 hr'_lt] at hv
    simp only [dAbs, h1, ↓reduceIte] at hv; omega
  · have hv := congrArg Fin.val heq
    rw [dAbs_val_of_ne4 vRow4 r h1 hr_lt] at hv
    simp only [dAbs, h2, ↓reduceIte] at hv; omega
  · have hv := congrArg Fin.val heq
    rw [dAbs_val_of_ne4 vRow4 r h1 hr_lt, dAbs_val_of_ne4 vRow4 r' h2 hr'_lt] at hv; omega

private theorem find_octets_row (vRow4 : Digest) (hv4 : 200 ≤ vRow4.val)
    (r : ℕ) (hr : r ∈ Exchange.Strict.Sequential.rows) :
    (Exchange.Strict.Sequential.rows.find? fun r' =>
      Exchange.octets (dAbs vRow4 r) == Exchange.octets (dAbs vRow4 r')) = some r := by
  cases hf : (Exchange.Strict.Sequential.rows.find? fun r' =>
      Exchange.octets (dAbs vRow4 r) == Exchange.octets (dAbs vRow4 r')) with
  | none =>
    have hnone := List.find?_eq_none.mp hf r hr
    simp at hnone
  | some r' =>
    have hr'_mem := List.mem_of_find?_eq_some hf
    have hr'_eq : dAbs vRow4 r = dAbs vRow4 r' := by
      have hp := List.find?_some (p := fun r' =>
        Exchange.octets (dAbs vRow4 r) == Exchange.octets (dAbs vRow4 r')) hf
      exact octets_inj (beq_iff_eq.mp hp)
    have heq := dAbs_inj_on_rows vRow4 hv4 r r' hr hr'_mem hr'_eq
    subst heq; rfl

private theorem synthAns_key0 (vAff0 vRow4 : Digest) :
    synthAns vAff0 vRow4 synthKey0 = dInit := by
  unfold synthAns; exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

private theorem synthAns_abs (vAff0 vRow4 : Digest) (r : ℕ)
    (hr : r ∈ Exchange.Strict.Sequential.rows) :
    synthAns vAff0 vRow4 (Exchange.octets (prevState r) ++ synthFrame r) = dAbs vRow4 r := by
  have ⟨h6, _, h34, h2107⟩ := synthFrame_len_bounds r hr
  have hlen : (Exchange.octets (prevState r) ++ synthFrame r).length = 32 + (synthFrame r).length := by
    rw [List.length_append, octets_len]
  have hne0 : Exchange.octets (prevState r) ++ synthFrame r ≠ synthKey0 := by
    intro h; have := congrArg List.length h; rw [hlen, synthKey0_len] at this; omega
  have hneAff : Exchange.octets (prevState r) ++ synthFrame r ≠
      Exchange.octets (dAbs vRow4 30) ++ [1, 1, 0] := by
    intro h; have := congrArg List.length h; rw [hlen, List.length_append, octets_len] at this
    simp at this; omega
  have hneRes : Exchange.octets (prevState r) ++ synthFrame r ≠
      Exchange.reseed ++ Exchange.octets (dAdv 27) := by
    intro h; have := congrArg List.length h; rw [hlen, reseedKey_len] at this; omega
  have hnot36 : ¬ (Exchange.octets (prevState r) ++ synthFrame r).length ≤ 36 := by omega
  have hb33 : (Exchange.octets (prevState r) ++ synthFrame r)[33]? = some (160 + r).toUInt8 := by
    rw [List.getElem?_append_right (by rw [octets_len]; omega), octets_len]
    rfl
  unfold synthAns
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
      ite_eq_right_of_eq_false _ _ (eq_false hneAff),
      ite_eq_right_of_eq_false _ _ (eq_false hneRes),
      ite_eq_right_of_eq_false _ _ (eq_false hnot36), hb33]
  have hr56 := row_lt_56 r hr
  by_cases h4 : r = 4
  · subst h4; simp [dAbs]
  · have hne4 : (160 + r).toUInt8 ≠ (160 + 4 : ℕ).toUInt8 := by
      intro h
      have hn := congrArg UInt8.toNat h
      simp [UInt8.toNat_ofNat'] at hn
      omega
    simp only [Option.some.injEq, hne4, ↓reduceIte, Option.getD_some, dAbs, h4]
    have hnat : (160 + r).toUInt8.toNat - 160 = r := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    rw [hnat]

private theorem synthAns_adv (vAff0 vRow4 : Digest) (hv4 : 200 ≤ vRow4.val)
    (r : ℕ) (hr : r ∈ Exchange.Strict.Sequential.rows) (tail : Exchange.Bytes)
    (htlen : tail.length ≤ 3) :
    synthAns vAff0 vRow4 (Exchange.octets (dAbs vRow4 r) ++ (2 :: tail)) = dAdv r := by
  set k := Exchange.octets (dAbs vRow4 r) ++ (2 :: tail)
  have hlen : k.length = 33 + tail.length := by
    simp [k, octets_len]; omega
  have hne0 : k ≠ synthKey0 := by
    intro h; have := congrArg List.length h; rw [hlen, synthKey0_len] at this; omega
  have h32_k : k[32]? = some 2 := by
    show (Exchange.octets (dAbs vRow4 r) ++ (2 :: tail))[32]? = some 2
    rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]
    rfl
  have hneAff : k ≠ Exchange.octets (dAbs vRow4 30) ++ [1, 1, 0] := by
    intro h
    have hb := congrArg (fun l => l[32]?) h
    rw [h32_k, List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self] at hb
    exact (by decide : some (2 : UInt8) ≠ some 1) hb
  have hneRes : k ≠ Exchange.reseed ++ Exchange.octets (dAdv 27) := by
    intro h; have := congrArg List.length h; rw [hlen, reseedKey_len] at this; omega
  have hle36 : k.length ≤ 36 := by omega
  have htake : k.take 32 = Exchange.octets (dAbs vRow4 r) :=
    List.take_left' (octets_len (dAbs vRow4 r))
  unfold synthAns
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
      ite_eq_right_of_eq_false _ _ (eq_false hneAff),
      ite_eq_right_of_eq_false _ _ (eq_false hneRes),
      ite_eq_left_of_eq_true _ _ (eq_true hle36),
      ite_eq_left_of_eq_true _ _ (eq_true h32_k),
      htake, find_octets_row vRow4 hv4 r hr]

private theorem synthAns_reseed (vAff0 vRow4 : Digest) :
    synthAns vAff0 vRow4 (Exchange.reseed ++ Exchange.octets (dAdv 27)) = dRes := by
  set k := Exchange.reseed ++ Exchange.octets (dAdv 27)
  have hne0 : k ≠ synthKey0 := by
    intro h; have := congrArg List.length h; rw [reseedKey_len, synthKey0_len] at this; omega
  have hneAff : k ≠ Exchange.octets (dAbs vRow4 30) ++ [1, 1, 0] := by
    intro h; have := congrArg List.length h; rw [reseedKey_len, List.length_append, octets_len] at this
    simp at this
  unfold synthAns
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
      ite_eq_right_of_eq_false _ _ (eq_false hneAff),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]

private theorem synthAns_aff0 (vAff0 vRow4 : Digest) :
    synthAns vAff0 vRow4 (Exchange.octets (dAbs vRow4 30) ++ [1, 1, 0]) = vAff0 := by
  have hne0 : Exchange.octets (dAbs vRow4 30) ++ [1, 1, 0] ≠ synthKey0 := by
    intro h; have := congrArg List.length h; rw [List.length_append, octets_len, synthKey0_len] at this
    simp at this
  unfold synthAns
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]

private theorem synthAns_aff1 (vAff0 vRow4 : Digest) :
    synthAns vAff0 vRow4 (Exchange.octets (dAbs vRow4 30) ++ [1, 1, 1]) = dZero := by
  set k1 := Exchange.octets (dAbs vRow4 30) ++ [1, 1, 1]
  have hne0 : k1 ≠ synthKey0 := by
    intro h; have := congrArg List.length h; rw [List.length_append, octets_len, synthKey0_len] at this
    simp at this
  have hneAff : k1 ≠ Exchange.octets (dAbs vRow4 30) ++ [1, 1, 0] := by
    intro h
    have hb := congrArg (fun l => l[34]?) h
    simp only [k1] at hb
    rw [List.getElem?_append_right (by rw [octets_len]; omega),
        List.getElem?_append_right (by rw [octets_len]; omega), octets_len] at hb
    exact (by decide : some (1 : UInt8) ≠ some 0) hb
  have hneRes : k1 ≠ Exchange.reseed ++ Exchange.octets (dAdv 27) := by
    intro h; have := congrArg List.length h; rw [List.length_append, octets_len, reseedKey_len] at this
    simp at this
  have hle36 : k1.length ≤ 36 := by simp [k1, octets_len]
  have h32 : k1[32]? ≠ some 2 := by
    show (Exchange.octets (dAbs vRow4 30) ++ [1, 1, 1])[32]? ≠ some 2
    rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]
    decide
  unfold synthAns
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
      ite_eq_right_of_eq_false _ _ (eq_false hneAff),
      ite_eq_right_of_eq_false _ _ (eq_false hneRes),
      ite_eq_left_of_eq_true _ _ (eq_true hle36),
      ite_eq_right_of_eq_false _ _ (eq_false h32)]

private theorem mem_synthAllKeys_of_row (vRow4 : Digest) (r : ℕ)
    (hr : r ∈ Exchange.Strict.Sequential.rows) (k : Exchange.Bytes) (hk : k ∈ rowKeys vRow4 r) :
    k ∈ synthAllKeys vRow4 := by
  apply List.mem_cons_of_mem
  rw [List.mem_flatten]
  exact ⟨rowKeys vRow4 r, List.mem_map_of_mem hr, hk⟩

private theorem synthTrace_lookup_row (vAff0 vRow4 : Digest) (r : ℕ)
    (hr : r ∈ Exchange.Strict.Sequential.rows) (k : Exchange.Bytes) (hk : k ∈ rowKeys vRow4 r) :
    (synthTrace vAff0 vRow4).lookup k = some (synthAns vAff0 vRow4 k) :=
  lookup_map_pair _ _ k (mem_synthAllKeys_of_row vRow4 r hr k hk)

private theorem synthTrace_lookup_key0 (vAff0 vRow4 : Digest) :
    (synthTrace vAff0 vRow4).lookup synthKey0 = some dInit :=
  (lookup_map_pair _ _ synthKey0 List.mem_cons_self).trans (by rw [synthAns_key0])

attribute [local irreducible] synthTrace

private theorem replayRowM_synth (vAff0 vRow4 : Digest) (hv4 : 200 ≤ vRow4.val)
    (acc : ReplayAcc) (r : ℕ) (hr : r ∈ Exchange.Strict.Sequential.rows)
    (hst : acc.state = prevState r) :
    ∃ out : SqueezeOut,
      (replayRowM (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd synthX synthClaims synthStops acc r).val =
        some (updateReplayAcc acc r (dAbs vRow4 r) out) ∧
      out.next = (if r = 27 then dRes else dAdv r) ∧
      (r = 30 → ∃ aff, out.affineDigs = some aff ∧ aff 0 = vAff0 ∧ aff 1 = dZero) ∧
      (r ≠ 30 → out.affineDigs = none) := by
  unfold replayRowM
  rw [bind_val, synth_frameBytesM r hr]
  simp only [bind_val, octetsM_val, hst]
  have ⟨_, hle2566, _, _⟩ := synthFrame_len_bounds r hr
  have habs_len : (Exchange.octets (prevState r) ++ synthFrame r).length ≤ maxTranscriptQueryBytes := by
    rw [List.length_append, octets_len]; unfold maxTranscriptQueryBytes; omega
  have habs_lk : (ByteTrie.lookupM (Exchange.octets (prevState r) ++ synthFrame r)
      (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val = some (dAbs vRow4 r) := by
    rw [indexByteTraceM_fwd_eq_lookup _ _ habs_len,
      synthTrace_lookup_row vAff0 vRow4 r hr _ (by simp [rowKeys]),
      synthAns_abs vAff0 vRow4 r hr]
  rw [habs_lk]
  simp only [bind_val, mk_pure_val]
  unfold squeezeRowExtractM
  by_cases h34 : r = 34
  · subst h34
    simp only [↓reduceIte, bind_val, mk_pure_val, scanBlocksM_val]
    have h1 : (synthTrace vAff0 vRow4).lookup (Exchange.octets (dAbs vRow4 34) ++ [1]) =
        some (synthAns vAff0 vRow4 _) :=
      synthTrace_lookup_row vAff0 vRow4 34 hr _ (by simp [rowKeys])
    have h2 : (synthTrace vAff0 vRow4).lookup (Exchange.octets (dAbs vRow4 34) ++ [2]) = some (dAdv 34) := by
      rw [synthTrace_lookup_row vAff0 vRow4 34 hr _ (by simp [rowKeys]),
        synthAns_adv vAff0 vRow4 hv4 34 hr [] (by decide)]
    have hsc : Exchange.Strict.Sequential.scanBlocks (synthTrace vAff0 vRow4) (synthStops.scan.val + 1)
        (dAbs vRow4 34) = some (dAdv 34) := by
      simp [synthStops, Exchange.Strict.Sequential.scanBlocks, Exchange.Strict.Sequential.presentHash,
        Exchange.Strict.Sequential.advance, h1, h2]
    rw [hsc]
    exact ⟨⟨dAdv 34, none, none⟩, rfl, rfl, fun h => by omega, fun _ => rfl⟩
  · simp only [h34, ↓reduceIte]
    by_cases h27 : r = 27
    · subst h27
      simp only [↓reduceIte]
      unfold squeezeRow27M
      simp only [bind_val, octetsM_val, tabM_val, tickCmp]
      have hall : allTrue (fun i : Fin 3 => allTrue (fun n : Fin 16 =>
          (if n.val ≤ (synthStops.outside i).val then do
            let h ← ByteTrie.lookupM (Exchange.octets (dAbs vRow4 27) ++ [1, i.val.toUInt8, n.val.toUInt8])
              (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd
            { val := (), cost := OpCost.ofCmp 1 }
            CostM.pure h.isSome
          else CostM.pure true).val)) = true := by
        rw [allTrue_eq_true]; intro i; rw [allTrue_eq_true]; intro n
        split_ifs with hle
        · have hn0 : n.val = 0 := by simp [synthStops] at hle; omega
          simp only [bind_val, mk_pure_val, hn0]
          rw [indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes])]
          have hmem : Exchange.octets (dAbs vRow4 27) ++ [1, i.val.toUInt8, (0 : ℕ).toUInt8] ∈ rowKeys vRow4 27 := by
            fin_cases i <;> simp [rowKeys]
          rw [synthTrace_lookup_row vAff0 vRow4 27 hr _ hmem]; rfl
        · rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      simp only [bind_val]
      have hadv : (ByteTrie.lookupM
          (Exchange.octets (dAbs vRow4 27) ++ (2 :: List.ofFn fun i : Fin 3 => (synthStops.outside i).val.toUInt8))
          (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val = some (dAdv 27) := by
        have hlist : (2 :: List.ofFn fun i : Fin 3 => (synthStops.outside i).val.toUInt8) = [2, 0, 0, 0] := by
          decide
        rw [hlist, indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes]),
          synthTrace_lookup_row vAff0 vRow4 27 hr _ (by simp [rowKeys]),
          synthAns_adv vAff0 vRow4 hv4 27 hr [0, 0, 0] (by decide)]
      rw [hadv]
      simp only [bind_val, octetsM_val, mk_pure_val]
      have hres : (ByteTrie.lookupM (Exchange.reseed ++ Exchange.octets (dAdv 27))
          (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val = some dRes := by
        rw [indexByteTraceM_fwd_eq_lookup _ _ (by rw [reseedKey_len]; unfold maxTranscriptQueryBytes; omega),
          synthTrace_lookup_row vAff0 vRow4 27 hr _ (by simp [rowKeys]),
          synthAns_reseed vAff0 vRow4]
      rw [hres]
      exact ⟨⟨dRes, none, none⟩, rfl, rfl, fun h => by omega, fun _ => rfl⟩
    · simp only [h27, ↓reduceIte]
      by_cases h30 : r = 30
      · subst h30
        simp only [↓reduceIte]
        unfold squeezeRow30M
        simp only [bind_val, octetsM_val, tabM_val, tickCmp]
        have hmem30 : ∀ k : Fin 58,
            Exchange.octets (dAbs vRow4 30) ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8] ∈
              rowKeys vRow4 30 := fun k => by
          unfold rowKeys
          simp only [show (30 : ℕ) ≠ 34 by decide, show (30 : ℕ) ≠ 27 by decide, ↓reduceIte,
            List.mem_cons, List.mem_append, List.mem_ofFn]
          exact Or.inr (Or.inl ⟨k, rfl⟩)
        have hok : allTrue (fun k : Fin 58 =>
            ((ByteTrie.lookupM (Exchange.octets (dAbs vRow4 30) ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8])
              (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val).isSome) = true := by
          rw [allTrue_eq_true]; intro k
          rw [indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes]),
            synthTrace_lookup_row vAff0 vRow4 30 hr _ (hmem30 k)]
          rfl
        rw [dite_eq_left_of_eq_true (eq_true hok)]
        simp only [bind_val, mk_pure_val]
        have hadv : (ByteTrie.lookupM (Exchange.octets (dAbs vRow4 30) ++ [2])
            (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val = some (dAdv 30) := by
          rw [indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes]),
            synthTrace_lookup_row vAff0 vRow4 30 hr _ (by simp [rowKeys]),
            synthAns_adv vAff0 vRow4 hv4 30 hr [] (by decide)]
        rw [hadv]
        refine ⟨⟨dAdv 30, some fun k => (ByteTrie.lookupM _ _).val.get ((allTrue_eq_true _).mp hok k), none⟩,
          rfl, rfl, fun _ => ⟨_, rfl, ?_, ?_⟩, fun h => absurd rfl h⟩
        · have h0 : (ByteTrie.lookupM (Exchange.octets (dAbs vRow4 30) ++ [1, 1, 0])
              (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val = some vAff0 := by
            rw [indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes])]
            have hm0 : Exchange.octets (dAbs vRow4 30) ++ [1, 1, 0] ∈ rowKeys vRow4 30 := hmem30 0
            rw [synthTrace_lookup_row vAff0 vRow4 30 hr _ hm0, synthAns_aff0]
          exact Option.some.inj ((Option.some_get _).trans h0)
        · have h1 : (ByteTrie.lookupM (Exchange.octets (dAbs vRow4 30) ++ [1, 1, 1])
              (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val = some dZero := by
            rw [indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes])]
            have hm1 : Exchange.octets (dAbs vRow4 30) ++ [1, 1, 1] ∈ rowKeys vRow4 30 := hmem30 1
            rw [synthTrace_lookup_row vAff0 vRow4 30 hr _ hm1, synthAns_aff1]
          exact Option.some.inj ((Option.some_get _).trans h1)
      · simp only [h30, ↓reduceIte]
        by_cases h3233 : r = 32 ∨ r = 33
        · simp only [h3233, ↓reduceIte]
          unfold squeezeRow3233M
          simp only [bind_val, octetsM_val, tabM_val, tickCmp]
          have hok : allTrue (fun j : Fin 2 =>
              ((ByteTrie.lookupM (Exchange.octets (dAbs vRow4 r) ++ [1, j.val.toUInt8])
                (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val).isSome) = true := by
            rw [allTrue_eq_true]; intro j
            rw [indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes])]
            have hmem : Exchange.octets (dAbs vRow4 r) ++ [1, j.val.toUInt8] ∈ rowKeys vRow4 r := by
              rcases h3233 with rfl | rfl <;> fin_cases j <;> simp [rowKeys]
            rw [synthTrace_lookup_row vAff0 vRow4 r hr _ hmem]; rfl
          rw [dite_eq_left_of_eq_true (eq_true hok)]
          simp only [bind_val, mk_pure_val]
          have hadv : (ByteTrie.lookupM (Exchange.octets (dAbs vRow4 r) ++ [2])
              (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val = some (dAdv r) := by
            rw [indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes])]
            have hmem : Exchange.octets (dAbs vRow4 r) ++ [2] ∈ rowKeys vRow4 r := by
              rcases h3233 with rfl | rfl <;> simp [rowKeys]
            rw [synthTrace_lookup_row vAff0 vRow4 r hr _ hmem,
              synthAns_adv vAff0 vRow4 hv4 r hr [] (by decide)]
          rw [hadv]
          exact ⟨⟨dAdv r, none, some fun j => (ByteTrie.lookupM _ _).val.get ((allTrue_eq_true _).mp hok j)⟩,
            rfl, rfl, fun h => False.elim h, fun _ => rfl⟩
        · simp only [h3233, ↓reduceIte]
          unfold squeezeRowOtherM
          simp only [bind_val, octetsM_val, tickCmp]
          have hmem1 : Exchange.octets (dAbs vRow4 r) ++ [1] ∈ rowKeys vRow4 r := by
            simp [rowKeys, h34, h27, h30, h3233]
          have hmem2 : Exchange.octets (dAbs vRow4 r) ++ [2] ∈ rowKeys vRow4 r := by
            simp [rowKeys, h34, h27, h30, h3233]
          have h1 : (ByteTrie.lookupM (Exchange.octets (dAbs vRow4 r) ++ [1])
              (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val =
              some (synthAns vAff0 vRow4 (Exchange.octets (dAbs vRow4 r) ++ [1])) := by
            rw [indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes]),
              synthTrace_lookup_row vAff0 vRow4 r hr _ hmem1]
          rw [h1]
          simp only [bind_val, mk_pure_val]
          have h2 : (ByteTrie.lookupM (Exchange.octets (dAbs vRow4 r) ++ [2])
              (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val = some (dAdv r) := by
            rw [indexByteTraceM_fwd_eq_lookup _ _ (by simp [octets_len, maxTranscriptQueryBytes]),
              synthTrace_lookup_row vAff0 vRow4 r hr _ hmem2,
              synthAns_adv vAff0 vRow4 hv4 r hr [] (by decide)]
          rw [h2]
          exact ⟨⟨dAdv r, none, none⟩, rfl, rfl, fun h => False.elim h, fun _ => rfl⟩

private theorem replayRowsM_synth_chain (vAff0 vRow4 : Digest) (hv4 : 200 ≤ vRow4.val)
    (rs : List ℕ) (acc : ReplayAcc)
    (hmem : ∀ r ∈ rs, r ∈ Exchange.Strict.Sequential.rows)
    (hchain : ∀ (i : ℕ) (hi : i < rs.length),
      (if i = 0 then acc.state else if rs[i - 1]! = 27 then dRes else dAdv rs[i - 1]!) =
        prevState rs[i]) :
    ∃ acc' : ReplayAcc,
      (replayRowsM (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd synthX synthClaims synthStops rs acc).val =
        some acc' ∧
      (4 ∈ rs → acc'.secondAns = vRow4) ∧
      (4 ∉ rs → acc'.secondAns = acc.secondAns) ∧
      (30 ∈ rs → acc'.affineDigs 0 = vAff0 ∧ acc'.affineDigs 1 = dZero) ∧
      (30 ∉ rs → acc'.affineDigs = acc.affineDigs) := by
  induction rs generalizing acc with
  | nil => exact ⟨acc, rfl, by simp, fun _ => rfl, by simp, fun _ => rfl⟩
  | cons r rs ih =>
    have hr : r ∈ Exchange.Strict.Sequential.rows := hmem r List.mem_cons_self
    have hst0 : acc.state = prevState r := by
      have h0 := hchain 0 (by simp)
      simpa using h0
    obtain ⟨out, hrow, hnext, h30, h30n⟩ := replayRowM_synth vAff0 vRow4 hv4 acc r hr hst0
    set acc1 := updateReplayAcc acc r (dAbs vRow4 r) out
    have hchain_tl : ∀ (i : ℕ) (hi : i < rs.length),
        (if i = 0 then acc1.state else if rs[i - 1]! = 27 then dRes else dAdv rs[i - 1]!) =
          prevState rs[i] := by
      intro i hi
      have hnext_i := hchain (i + 1) (by simp; omega)
      cases i with
      | zero =>
        simp only [↓reduceIte, Nat.add_sub_cancel, List.getElem!_cons_zero, List.getElem_cons_succ] at hnext_i ⊢
        change out.next = prevState rs[0]
        rw [hnext]; exact hnext_i
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          List.getElem!_cons_succ, List.getElem_cons_succ] at hnext_i ⊢
        exact hnext_i
    obtain ⟨acc', hrest, h4in, h4out, h30in, h30out⟩ :=
      ih acc1 (fun x hx => hmem x (List.mem_cons_of_mem r hx)) hchain_tl
    refine ⟨acc', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [replayRowsM, bind_val, hrow, hrest]
    · intro hm4
      rcases List.mem_cons.mp hm4 with rfl | htl
      · by_cases h4rs : 4 ∈ rs
        · exact h4in h4rs
        · rw [h4out h4rs]; simp [acc1, updateReplayAcc, dAbs]
      · exact h4in htl
    · intro hnot4
      have hne4 : r ≠ 4 := fun h => hnot4 (h ▸ List.mem_cons_self)
      have hnot4' : 4 ∉ rs := fun h => hnot4 (List.mem_cons_of_mem r h)
      rw [h4out hnot4']; simp [acc1, updateReplayAcc, hne4]
    · intro hm30
      rcases List.mem_cons.mp hm30 with rfl | htl
      · by_cases h30rs : 30 ∈ rs
        · exact h30in h30rs
        · rw [h30out h30rs]
          obtain ⟨aff, haff, ha0, ha1⟩ := h30 rfl
          simp [acc1, updateReplayAcc, haff, ha0, ha1]
      · exact h30in htl
    · intro hnot30
      have hne30 : r ≠ 30 := fun h => hnot30 (h ▸ List.mem_cons_self)
      have hnot30' : 30 ∉ rs := fun h => hnot30 (List.mem_cons_of_mem r h)
      rw [h30out hnot30']; simp [acc1, updateReplayAcc, h30n hne30]

private theorem synth_rows_chain_nat :
    ∀ i : Fin Exchange.Strict.Sequential.rows.length,
      (if i.val = 0 then 0
       else if Exchange.Strict.Sequential.rows[i.val - 1]! = 27 then 300
       else 200 + Exchange.Strict.Sequential.rows[i.val - 1]!) =
        prevId Exchange.Strict.Sequential.rows[i.val] := by
  decide

private theorem synth_rows_chain :
    ∀ i : Fin Exchange.Strict.Sequential.rows.length,
      (if i.val = 0 then dInit
       else if Exchange.Strict.Sequential.rows[i.val - 1]! = 27 then dRes
       else dAdv Exchange.Strict.Sequential.rows[i.val - 1]!) =
        prevState Exchange.Strict.Sequential.rows[i.val] := by
  intro i
  have h := congrArg v2Digest (synth_rows_chain_nat i)
  split_ifs at h ⊢ <;> exact h

private theorem replayByteTranscriptM_val_of_some
    (fwd : ByteTrie Digest) (pub x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) (init : Digest) (acc' : ReplayAcc)
    (hfmt : (checkFormatM pub x).val = true)
    (hlk : (ByteTrie.lookupM (Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32) fwd).val = some init)
    (hrows : (replayRowsM fwd x claims stops Exchange.Strict.Sequential.rows
      ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩).val = some acc') :
    (replayByteTranscriptM fwd pub x claims stops).val =
      some (finalizeExtractedM x (Exchange.digest x 16) init acc').val := by
  unfold replayByteTranscriptM
  rw [bind_val, hfmt]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_val, digestM_val, tickRead, hlk, hrows, mk_pure_val]

private theorem replayByteTranscriptM_val_of_key0_none
    (fwd : ByteTrie Digest) (pub x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops)
    (hfmt : (checkFormatM pub x).val = true)
    (hlk : (ByteTrie.lookupM (Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32) fwd).val = none) :
    (replayByteTranscriptM fwd pub x claims stops).val = none := by
  unfold replayByteTranscriptM
  rw [bind_val, hfmt]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_val, digestM_val, tickRead, hlk]
  rfl

private theorem finalizeExtractedM_fields (x : Exchange.Bytes) (d0 init : Digest) (acc : ReplayAcc) :
    (finalizeExtractedM x d0 init acc).val.gCoeff 0 = (sampleG10M (acc.affineDigs 0) (acc.affineDigs 1)).val ∧
    (finalizeExtractedM x d0 init acc).val.roots.secondAns = acc.secondAns := by
  unfold finalizeExtractedM
  simp only [bind_val, mk_pure_val, sampleAffineBatchM, tabM_val]
  exact ⟨rfl, trivial⟩

/-- **Check 3 (positive):** On `synthTrace vAff0 vRow4` and `(synthPub, synthX, synthClaims, synthStops)`,
`replayByteTranscriptM` succeeds and outputs `some rc` whose `gCoeff 0` equals `(sampleG10M vAff0 dZero).val`
and whose `roots.secondAns` equals `vRow4`. -/
theorem replayByteTranscriptM_concrete_some (vAff0 vRow4 : Digest) (hv4 : 200 ≤ vRow4.val) :
    ∃ rc : ExtractedTranscript,
      (replayByteTranscriptM (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd
        synthPub synthX synthClaims synthStops).val = some rc ∧
      rc.gCoeff 0 = (sampleG10M vAff0 dZero).val ∧
      rc.roots.secondAns = vRow4 := by
  have hlk0 : (ByteTrie.lookupM (Exchange.header ++ synthPub ++ Exchange.Strict.Sequential.slice synthX 16 32)
      (indexByteTraceM (synthTrace vAff0 vRow4)).val.fwd).val = some dInit := by
    rw [show Exchange.header ++ synthPub ++ Exchange.Strict.Sequential.slice synthX 16 32 = synthKey0 from rfl,
      indexByteTraceM_fwd_eq_lookup _ _ (by rw [synthKey0_len]; unfold maxTranscriptQueryBytes; omega)]
    exact synthTrace_lookup_key0 vAff0 vRow4
  obtain ⟨acc', hrows, h4in, _, h30in, _⟩ :=
    replayRowsM_synth_chain vAff0 vRow4 hv4 Exchange.Strict.Sequential.rows
      ⟨dInit, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ (fun _ h => h)
      (fun i hi => synth_rows_chain ⟨i, hi⟩)
  have hfin := finalizeExtractedM_fields synthX (Exchange.digest synthX 16) dInit acc'
  have haff := h30in (by decide)
  refine ⟨(finalizeExtractedM synthX (Exchange.digest synthX 16) dInit acc').val,
    replayByteTranscriptM_val_of_some _ _ _ _ _ dInit acc' synth_checkFormat_true hlk0 hrows,
    ?_, ?_⟩
  · rw [hfin.1, haff.1, haff.2]
  · rw [hfin.2]; exact h4in (by decide)

private theorem sampleG10M_lo_c0_val (d0 d1 : Digest) :
    ((sampleG10M d0 d1).val.lo.c0).val = (d0.val % p ^ 5) % p := by
  simp only [sampleG10M, sampleF5M, bind_val, mk_pure_val, tickRead, tickCmp, tickMul, tickAdd,
    f5OfBaseP]
  exact ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))

/-- **Check 3 (modified log changes output):** Changing ONE digest in `synthTrace`
(row-30 affine squeeze `k = 0` from `v2Digest 0` to `v2Digest 1`, or row-4 absorption from
`v2Digest 500` to `v2Digest 501`) strictly changes the `ExtractedTranscript` returned by
`replayByteTranscriptM`. -/
theorem replayByteTranscriptM_modified_log_changes_output :
    (replayByteTranscriptM (indexByteTraceM (synthTrace (v2Digest 0) (v2Digest 500))).val.fwd
        synthPub synthX synthClaims synthStops).val ≠
      (replayByteTranscriptM (indexByteTraceM (synthTrace (v2Digest 1) (v2Digest 500))).val.fwd
        synthPub synthX synthClaims synthStops).val ∧
    (replayByteTranscriptM (indexByteTraceM (synthTrace (v2Digest 0) (v2Digest 500))).val.fwd
        synthPub synthX synthClaims synthStops).val ≠
      (replayByteTranscriptM (indexByteTraceM (synthTrace (v2Digest 0) (v2Digest 501))).val.fwd
        synthPub synthX synthClaims synthStops).val := by
  have hv500 : 200 ≤ (v2Digest 500).val := by rw [v2Digest_val_wide (by decide)]; decide
  have hv501 : 200 ≤ (v2Digest 501).val := by rw [v2Digest_val_wide (by decide)]; decide
  obtain ⟨rc0, h0, hg0, hr0⟩ := replayByteTranscriptM_concrete_some (v2Digest 0) (v2Digest 500) hv500
  obtain ⟨rc1, h1, hg1, _⟩ := replayByteTranscriptM_concrete_some (v2Digest 1) (v2Digest 500) hv500
  obtain ⟨rc2, h2, _, hr2⟩ := replayByteTranscriptM_concrete_some (v2Digest 0) (v2Digest 501) hv501
  constructor
  · rw [h0, h1]
    intro heq
    have hrc := Option.some.inj heq
    have hg := congrArg (fun r => (r.gCoeff 0).lo.c0.val) hrc
    rw [hg0, hg1, sampleG10M_lo_c0_val, sampleG10M_lo_c0_val,
      v2Digest_val_wide (by decide), v2Digest_val_wide (by decide)] at hg
    exact (by decide : (1 % p ^ 5) % p ≠ (2 % p ^ 5) % p) hg
  · rw [h0, h2]
    intro heq
    have hrc := Option.some.inj heq
    have hr := congrArg (fun r => r.roots.secondAns) hrc
    rw [hr0, hr2] at hr
    have hinj := v2Digest_inj_wide (by decide) (by decide) hr
    omega

private theorem extractFromByteIndexV3M_of_replay_none (idx : ByteTraceIndex)
    (p : Payment.Public) (env : Exchange.Strict.Run.Envelope) (x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) (scan : Scan)
    (h : (replayByteTranscriptM idx.fwd (Exchange.Strict.Run.publicBytes p env) x claims stops).val = none) :
    (extractFromByteIndexV3M v2TableA v2TableB idx p env x claims stops scan).val = none := by
  unfold extractFromByteIndexV3M
  rw [bind_val, h]; rfl

private theorem extractByteCampaignV3M_of_replay_none (z : Exchange.Trace)
    (p : Payment.Public) (env : Exchange.Strict.Run.Envelope) (x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) (scan : Scan)
    (h : (replayByteTranscriptM (indexByteTraceM z).val.fwd
        (Exchange.Strict.Run.publicBytes p env) x claims stops).val = none) :
    (extractByteCampaignV3M v2TableA v2TableB z p (fun _ : Fin 1 => env)
      (fun _ => x) (fun _ => claims) (fun _ => stops) scan).val 0 = none := by
  unfold extractByteCampaignV3M
  rw [bind_val, tabM_val]
  exact extractFromByteIndexV3M_of_replay_none _ _ _ _ _ _ _ h

/-- **Check 3 (modified log returns `none` for both replay AND full extractor):**
Dropping ONE required entry from `synthTrace` causes `replayByteTranscriptM`,
`extractFromByteIndexV3M`, and `extractByteCampaignV3M` to return `none`. -/
theorem replayByteTranscriptM_dropped_log_returns_none
    (env : Exchange.Strict.Run.Envelope) (scan : Scan) :
    let zDrop := (synthTrace (v2Digest 0) (v2Digest 500)).filter fun p => p.1 != synthKey0
    (replayByteTranscriptM (indexByteTraceM zDrop).val.fwd
        synthPub synthX synthClaims synthStops).val = none ∧
    let pub := Exchange.Strict.Run.publicBytes validPub env
    let k0 := Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice synthX 16 32
    let zDropPub := (synthTrace (v2Digest 0) (v2Digest 500)).filter fun p => p.1 != k0
    (extractFromByteIndexV3M v2TableA v2TableB (indexByteTraceM zDropPub).val
        validPub env synthX synthClaims synthStops scan).val = none ∧
    (extractByteCampaignV3M v2TableA v2TableB zDropPub validPub (fun _ : Fin 1 => env)
        (fun _ => synthX) (fun _ => synthClaims) (fun _ => synthStops) scan).val 0 = none := by
  dsimp only
  have h1 : (replayByteTranscriptM (indexByteTraceM ((synthTrace (v2Digest 0) (v2Digest 500)).filter fun p => p.1 != synthKey0)).val.fwd
      synthPub synthX synthClaims synthStops).val = none := by
    apply replayByteTranscriptM_val_of_key0_none _ _ _ _ _ synth_checkFormat_true
    rw [show Exchange.header ++ synthPub ++ Exchange.Strict.Sequential.slice synthX 16 32 = synthKey0 from rfl,
      indexByteTraceM_fwd_eq_lookup _ _ (by rw [synthKey0_len]; unfold maxTranscriptQueryBytes; omega)]
    exact lookup_filter_drop _ _
  have hpub_len : (Exchange.Strict.Run.publicBytes validPub env).length = 2037 :=
    (Exchange.Strict.Run.sizes validPub env).2
  have hfmt_pub : (checkFormatM (Exchange.Strict.Run.publicBytes validPub env) synthX).val = true :=
    (checkFormatM_val_eq_true _ _).mpr ⟨hpub_len, synthX_format⟩
  set pub := Exchange.Strict.Run.publicBytes validPub env
  set k0 := Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice synthX 16 32
  set zDropPub := (synthTrace (v2Digest 0) (v2Digest 500)).filter fun p => p.1 != k0
  have hk0_len : k0.length = 2139 := by
    have hh : Exchange.header.length = 70 := by decide
    have hs : (Exchange.Strict.Sequential.slice synthX 16 32).length = 32 := by
      simp [Exchange.Strict.Sequential.slice, synthX_length]
    simp [k0, hh, hpub_len, hs]
  have hrep_pub : (replayByteTranscriptM (indexByteTraceM zDropPub).val.fwd
      pub synthX synthClaims synthStops).val = none := by
    apply replayByteTranscriptM_val_of_key0_none _ _ _ _ _ hfmt_pub
    rw [show Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice synthX 16 32 = k0 from rfl,
      indexByteTraceM_fwd_eq_lookup _ _ (by rw [hk0_len]; unfold maxTranscriptQueryBytes; omega)]
    exact lookup_filter_drop _ _
  exact ⟨h1, extractFromByteIndexV3M_of_replay_none _ _ _ _ _ _ _ hrep_pub,
    extractByteCampaignV3M_of_replay_none _ _ _ _ _ _ _ hrep_pub⟩

/-- **Check 3 (corrupted proof format returns `none`):** Flipping magic byte 0 OR setting
opening M31 word 0 at offset `12952` to `p` makes `replayByteTranscriptM` and
`extractFromByteIndexV3M` return `none` even against the full valid trace. -/
theorem replayByteTranscriptM_corrupted_proof_returns_none
    (env : Exchange.Strict.Run.Envelope) (scan : Scan) :
    let xBadMagic : Exchange.Bytes := synthX.set 0 0
    let xBadOpen : Exchange.Bytes :=
      (((synthX.set 12952 0xff).set 12953 0xff).set 12954 0xff).set 12955 0x7f
    (replayByteTranscriptM (indexByteTraceM (synthTrace (v2Digest 0) (v2Digest 500))).val.fwd
        synthPub xBadMagic synthClaims synthStops).val = none ∧
    (extractFromByteIndexV3M v2TableA v2TableB (indexByteTraceM (synthTrace (v2Digest 0) (v2Digest 500))).val
        validPub env xBadMagic synthClaims synthStops scan).val = none ∧
    (replayByteTranscriptM (indexByteTraceM (synthTrace (v2Digest 0) (v2Digest 500))).val.fwd
        synthPub xBadOpen synthClaims synthStops).val = none ∧
    (extractFromByteIndexV3M v2TableA v2TableB (indexByteTraceM (synthTrace (v2Digest 0) (v2Digest 500))).val
        validPub env xBadOpen synthClaims synthStops scan).val = none := by
  dsimp only
  set xBadMagic : Exchange.Bytes := synthX.set 0 0
  set xBadOpen : Exchange.Bytes :=
    (((synthX.set 12952 0xff).set 12953 0xff).set 12954 0xff).set 12955 0x7f
  have hfm_magic : ∀ pb, (checkFormatM pb xBadMagic).val = false := by
    intro pb
    by_cases h : (checkFormatM pb xBadMagic).val = true
    · exfalso
      have hf := ((checkFormatM_val_eq_true pb xBadMagic).mp h).2.2.1
      have h0 : (xBadMagic.take 16)[0]? = some 0 := by
        rw [List.getElem?_take_of_lt (by decide), List.getElem?_eq_getElem (by simp [xBadMagic, synthX_length])]
        simp [xBadMagic]
      rw [hf] at h0
      exact (by decide : ("ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0)[0]? ≠ some 0) h0
    · exact Bool.eq_false_iff.mpr h
  have hfm_open : ∀ pb, (checkFormatM pb xBadOpen).val = false := by
    intro pb
    by_cases h : (checkFormatM pb xBadOpen).val = true
    · exfalso
      have hop := (((checkFormatM_val_eq_true pb xBadOpen).mp h).2.2.2 0 (by decide)).1.2 0 (by decide)
      have hg : ∀ k, k < 4 → (Exchange.Strict.Sequential.slice xBadOpen 12952 672)[k]? = xBadOpen[12952 + k]? := by
        intro k hk
        unfold Exchange.Strict.Sequential.slice
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      have hb0 : xBadOpen[12952]? = some 0xff := by simp [xBadOpen, synthX_length]
      have hb1 : xBadOpen[12953]? = some 0xff := by simp [xBadOpen, synthX_length]
      have hb2 : xBadOpen[12954]? = some 0xff := by simp [xBadOpen, synthX_length]
      have hb3 : xBadOpen[12955]? = some 0x7f := by simp [xBadOpen, synthX_length]
      unfold Exchange.Payload.word at hop
      simp only [Nat.mul_zero, Nat.zero_add] at hop
      rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
        hb0, hb1, hb2, hb3] at hop
      exact (by decide : ¬ (0xff + 256 * (0xff + 256 * (0xff + 256 * 0x7f)) < p)) hop
    · exact Bool.eq_false_iff.mpr h
  have hrep_none : ∀ pb x, (checkFormatM pb x).val = false →
      (replayByteTranscriptM (indexByteTraceM (synthTrace (v2Digest 0) (v2Digest 500))).val.fwd pb x synthClaims synthStops).val = none := by
    intro pb x hfmt
    unfold replayByteTranscriptM
    rw [bind_val, hfmt]; rfl
  refine ⟨hrep_none synthPub xBadMagic (hfm_magic _), ?_,
    hrep_none synthPub xBadOpen (hfm_open _), ?_⟩
  · unfold extractFromByteIndexV3M; rw [bind_val, hrep_none _ _ (hfm_magic _)]; rfl
  · unfold extractFromByteIndexV3M; rw [bind_val, hrep_none _ _ (hfm_open _)]; rfl

end FunctionalReplay

/-! ### 5. Check 4: Stage metering positivity and exact bound accounting -/

theorem check4_stage_costs_positive_and_exact
    (z : Exchange.Trace) (fwd : ByteTrie Digest) (pub x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) :
    (z ≠ [] → 1 ≤ (indexByteTraceM z).cost.total) ∧
    52636 ≤ (replayByteTranscriptM fwd pub x claims stops).cost.total ∧
    byteTraceEntryCost.total = 5912 ∧
    replayByteTranscriptCost.total = 906120 ∧
    perAcceptanceCostByte.total = 99014419355 ∧
    perAcceptanceCost3.total - perAcceptanceCostByte.total = 270771 ∧
    perAcceptanceCostByte.total < 2 ^ 37 := by
  refine ⟨?_, ?_, byteTraceEntryCost_exact.2.2, replayByteTranscriptCost_exact.2.2,
    perAcceptanceCostByte_exact.2.2, by decide, perAcceptanceCostByte_lt_pow37⟩
  · intro hne
    cases z with
    | nil => exact absurd rfl hne
    | cons hd tl =>
      rcases hd with ⟨xk, dk⟩
      unfold indexByteTraceM
      rw [bind_cost, bind_cost, bind_cost, OpCost.total_add, OpCost.total_add]
      have hread : (tickRead 1).cost.total = 1 := rfl
      rw [hread]
      omega
  · unfold replayByteTranscriptM
    rw [bind_cost, checkFormatM_cost, OpCost.total_add, checkFormatCost_exact.2]
    omega

/-! ### 6. Check 5: Refutation of `XCOST3.md` `RO.factor - 1 = 2^-117.87` typo & unclamped `poseidonBound` -/

/-- Exact kernel proof that `1 / 2^96 < RO.factor - 1 < 1 / 2^95`, refuting `XCOST3.md` line 77's
erroneous parenthetical `(exact 2^-117.870717)` while confirming `RO.factor - 1 < 2^-95`. -/
theorem ro_factor_minus_one_bounds :
    1 / (2 : ℚ) ^ 96 < RO.factor - 1 ∧ RO.factor - 1 < 1 / (2 : ℚ) ^ 95 := by
  refine ⟨?_, RO.factor_small⟩
  have hle : (V2.Sound.atom * V2.Sound.base ^ 5) ^ 58 ≤ RO.factor :=
    le_trans (le_max_right 1 _) (le_max_left _ _)
  suffices h : 1 + 1 / (2 : ℚ) ^ 96 < (V2.Sound.atom * V2.Sound.base ^ 5) ^ 58 by linarith
  have hceil : (⌈(2 : ℚ) ^ 256 / V2.Sound.base ^ 5⌉₊ : ℚ) =
      (2535301206359416914826800145153 : ℚ) := by
    have hlo : (2535301206359416914826800145152 : ℚ) < (2 : ℚ) ^ 256 / V2.Sound.base ^ 5 := by
      unfold V2.Sound.base; norm_num
    have hhi : (2 : ℚ) ^ 256 / V2.Sound.base ^ 5 ≤ (2535301206359416914826800145153 : ℚ) := by
      unfold V2.Sound.base; norm_num
    have hnat : ⌈(2 : ℚ) ^ 256 / V2.Sound.base ^ 5⌉₊ = 2535301206359416914826800145153 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by exact_mod_cast hhi)
      · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hlo))
    exact_mod_cast hnat
  have hatom : V2.Sound.atom * V2.Sound.base ^ 5 =
      (2535301206359416914826800145153 : ℚ) * V2.Sound.base ^ 5 / (2 : ℚ) ^ 256 := by
    unfold V2.Sound.atom; rw [hceil]; ring
  have hone : 1 + (3 : ℚ) / (2 : ℚ) ^ 103 < V2.Sound.atom * V2.Sound.base ^ 5 := by
    rw [hatom]; unfold V2.Sound.base; norm_num
  have hbernoulli : ∀ (n : ℕ) (x : ℚ), 0 ≤ x → 1 + (n : ℚ) * x ≤ (1 + x) ^ n := by
    intro n x hx
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
  have hpow : 1 + 58 * ((3 : ℚ) / (2 : ℚ) ^ 103) ≤ (1 + (3 : ℚ) / (2 : ℚ) ^ 103) ^ 58 :=
    hbernoulli 58 _ (by positivity)
  have hmono : (1 + (3 : ℚ) / (2 : ℚ) ^ 103) ^ 58 < (V2.Sound.atom * V2.Sound.base ^ 5) ^ 58 :=
    pow_lt_pow_left₀ hone (by positivity) (by decide)
  have hgap : 1 / (2 : ℚ) ^ 96 < 58 * ((3 : ℚ) / (2 : ℚ) ^ 103) := by norm_num
  linarith

/-- Every proved security theorem in `Cost3/Security.lean` operates strictly inside the
unclamped regime `t < p^10` and `poseidonBound t 1 = poseidonCR t + poseidonPre t 1 < 1`. -/
theorem cost3_security_theorems_unclamped :
    let check (t : ℕ) : Prop := (t : ℚ) < pM ^ 10 ∧ poseidonBound t 1 = poseidonCR t + poseidonPre t 1
    check (reductionWorkShared3 0 0 1 (baselineAdversaryWork 0 0 1)) ∧
    check (baselineAdversaryWork 0 0 1 + C_log_byte * 0 + C_acc_byte * 1) ∧
    check (baselineAdversaryWork (2 ^ 64) 0 1 + C_log_byte * 2 ^ 64 + C_acc_byte * 1) ∧
    check (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40) + C_log_byte * 2 ^ 96 + C_acc_byte * 2 ^ 40) ∧
    check (baselineAdversaryWork (2 ^ 120) 0 1 + C_log_byte * 2 ^ 120 + C_acc_byte * 1) ∧
    check (reductionWorkShared3 0 0 (2 ^ 116) (baselineAdversaryWork 0 0 (2 ^ 116))) ∧
    check (baselineAdversaryWork 0 0 (2 ^ 116) + C_log_byte * (1369 * 2 ^ 116) + C_acc_byte * 2 ^ 116) := by
  dsimp only
  have hlt1 : ∀ {t : ℕ} {q : ℚ}, poseidonBound t 1 < q → q ≤ 1 →
      (t : ℚ) < pM ^ 10 ∧ poseidonBound t 1 = poseidonCR t + poseidonPre t 1 := fun {t _} h1 h2 =>
    let r := V2.Cost2.Referee.poseidonBound_lt_one_unclamped t 1 (lt_of_lt_of_le h1 h2)
    ⟨r.1, r.2.1⟩
  exact ⟨hlt1 fresh_submission_133_bits3.2.1 (by norm_num),
    hlt1 full_byte_fresh_bound3.2.2.1 (by norm_num),
    hlt1 full_byte_adaptive_Q64_bound3.1 (by norm_num),
    hlt1 full_byte_adaptive_Q96_k40_bound3.1 (by norm_num),
    hlt1 full_byte_adaptive_Q120_bound3.1 (by norm_num),
    hlt1 multi_extraction_with_U3 (by norm_num),
    hlt1 multi_extraction_full_byte_with_U3.2 (by norm_num)⟩

/-! ### 7. Check 6: `indexByteTraceM` Merkle-trie insertion on pinned leaves -/

private theorem indexByteTraceM_cons_merkle (x : Exchange.Bytes) (d : Digest) (rest : Exchange.Trace)
    (h36 : 36 ≤ x.length) :
    (indexByteTraceM ((x, d) :: rest)).val.merkle =
      (TrieIfAbsent.insertM d ((indexByteTraceM rest).val.len, (parseMerkleKeyM x).val)
        (indexByteTraceM rest).val.merkle).val := by
  conv_lhs => unfold indexByteTraceM
  rw [bind_val, bind_val, bind_val]
  by_cases h1 : x.length ≤ maxTranscriptQueryBytes
  · simp only [h1, h36, ↓reduceIte, bind_val, mk_pure_val]
  · simp only [h1, h36, ↓reduceIte, bind_val, mk_pure_val]

attribute [local irreducible] pinnedC1Leaf pinnedC2Leaf pinnedFoldLeaf

/-- Extends `Cost3/NonVacuity.lean`: on `rawTrace`, `indexByteTraceM` not only populates
`idx.val.fwd` but also parses all three pinned `546 / 194 / 194`-byte leaves as `.leaf`
and stores them in `idx.val.merkle` at chronological indices `0, 1, 2`. -/
theorem nonvac_indexByteTraceM_merkle_pinned_leaves :
    let rawTrace : Exchange.Trace :=
      [(pinnedFoldLeaf, v2Digest 46), (pinnedC2Leaf, v2Digest 23), (pinnedC1Leaf, v2Digest 0)]
    let mkl := (indexByteTraceM rawTrace).val.merkle
    (Trie.lookupM (v2Digest 0) mkl).val = some (0, .leaf pinnedC1Leaf) ∧
    (Trie.lookupM (v2Digest 23) mkl).val = some (1, .leaf pinnedC2Leaf) ∧
    (Trie.lookupM (v2Digest 46) mkl).val = some (2, .leaf pinnedFoldLeaf) := by
  dsimp only
  have h1 := parseMerkleKeyM_pinned_vs_cost2.1
  have h2 := parseMerkleKeyM_pinned_vs_cost2.2.1
  have h3 := parseMerkleKeyM_pinned_vs_cost2.2.2.1
  have hl1 : 36 ≤ pinnedC1Leaf.length := by rw [pinnedLeaf_lengths.1]; omega
  have hl2 : 36 ≤ pinnedC2Leaf.length := by rw [pinnedLeaf_lengths.2.1]; omega
  have hl3 : 36 ≤ pinnedFoldLeaf.length := by rw [pinnedLeaf_lengths.2.2]; omega
  have hd023 : v2Digest 0 ≠ v2Digest 23 := fun h => by have := v2Digest_inj (by decide) (by decide) h; omega
  have hd046 : v2Digest 0 ≠ v2Digest 46 := fun h => by have := v2Digest_inj (by decide) (by decide) h; omega
  have hd2346 : v2Digest 23 ≠ v2Digest 46 := fun h => by have := v2Digest_inj (by decide) (by decide) h; omega
  set t0 := (indexByteTraceM []).val.merkle
  set t1 := (indexByteTraceM [(pinnedC1Leaf, v2Digest 0)]).val.merkle
  set t2 := (indexByteTraceM [(pinnedC2Leaf, v2Digest 23), (pinnedC1Leaf, v2Digest 0)]).val.merkle
  set t3 := (indexByteTraceM [(pinnedFoldLeaf, v2Digest 46), (pinnedC2Leaf, v2Digest 23), (pinnedC1Leaf, v2Digest 0)]).val.merkle
  have ht1 : t1 = (TrieIfAbsent.insertM (v2Digest 0) (0, .leaf pinnedC1Leaf) t0).val := by
    rw [show t1 = (indexByteTraceM ((pinnedC1Leaf, v2Digest 0) :: [])).val.merkle from rfl,
      indexByteTraceM_cons_merkle _ _ _ hl1, indexByteTraceM_len, h1]; rfl
  have ht2 : t2 = (TrieIfAbsent.insertM (v2Digest 23) (1, .leaf pinnedC2Leaf) t1).val := by
    rw [show t2 = (indexByteTraceM ((pinnedC2Leaf, v2Digest 23) :: [(pinnedC1Leaf, v2Digest 0)])).val.merkle from rfl,
      indexByteTraceM_cons_merkle _ _ _ hl2, indexByteTraceM_len, h2]; rfl
  have ht3 : t3 = (TrieIfAbsent.insertM (v2Digest 46) (2, .leaf pinnedFoldLeaf) t2).val := by
    rw [show t3 = (indexByteTraceM ((pinnedFoldLeaf, v2Digest 46) :: [(pinnedC2Leaf, v2Digest 23), (pinnedC1Leaf, v2Digest 0)])).val.merkle from rfl,
      indexByteTraceM_cons_merkle _ _ _ hl3, indexByteTraceM_len, h3]; rfl
  have hd0 : Trie.Depth t0 256 := indexByteTraceM_depth []
  have hd1 : Trie.Depth t1 256 := indexByteTraceM_depth _
  have hd2 : Trie.Depth t2 256 := indexByteTraceM_depth _
  have hlk0_t1 : (Trie.lookupM (v2Digest 0) t1).val = some (0, .leaf pinnedC1Leaf) := by
    rw [ht1, TrieIfAbsent.lookupM_insertM_same _ _ _ hd0]; rfl
  have hlk23_t1 : (Trie.lookupM (v2Digest 23) t1).val = none := by
    rw [ht1, TrieIfAbsent.lookupM_insertM_ne hd023 _ _ hd0]; rfl
  have hlk46_t1 : (Trie.lookupM (v2Digest 46) t1).val = none := by
    rw [ht1, TrieIfAbsent.lookupM_insertM_ne hd046 _ _ hd0]; rfl
  have hlk0_t2 : (Trie.lookupM (v2Digest 0) t2).val = some (0, .leaf pinnedC1Leaf) := by
    rw [ht2, TrieIfAbsent.lookupM_insertM_ne hd023.symm _ _ hd1, hlk0_t1]
  have hlk23_t2 : (Trie.lookupM (v2Digest 23) t2).val = some (1, .leaf pinnedC2Leaf) := by
    rw [ht2, TrieIfAbsent.lookupM_insertM_same _ _ _ hd1, hlk23_t1]; rfl
  have hlk46_t2 : (Trie.lookupM (v2Digest 46) t2).val = none := by
    rw [ht2, TrieIfAbsent.lookupM_insertM_ne hd2346 _ _ hd1, hlk46_t1]
  refine ⟨?_, ?_, ?_⟩
  · rw [ht3, TrieIfAbsent.lookupM_insertM_ne hd046.symm _ _ hd2, hlk0_t2]
  · rw [ht3, TrieIfAbsent.lookupM_insertM_ne hd2346.symm _ _ hd2, hlk23_t2]
  · rw [ht3, TrieIfAbsent.lookupM_insertM_same _ _ _ hd2, hlk46_t2]; rfl

#print axioms decodeLeavesV3M_eq_decodeLeavesV2ScaledM
#print axioms decodeLeavesV3M_ne_unscaled_on_pinned
#print axioms salt_offsets_pinned_and_isolated
#print axioms parseMerkleKeyM_pinned_vs_cost2
#print axioms replayByteTranscriptM_concrete_some
#print axioms replayByteTranscriptM_modified_log_changes_output
#print axioms replayByteTranscriptM_dropped_log_returns_none
#print axioms replayByteTranscriptM_corrupted_proof_returns_none
#print axioms check4_stage_costs_positive_and_exact
#print axioms ro_factor_minus_one_bounds
#print axioms cost3_security_theorems_unclamped
#print axioms nonvac_indexByteTraceM_merkle_pinned_leaves

end V2.Cost3.Referee
