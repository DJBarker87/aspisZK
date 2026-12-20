import Cost2.NonVacuity
import GeomDec.Soundness

/-!
# Independent Referee Probes for `docs/v2-128/lean436/Cost2/*` and `XCOST2.md`

Checks every requirement of the referee brief against `Cost2/*` and the merged `GeomDec/*`:
1. Agreement between `Cost2` (`stereoScaleM`, `decodeLeavesV2ScaledM`, `v2EquivF_comp`,
   `v2Packing_comp`, `sampleF5M`) and `GeomDec` (`dFactor`, `v2ScaledLayout`, `v2EquivFDec`,
   `v2PackingDec`, `ordinarySampleFCarry`), together with two concrete mismatches:
   (a) `Cost2/NonVacuity.lean` constructs 514/162/162-byte leaves that `GeomDec`'s strict
       546/194/194-byte leaf decoders reject;
   (b) `extractFromTrieV2M` / `extractCampaignV2M` still call unscaled `decodeLeavesV2M`
       (paired with unscaled `Geom.v2Layout`) rather than `decodeLeavesV2ScaledM` /
       `GeomDec.v2ScaledLayout`, disagreeing with `rawFoldPhi` on honest unscaled wire leaves.
2. Joint instantiation of `Codes v2Geometry` and `RealizesGeometry2 v2Geometry v2TableA v2TableB`
   with no contradictory hypothesis.
3. Shared-trie `extractCampaignV2M` output equality and theorem-linked `Cost2/Security.lean`
   bounds.
4. Strictly positive lower bounds on every extraction stage (no zero-cost stage by construction),
   alongside a constructive probe proving that `replayTranscriptM`'s `formatOK`, opening M31
   checks, and 1,369 `replayDigs` lookups are discarded by `extractFromTrieV2M`.
5. Proof that `poseidonBound t h < 1` forces `t < p^10` and `poseidonBound t h = poseidonCR t + poseidonPre t h < 1`
   (the `[0, 1]` clamp hides nothing in any proved security theorem).
6. Exact `decodeLeavesV2ScaledM` total (`99,014,690,126 < 2^37`) and non-vacuity checks.
-/

namespace V2.Cost2.Referee

open Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost2.Security V2.Cost2.NonVacuity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### 1. Signature audit of `Cost2` headline theorems -/

#check @V2.Cost2.v2Geometry_realizes
#check @V2.Cost2.extractCampaignV2M_eq_metered_recover
#check @V2.Cost2.extractCampaignV2M_total_bound
#check @V2.Cost2.extractUnsharedCampaignV2M_total_bound
#check @V2.Cost2.v2_costed_campaign_transform
#check @V2.Cost2.v2_costed_transform
#check @V2.Cost2.v2_costed_campaign_byteOracle
#check @V2.Cost2.v2_costed_byteOracle
#check @V2.Cost2.Security.campaign_security_with_extractor
#check @V2.Cost2.Security.byteOracle_security_with_extractor

/-! ### 2. Check (1): Agreement between `Cost2` and `GeomDec` -/

/-- `Cost2.stereoScaleM v2TableA v2TableB u` equals `GeomDec.dFactor u s` on every fibre and lane. -/
theorem stereoScaleM_eq_geomDec_dFactor (u : Line₁) (s : Lane) :
    (if s.val < 2 then (stereoScaleM v2TableA v2TableB u).val.1
     else (stereoScaleM v2TableA v2TableB u).val.2) = dFactor u s :=
  stereoScaleM_v2_eq u s

private theorem decodeC1LeafScaledM_val (d01 d23 : M) (x : Exchange.Bytes) (s : Lane) :
    (decodeC1LeafScaledM d01 d23 x).val s =
      let d := if s.val < 2 then d01 else d23
      (fun j => d * ((decodeC1LeafM x).val s).1 j,
       (F5.mulMM d ((decodeC1LeafM x).val s).2).val) := by
  rw [decodeC1LeafScaledM, bind_val, tabM_val]
  dsimp only
  rw [bind_val, tabM_val, bind_val, mk_pure_val]
  rfl

private theorem decodeC2LeafScaledM_val (d01 d23 : M) (x : Exchange.Bytes) (s : Lane) (h : Fin 2) :
    (decodeC2LeafScaledM d01 d23 x).val s h =
      let d := if s.val < 2 then d01 else d23
      (F5.mulMM d ((decodeC2LeafM x).val s h)).val := by
  rw [decodeC2LeafScaledM, bind_val, tabM_val]
  dsimp only
  rw [tabM_val]

private theorem decodeLeavesV2ScaledM_val (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (leaves : Leaves Exchange.Bytes) :
    (decodeLeavesV2ScaledM tableA tableB leaves).val = {
      baseWord   := fun c => ((decodeC1LeafScaledM (stereoScaleM tableA tableB c.1).val.1
        (stereoScaleM tableA tableB c.1).val.2 (leaves.first c.1)).val c.2).1
      maskWord   := fun c => ((decodeC1LeafScaledM (stereoScaleM tableA tableB c.1).val.1
        (stereoScaleM tableA tableB c.1).val.2 (leaves.first c.1)).val c.2).2
      helperWord := fun c => (decodeC2LeafScaledM (stereoScaleM tableA tableB c.1).val.1
        (stereoScaleM tableA tableB c.1).val.2 (leaves.second c.1)).val c.2
      Vword      := fun u => (decodeFoldLeafM (leaves.folded u.1)).val u.2
    } := by
  rw [decodeLeavesV2ScaledM, bind_val, gridM_val, bind_val, gridM_val, bind_val, gridM_val,
    bind_val, tabM_val, mk_pure_val]

private theorem decodeLeavesV2M_val' (leaves : Leaves Exchange.Bytes) :
    (decodeLeavesV2M leaves).val = {
      baseWord   := fun c => ((decodeC1LeafM (leaves.first c.1)).val c.2).1
      maskWord   := fun c => ((decodeC1LeafM (leaves.first c.1)).val c.2).2
      helperWord := fun c => (decodeC2LeafM (leaves.second c.1)).val c.2
      Vword      := fun u => (decodeFoldLeafM (leaves.folded u.1)).val u.2
    } := by
  rw [decodeLeavesV2M, bind_val, gridM_val, bind_val, gridM_val, bind_val, tabM_val, mk_pure_val]

/-- `Cost2.decodeLeavesV2ScaledM v2TableA v2TableB` agrees identically with `GeomDec.v2ScaledLayout`
on every C1, C2, and folded leaf byte array. -/
theorem decodeLeavesV2ScaledM_eq_v2ScaledLayout (leaves : Leaves Exchange.Bytes) :
    let dl := (decodeLeavesV2ScaledM v2TableA v2TableB leaves).val
    (∀ (c : Circle) (j : Fin 27),
      dl.baseWord c j = (v2ScaledLayout.c1 c.1 (leaves.first c.1) c.2).1 j) ∧
    (∀ (c : Circle),
      (dl.maskWord c).toF = (v2ScaledLayout.c1 c.1 (leaves.first c.1) c.2).2) ∧
    (∀ (c : Circle) (h : Fin 2),
      (dl.helperWord c h).toF = v2ScaledLayout.c2 c.1 (leaves.second c.1) c.2 h) ∧
    (∀ (u : Line₁),
      (dl.Vword u).toG = v2ScaledLayout.fold u.1 (leaves.folded u.1) u.2) := by
  have hdec := decodeLeavesV2M_matches_v2Layout leaves
  rw [decodeLeavesV2M_val'] at hdec
  dsimp only at hdec ⊢
  rw [decodeLeavesV2ScaledM_val]
  refine ⟨fun c j => ?_, fun c => ?_, fun c h => ?_, fun u => ?_⟩
  · dsimp only [v2ScaledLayout]
    rw [decodeC1LeafScaledM_val, stereoScaleM_eq_geomDec_dFactor c.1 c.2]
    exact congrArg (dFactor c.1 c.2 * ·) (hdec.1 c j)
  · dsimp only [v2ScaledLayout]
    rw [decodeC1LeafScaledM_val, F5.toF_mulMM, stereoScaleM_eq_geomDec_dFactor c.1 c.2]
    exact congrArg (bHom (dFactor c.1 c.2) * ·) (hdec.2.1 c)
  · dsimp only [v2ScaledLayout]
    rw [decodeC2LeafScaledM_val, F5.toF_mulMM, stereoScaleM_eq_geomDec_dFactor c.1 c.2]
    exact congrArg (bHom (dFactor c.1 c.2) * ·) (hdec.2.2.1 c h)
  · exact hdec.2.2.2 u

private theorem quinticBasis_toF_eq (a : F5) :
    Exchange.Payload.quinticBasis a.toF = a.toVec := by
  have h : Exchange.Payload.quinticBasis a.toF = (F5.fromF a.toF).toVec := by
    funext j; fin_cases j <;> rfl
  rw [h, F5.fromF_toF]

private theorem f5OfBaseP_toVec_eq_natToDigits5 (n : ℕ) :
    (f5OfBaseP n).toVec = natToDigits5 n := by
  funext k
  fin_cases k <;> simp [f5OfBaseP, F5.toVec, natToDigits5]

/-- `Cost2.v2EquivF_comp` agrees pointwise with `GeomDec.v2EquivFDec` on all `p^5` indices. -/
theorem v2EquivF_comp_eq_v2EquivFDec (i : Fin RO.orderF) :
    v2EquivF_comp i = v2EquivFDec i := by
  apply Exchange.Payload.quinticBasis.injective
  unfold v2EquivF_comp v2EquivFDec
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change Exchange.Payload.quinticBasis (f5OfBaseP i.val).toF = natToDigits5 i.val
  rw [quinticBasis_toF_eq, f5OfBaseP_toVec_eq_natToDigits5]

/-- `Cost2.sampleF5M` matches `GeomDec.ordinarySampleFCarry` (`ordinary_sample_f`) on all
256-bit SHA-256 digests. -/
theorem sampleF5M_eq_ordinarySampleFCarry (block : RO.Digest) :
    Exchange.Payload.quinticBasis (sampleF5M block).val.toF = ordinarySampleFCarry block := by
  rw [sampleF5M_toF, ← reduce_v2EquivFDec_eq_ordinarySampleF]
  unfold RO.reduce
  rw [v2EquivF_comp_eq_v2EquivFDec]

private theorem g10EquivPair_eq_pairToG (v : Fin 2 → F) :
    g10EquivPair v = pairToG (v 0, v 1) := by
  apply Exchange.Payload.limbs.injective
  have h1 : ∀ z : G, Exchange.Payload.limbs z = fun j k =>
      (if j.val = 0 then (G10.fromG z).lo else (G10.fromG z).hi).toVec k := by
    intro z; funext j k; fin_cases j <;> fin_cases k <;> rfl
  funext j
  fin_cases j
  · dsimp only
    change Exchange.Payload.limbs (g10EquivPair v) 0 = Exchange.Payload.limbs (pairToG (v 0, v 1)) 0
    rw [(limbs_pairToG (v 0) (v 1)).1]
    funext k
    rw [h1]
    simp only [g10EquivPair, Equiv.coe_fn_mk, G10.fromG_toG, Fin.val_zero, ↓reduceIte]
    have hq : Exchange.Payload.quinticBasis (v 0) = (F5.fromF (v 0)).toVec := by
      funext m; fin_cases m <;> rfl
    rw [hq]
  · dsimp only
    change Exchange.Payload.limbs (g10EquivPair v) 1 = Exchange.Payload.limbs (pairToG (v 0, v 1)) 1
    rw [(limbs_pairToG (v 0) (v 1)).2]
    funext k
    rw [h1]
    simp only [g10EquivPair, Equiv.coe_fn_mk, G10.fromG_toG, Fin.val_one, one_ne_zero, ↓reduceIte]
    have hq : Exchange.Payload.quinticBasis (v 1) = (F5.fromF (v 1)).toVec := by
      funext m; fin_cases m <;> rfl
    rw [hq]

/-- `Cost2.v2Packing_comp` agrees pointwise with `GeomDec.v2PackingDec` across all 15 stages. -/
theorem v2Packing_comp_eq_v2PackingDec :
    ∀ (i : Test),
      (fun x => v2Packing_comp i x) =
        fun x => v2PackingDec i (by
          cases i <;> exact x) := by
  intro i
  cases i
  · funext v; rfl
  · funext v; rfl
  · funext v; rfl
  · funext v; rfl
  · funext v; rfl
  · funext v; rfl
  · funext v; rfl
  · funext v; funext j
    let v' : Fin 58 → F := v
    exact g10EquivPair_eq_pairToG (fun b : Fin 2 => v' ⟨2 * j.val + b.val, by omega⟩)
  · funext v; rfl
  · funext v; exact g10EquivPair_eq_pairToG v
  · funext v; exact g10EquivPair_eq_pairToG v
  · funext v; rfl
  · funext v; rfl
  · funext v; rfl
  · funext v; rfl

/-! ### 3. Check (1) mismatches: leaf lengths (514/162/162 vs 546/194/194) and unscaled extractor -/

/-- Mismatch 1B: `Cost2/NonVacuity.lean` constructs 514/162/162-byte leaves (32 bytes short of
the pinned 546/194/194-byte leaves with 32-byte salt), so all three are rejected by `GeomDec`'s
strict canonical leaf decoders. -/
theorem nonvac_leaves_rejected_by_geomDec_strict :
    decodeC1LeafStrict realC1Leaf = none ∧
    decodeC2LeafStrict realC2Leaf = none ∧
    decodeFoldLeafStrict realFoldLeaf = none := by
  have ⟨h1, h2, h3⟩ := realLeaf_lengths
  refine ⟨?_, ?_, ?_⟩
  · unfold decodeC1LeafStrict
    exact ite_eq_right_iff.mpr fun h => by omega
  · unfold decodeC2LeafStrict
    exact ite_eq_right_iff.mpr fun h => by omega
  · unfold decodeFoldLeafStrict
    exact ite_eq_right_iff.mpr fun h => by omega

/-- Mismatch 1A: `decodeLeavesV2M` (used by `extractFromTrieV2M`/`extractCampaignV2M`) disagrees
with `decodeLeavesV2ScaledM` / `v2ScaledLayout` on any nonzero unscaled wire leaf, because
`dFactor u s ≠ 1` on every V2 fibre and lane. -/
theorem decodeLeavesV2M_ne_scaled_on_nonzero_wire :
    let leaf : Exchange.Bytes := [0x10, 0x71, 1, 0, 0, 0] ++ List.replicate 540 0
    let leaves : Leaves Exchange.Bytes := ⟨fun _ => leaf, fun _ => [], fun _ => []⟩
    (decodeLeavesV2M leaves).val.baseWord ((0, 0), 0) 0 ≠
      (decodeLeavesV2ScaledM v2TableA v2TableB leaves).val.baseWord ((0, 0), 0) 0 := by
  intro leaf leaves heq
  have hraw : (decodeLeavesV2M leaves).val.baseWord ((0, 0), 0) 0 = (1 : M) := by
    have h := (decodeLeavesV2M_matches_v2Layout leaves).1 ((0, 0), 0) 0
    rw [h]
    change (Exchange.Payload.word leaf 2 : M) = 1
    decide
  have hsc : (decodeLeavesV2ScaledM v2TableA v2TableB leaves).val.baseWord ((0, 0), 0) 0 =
      dFactor (0, 0) 0 := by
    have h := (decodeLeavesV2ScaledM_eq_v2ScaledLayout leaves).1 ((0, 0), 0) 0
    rw [h]
    change dFactor (0, 0) 0 * (Exchange.Payload.word leaf 2 : M) = dFactor (0, 0) 0
    have hw : (Exchange.Payload.word leaf 2 : M) = 1 := by decide
    rw [hw, mul_one]
  rw [hraw, hsc] at heq
  exact dFactor_ne_one (0, 0) 0 heq.symm

/-! ### 4. Check (2): Joint `Codes` and `RealizesGeometry2` on `v2Geometry` -/

theorem v2Geometry_joint_codes_and_realizes :
    Nonempty (Codes v2Geometry) ∧ RealizesGeometry2 v2Geometry v2TableA v2TableB :=
  ⟨⟨v2Codes⟩, v2Geometry_realizes⟩

/-! ### 5. Check (4): Strictly positive stage costs and `replayTranscriptM` dead-code probe -/

theorem stage_costs_strictly_positive
    (t : Trie (ℕ × Key Exchange.Bytes)) (wt : WireTranscript) (rd : RootDigests)
    (leaves : Leaves Exchange.Bytes) (baseW : Circle → Fin 27 → M) (idx : Mid → Line₁)
    (s : Payment.Statement) (w : Witness M) (sub : WireSubmission) (scan : Scan) :
    122761 ≤ (replayTranscriptM t wt).cost.total ∧
    99090432 ≤ (recoverLeavesV2M t rd).cost.total ∧
    (decodeLeavesV2M leaves).cost.total = 3893362688 ∧
    (decodeLeavesV2ScaledM v2TableA v2TableB leaves).cost.total = 4312793088 ∧
    (assembleM2 v2TableA v2TableB baseW idx).cost.total = 326144 ∧
    130337 ≤ (checkWitnessFullM s w).cost.total ∧
    0 < (extractFromTrieV2M v2TableA v2TableB t sub scan).cost.total := by
  have hrep : 122761 ≤ (replayTranscriptM t wt).cost.total := by
    simp only [replayTranscriptM, bind_cost, mk_pure_cost, OpCost.add_zero, tickCmp, tickRead,
      tabM_cost, readByteM, decodeM31M_cost, decodeFinalM_cost, sampleAffineBatchM_cost,
      sampleG10M_cost, sumFin_const, OpCost.total_add, OpCost.total_smul]
    have hnn : 0 ≤ (sumFin fun k : Fin 1369 => (lookupBeforeM t wt.replayCutoff (wt.replayDigs k)).cost).total :=
      Nat.zero_le _
    simp only [OpCost.total, OpCost.ofCmp, OpCost.ofRead, decodeM31Cost, decodeFinalCost,
      decodeG10Cost, sampleG10Cost, sampleF5Cost,
      OpCost.smul_fieldAdd, OpCost.smul_fieldMul, OpCost.smul_fieldInv, OpCost.smul_cmp,
      OpCost.smul_memRead, OpCost.smul_trieStep] at hnn ⊢
    omega
  have hrec : 99090432 ≤ (recoverLeavesV2M t rd).cost.total := by
    have hleaf : ∀ (c : ℕ) (d : Digest) (idx : ℕ),
        OpCost.ofCmp 21 ≤ (trieLeafIdxM t c d [] idx).cost := by
      intro c d idx
      simp only [trieLeafIdxM, bind_cost, mk_pure_cost, OpCost.add_zero, pathBitsM_cost]
      have h21 : 21 • OpCost.ofCmp 1 = OpCost.ofCmp 21 := rfl
      rw [h21]
      have h0 : OpCost.ofCmp 21 + 0 ≤ OpCost.ofCmp 21 + (trieDescendM t c d (pathBitsM idx 21).val).cost :=
        OpCost.add_le_add (OpCost.le_refl _) (OpCost.zero_le _)
      rwa [OpCost.add_zero] at h0
    have hconst_le : ∀ {n : ℕ} (f : Fin n → OpCost) (c : OpCost),
        (∀ i, c ≤ f i) → n • c ≤ sumFin f := fun f c hc => by
      rw [← sumFin_const _ c]
      exact sumFin_le hc
    have hg1_c : (524288 * 4) • OpCost.ofCmp 21 ≤
        (gridM fun i : Line₁ =>
          trieLeafIdxM t (rootCutoffM t rd.firstAns).val rd.firstDigest [] (4 * i.1.val + i.2.val)).cost := by
      rw [gridM_cost, OpCost.mul_smul]
      exact hconst_le _ _ fun v => hconst_le _ _ fun s => hleaf _ _ _
    have hg2_c : (524288 * 4) • OpCost.ofCmp 21 ≤
        (gridM fun i : Line₁ =>
          trieLeafIdxM t (rootCutoffM t rd.secondAns).val rd.secondDigest [] (4 * i.1.val + i.2.val)).cost := by
      rw [gridM_cost, OpCost.mul_smul]
      exact hconst_le _ _ fun v => hconst_le _ _ fun s => hleaf _ _ _
    have hg3_c : 524288 • OpCost.ofCmp 21 ≤
        (tabM fun i : Line₂ =>
          trieLeafIdxM t (rootCutoffM t rd.foldedAns).val rd.foldedDigest [] i.val).cost := by
      rw [tabM_cost]
      exact hconst_le _ _ fun v => hleaf _ _ _
    have hg1 := OpCost.total_le_of_le hg1_c
    have hg2 := OpCost.total_le_of_le hg2_c
    have hg3 := OpCost.total_le_of_le hg3_c
    rw [OpCost.total_smul] at hg1 hg2 hg3
    have hc21 : (OpCost.ofCmp 21).total = 21 := rfl
    rw [hc21] at hg1 hg2 hg3
    simp only [recoverLeavesV2M, bind_cost, mk_pure_cost, OpCost.add_zero, OpCost.total_add]
    omega
  have hdec : (decodeLeavesV2M leaves).cost.total = 3893362688 := by
    rw [decodeLeavesV2M_cost, decodeLeavesV2Cost_exact.2.2]
  have hdecs : (decodeLeavesV2ScaledM v2TableA v2TableB leaves).cost.total = 4312793088 := by
    rw [decodeLeavesV2ScaledM_cost]; rfl
  have hasm : (assembleM2 v2TableA v2TableB baseW idx).cost.total = 326144 := by
    have heq : (assembleM2 v2TableA v2TableB baseW idx).cost = assembleCost2 := by
      simp only [assembleM2, gridM_cost, bind_cost, readAt, assembleRowM2_cost, sumFin_const]
      rfl
    rw [heq, assembleCost2_exact.2.2]
  have hchk : 130337 ≤ (checkWitnessFullM s w).cost.total := by
    rw [checkWitnessFullM, bind_cost, bind_cost, bind_cost, bind_cost, mk_pure_cost,
      OpCost.add_zero, OpCost.total_add, OpCost.total_add, OpCost.total_add]
    change 130337 ≤ 455 + (20 + ((Cost.checkWitnessM s w).cost.total + 129862))
    omega
  have htot : 0 < (extractFromTrieV2M v2TableA v2TableB t sub scan).cost.total := by
    rw [extractFromTrieV2M, bind_cost, bind_cost, bind_cost, OpCost.total_add, OpCost.total_add,
      OpCost.total_add, decodeLeavesV2M_cost, decodeLeavesV2Cost_exact.2.2]
    omega
  exact ⟨hrep, hrec, hdec, hdecs, hasm, hchk, htot⟩

private theorem replayTranscriptM_live_fields (t : Trie (ℕ × Key Exchange.Bytes))
    (wt : WireTranscript) :
    let rc := (replayTranscriptM t wt).val
    rc.finalCoeff = (decodeFinalM (Exchange.Strict.Sequential.slice wt.proofBytes 10392 2560)).val ∧
    rc.gCoeff = (sampleAffineBatchM wt.affineDigs).val ∧
    rc.alpha0 = (sampleG10M (wt.fold0Digs 0) (wt.fold0Digs 1)).val ∧
    rc.alpha1 = (sampleG10M (wt.fold1Digs 0) (wt.fold1Digs 1)).val := by
  simp only [replayTranscriptM, bind_val, mk_pure_val, tickCmp, tickRead, and_self]

/-- Constructive dead-code audit of `replayTranscriptM`: replacing `pubBytes`, `claimsBytes`,
`replayDigs`, `replayCutoff`, and the non-final bytes of `proofBytes` (including the 16-byte
wire magic header) leaves `(extractFromTrieV2M ...).val` identically unchanged. -/
theorem replayTranscriptM_dead_fields_no_effect
    (t : Trie (ℕ × Key Exchange.Bytes)) (sub₁ sub₂ : WireSubmission) (scan : Scan)
    (hs : sub₁.s = sub₂.s)
    (hroots : sub₁.wt.roots = sub₂.wt.roots)
    (haff : sub₁.wt.affineDigs = sub₂.wt.affineDigs)
    (hf0 : sub₁.wt.fold0Digs = sub₂.wt.fold0Digs)
    (hf1 : sub₁.wt.fold1Digs = sub₂.wt.fold1Digs)
    (hfin : Exchange.Strict.Sequential.slice sub₁.wt.proofBytes 10392 2560 =
            Exchange.Strict.Sequential.slice sub₂.wt.proofBytes 10392 2560) :
    (extractFromTrieV2M v2TableA v2TableB t sub₁ scan).val =
      (extractFromTrieV2M v2TableA v2TableB t sub₂ scan).val := by
  have h1 := replayTranscriptM_live_fields t sub₁.wt
  have h2 := replayTranscriptM_live_fields t sub₂.wt
  dsimp only at h1 h2
  rw [extractFromTrieV2M, extractFromTrieV2M, bind_val, bind_val, bind_val,
    bind_val, bind_val, bind_val]
  dsimp only
  rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
    hs, hroots, haff, hf0, hf1, hfin]

/-! ### 6. Check (5): `[0, 1]` clamp in `poseidonBound` hides nothing when bound `< 1` -/

/-- Whenever `poseidonBound t h < 1`, the domain guard `t < p^10` holds, the `min 1` clamp is
inactive (`poseidonBound t h = poseidonCR t + poseidonPre t h`), and the raw unclamped sum is
strictly below `1`. -/
theorem poseidonBound_lt_one_unclamped (t h : ℕ) (hlt : poseidonBound t h < 1) :
    (t : ℚ) < pM ^ 10 ∧
    poseidonBound t h = poseidonCR t + poseidonPre t h ∧
    poseidonCR t + poseidonPre t h < 1 := by
  unfold poseidonBound at hlt ⊢
  by_cases hdom : (t : ℚ) < pM ^ 10
  · simp only [hdom, ↓reduceIte] at hlt
    have hraw : poseidonCR t + poseidonPre t h < 1 := by
      by_contra hge
      push Not at hge
      rw [min_eq_left hge] at hlt
      exact lt_irrefl 1 hlt
    refine ⟨hdom, ?_, hraw⟩
    simp only [hdom, ↓reduceIte, min_eq_right hraw.le]
  · simp only [hdom, ↓reduceIte] at hlt
    exact absurd hlt (lt_irrefl 1)

/-- All proved regimes in `Cost2/Security.lean` sit strictly below the clamp (`< 1`). -/
theorem security_theorems_unclamped :
    let t_fresh := reductionWorkShared 0 0 1 (baselineAdversaryWork 0 0 1)
    let t_q120  := reductionWorkShared (2 ^ 120) 0 1 (baselineAdversaryWork (2 ^ 120) 0 1)
    let t_sh40  := reductionWorkShared (2 ^ 96) 0 (2 ^ 40) (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40))
    let t_un40  := reductionWorkUnshared (2 ^ 96) 0 (2 ^ 40) (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40))
    let t_k116  := extractorWorkShared 0 0 (2 ^ 116)
    poseidonBound t_fresh 1 = poseidonCR t_fresh + poseidonPre t_fresh 1 ∧
    poseidonBound t_q120 1 = poseidonCR t_q120 + poseidonPre t_q120 1 ∧
    poseidonBound t_sh40 1 = poseidonCR t_sh40 + poseidonPre t_sh40 1 ∧
    poseidonBound t_un40 1 = poseidonCR t_un40 + poseidonPre t_un40 1 ∧
    poseidonBound t_k116 1 = poseidonCR t_k116 + poseidonPre t_k116 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (poseidonBound_lt_one_unclamped _ 1 (fresh_submission_133_bits.2.1.trans (by norm_num))).2.1
  · exact (poseidonBound_lt_one_unclamped _ 1 (adaptive_Q120_bound.1.trans (by norm_num))).2.1
  · exact (poseidonBound_lt_one_unclamped _ 1 (adaptive_Q96_k40_shared_bound.1.trans (by norm_num))).2.1
  · exact (poseidonBound_lt_one_unclamped _ 1 (unshared_Q96_k40_collapse.2.trans (by norm_num))).2.1
  · exact (poseidonBound_lt_one_unclamped _ 1 (multi_extraction_safe_below_crossing.trans (by norm_num))).2.1

/-! ### 7. Check (6) & (7): Scaled per-acceptance bound and witness non-triviality -/

theorem scaled_perAcceptance_exact :
    (perAcceptanceCost2.total + (decodeLeavesV2ScaledCost.total - decodeLeavesV2Cost.total)) =
      99014690126 ∧
    99014690126 < 2 ^ 37 := by
  constructor <;> decide

theorem nonvac_witness_nontrivial :
    validTable 1008 ⟨10, by decide⟩ = (110 : M) ∧
    (validTable 1008 ⟨10, by decide⟩) ≠ 0 := by
  have hv : validTable 1008 ⟨10, by decide⟩ = (110 : M) := by simp [validTable]
  exact ⟨hv, by rw [hv]; decide⟩

#print axioms stereoScaleM_eq_geomDec_dFactor
#print axioms decodeLeavesV2ScaledM_eq_v2ScaledLayout
#print axioms v2EquivF_comp_eq_v2EquivFDec
#print axioms sampleF5M_eq_ordinarySampleFCarry
#print axioms v2Packing_comp_eq_v2PackingDec
#print axioms nonvac_leaves_rejected_by_geomDec_strict
#print axioms decodeLeavesV2M_ne_scaled_on_nonzero_wire
#print axioms v2Geometry_joint_codes_and_realizes
#print axioms stage_costs_strictly_positive
#print axioms replayTranscriptM_dead_fields_no_effect
#print axioms poseidonBound_lt_one_unclamped
#print axioms security_theorems_unclamped
#print axioms scaled_perAcceptance_exact
#print axioms nonvac_witness_nontrivial

end V2.Cost2.Referee
