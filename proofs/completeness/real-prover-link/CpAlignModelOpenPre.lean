import PlatformWord
import CpAlignModelOpenHelpers

/-!
# CpAlign Stages 18–22 Pure Opening Pre-Helpers (`CpAlignModelOpenPre`)

Lightweight pure helper module (imports only `CpAlignModelOpenHelpers`, zero `CpAlignModelSem`
import) providing:
- `first_eq_round`, `second_eq_round`, `primalFold_final_eq`: direct algebraic equalities from
  G32 `HonestOpeningFolds.{first,second,final}` to PVSim `PTOP.ProtocolRecords.{round,fold}`.
- `foldRow_c1_eq_layerN_open`, `foldRow_c2_eq_layerN_open`, `foldRow_folded_eq_layerN_open`:
  pure Merkle layer congruence lemmas.
- `closedOpening6_success_decompose`: ANF free-variable decomposition of a successful
  `closedOpening6` run (zero zeta-expansion).
- `open_records_extract`: record payload extraction for rows `27..31`.
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open AspisR1 hiding childIndex
open AspisRefine AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningFolds
open AspisRefine.HonestOpeningRows AspisRefine.HonestSparseTree AspisRefine.NodeMerkleW14
open PVSim PVSim.Prelude PVSim.Semantic PVSim.Causal
open PTOP.R2L.S8 PTOP.ProtocolRecords PTOP.Satisfier

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-! ## 1. Direct `HonestOpeningFolds.{first,second,final}` ↔ `PTOP.ProtocolRecords` -/

private theorem childIndex_eq_wire_open {n : Nat} (d : Fin n) (s : Fin 4) :
    AspisR1.childIndex d s = PTOP.ProtocolRecords.wire d s :=
  Fin.ext rfl

private theorem perm_eq_mod4_open (t : Fin 4) :
    PTOP.ProtocolRecords.perm t = (4 - t.val) % 4 := by
  fin_cases t <;> rfl

theorem first_eq_round (mH : HonestOpeningClaims.Coeffs)
    (rr : HonestOpeningClaims.Rows) (gamma kappa : WideExact) (k : Fin 7) :
    wideEquiv.symm (HonestOpeningFolds.first mH rr gamma kappa k) =
      PTOP.ProtocolRecords.round (n := 256)
        (fun i => wideEquiv.symm (HonestOpeningFolds.weights rr kappa i))
        (fun i => wideEquiv.symm (HonestOpeningClaims.batch mH gamma i)) k := by
  unfold HonestOpeningFolds.first HonestOpeningFolds.coefficients
    AspisR1.RoundPairing.roundPolynomial PTOP.ProtocolRecords.round
  rw [← Polynomial.lcoeff_apply, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, perm_eq_mod4_open]
  by_cases h : s.val + (4 - t.val) % 4 = k.val
  · rw [if_pos h, if_pos h, map_mul, map_mul, AspisR1.RoundPairing.quarter, map_inv₀, map_ofNat,
      childIndex_eq_wire_open, childIndex_eq_wire_open, mul_assoc]
  · rw [if_neg h, if_neg h, map_zero, mul_zero]

theorem second_eq_round (mH : HonestOpeningClaims.Coeffs)
    (rr : HonestOpeningClaims.Rows) (gamma kappa a0 : WideExact) (r2 : State) (k : Fin 7) :
    wideEquiv.symm ((HonestOpeningFolds.second mH rr gamma kappa a0 r2).2 k) =
      PTOP.ProtocolRecords.round (n := 64)
        (fun i => wideEquiv.symm (HonestOpeningFolds.w1 rr kappa a0 i))
        (fun i => wideEquiv.symm (HonestOpeningFolds.q1 mH gamma a0 i)) k := by
  unfold HonestOpeningFolds.second HonestOpeningFolds.coefficients
    AspisR1.RoundPairing.roundPolynomial PTOP.ProtocolRecords.round
  dsimp only
  rw [← Polynomial.lcoeff_apply, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, perm_eq_mod4_open]
  by_cases h : s.val + (4 - t.val) % 4 = k.val
  · rw [if_pos h, if_pos h, map_mul, map_mul, AspisR1.RoundPairing.quarter, map_inv₀, map_ofNat,
      childIndex_eq_wire_open, childIndex_eq_wire_open, mul_assoc]
  · rw [if_neg h, if_neg h, map_zero, mul_zero]

theorem primalFold_final_eq (mH : HonestOpeningClaims.Coeffs)
    (gamma a0 a1 : WideExact) (d : Fin 64) :
    AspisR1.RoundPairing.primalFold a1 (HonestOpeningFolds.q1 mH gamma a0) d =
      HonestOpeningFolds.final mH gamma a0 a1 d := rfl

/-! ## 2. Pure Merkle Layer Helpers -/

private theorem saltedLeafAddress_eq_leafInput_open (tag : Fin 256) (p : Bytes) (s : State) :
    AspisRR.Fixed.saltedLeafAddress tag p s = BinMerkle32Leaf.leafInput tag p (bytes s) := rfl

private theorem nodeAddress_eq_ks23_open (l r : State) :
    AspisRR.Fixed.nodeAddress l r = AspisRR.RoundKS23.node (AspisR1.OracleDecisionMultiTree.children l r) := by
  simp [AspisRR.Fixed.nodeAddress, AspisRR.RoundKS23.node, AspisRR.RoundKS9.nodeC,
    AspisR1.OracleDecisionMultiTree.children]

private theorem c2Address_saltedLeaf_open (p : Bytes) (s : State) :
    Semantic.c2Address (AspisRR.Fixed.saltedLeafAddress 0x71 p s) =
      BinMerkle32Leaf.leafInput 0xf1 p (bytes s) := by
  simp [Semantic.c2Address, AspisRR.Fixed.saltedLeafAddress, BinMerkle32Leaf.leafInput]

private theorem c2Address_node_open (l r : State) :
    Semantic.c2Address (AspisRR.Fixed.nodeAddress l r) =
      AspisRR.RoundKS23.node (AspisR1.OracleDecisionMultiTree.children l r) := by
  have h0 : Semantic.c2Address (AspisRR.Fixed.nodeAddress l r) = AspisRR.Fixed.nodeAddress l r := by
    simp [Semantic.c2Address, AspisRR.Fixed.nodeAddress]
  rw [h0, nodeAddress_eq_ks23_open]

private theorem foldedAddress6_saltedLeaf_open (p : Bytes) (s : State) :
    foldedAddress6 (AspisRR.Fixed.saltedLeafAddress 0x71 p s) =
      BinMerkle32Leaf.leafInput 0x72 p (bytes s) := by
  simp [foldedAddress6, AspisRR.Fixed.saltedLeafAddress, BinMerkle32Leaf.leafInput]

private theorem foldedAddress6_node_open (l r : State) :
    foldedAddress6 (AspisRR.Fixed.nodeAddress l r) =
      AspisRR.RoundKS23.node (AspisR1.OracleDecisionMultiTree.children l r) := by
  have h0 : foldedAddress6 (AspisRR.Fixed.nodeAddress l r) = AspisRR.Fixed.nodeAddress l r := by
    simp [foldedAddress6, AspisRR.Fixed.nodeAddress]
  rw [h0, nodeAddress_eq_ks23_open]

private theorem foldRow_eq_layerN_open (x : AspisRR.Public) (H_tree H : Bytes → State)
    (d : PModel.Input) (leaves : Nat → State)
    (hleaf : ∀ i < 2 ^ 18, PModel.leafWord x H_tree d i = leaves i)
    (hnode : ∀ l r, H_tree (frameAddress x (.node l r)) =
      H (AspisRR.RoundKS23.node (AspisR1.OracleDecisionMultiTree.children l r))) :
    ∀ depth, depth ≤ 18 → ∀ pos, pos < 2 ^ (18 - depth) →
      PModel.foldRow x H_tree d depth pos = layerN AspisRR.RoundKS23.node H leaves depth pos := by
  intro depth
  induction depth with
  | zero =>
    intro _ pos hpos
    simpa only [PModel.foldRow, layerN] using hleaf pos hpos
  | succ depth ih =>
    intro hle pos hpos
    have hpow : 2 ^ (18 - depth) = 2 * 2 ^ (18 - (depth + 1)) := by
      have : 18 - depth = (18 - (depth + 1)) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    simp only [PModel.foldRow, PModel.parentRow, layerN]
    rw [ih (by omega) (2 * pos) (by omega), ih (by omega) (2 * pos + 1) (by omega), hnode]

theorem foldRow_c1_eq_layerN_open (x : AspisRR.Public) (H : Bytes → State)
    (d1 : PModel.Input) (c1 : Nat → MixedLeafEncoding.C1) (s : Nat → Nat → State)
    (hpay : ∀ i < 2 ^ 18, d1.payload i = MixedLeafEncoding.encodeC1 (c1 i))
    (hsalt : ∀ i < 2 ^ 18, d1.salt i = s 0 i) :
    ∀ depth, depth ≤ 18 → ∀ pos, pos < 2 ^ (18 - depth) →
      PModel.foldRow x H d1 depth pos =
        layerN AspisRR.RoundKS23.node H
          (fun i => H (BinMerkle32Leaf.leafInput 0x71 (MixedLeafEncoding.encodeC1 (c1 i)) (bytes (s 0 i))))
          depth pos := by
  apply foldRow_eq_layerN_open x H H d1 _
  · intro i hi
    simp only [PModel.leafWord, frameAddress, saltedLeafAddress_eq_leafInput_open, hpay i hi, hsalt i hi]
  · intro l r
    simp only [frameAddress, nodeAddress_eq_ks23_open]

theorem foldRow_c2_eq_layerN_open (x : AspisRR.Public) (H : Bytes → State)
    (d2 : PModel.Input) (c2 : Nat → MixedLeafEncoding.C2) (s : Nat → Nat → State)
    (hpay : ∀ i < 2 ^ 18, d2.payload i = MixedLeafEncoding.encodeC2 (c2 i))
    (hsalt : ∀ i < 2 ^ 18, d2.salt i = s 1 i) :
    ∀ depth, depth ≤ 18 → ∀ pos, pos < 2 ^ (18 - depth) →
      PModel.foldRow x (Semantic.c2Hash H) d2 depth pos =
        layerN AspisRR.RoundKS23.node H
          (fun i => H (BinMerkle32Leaf.leafInput 0xf1 (MixedLeafEncoding.encodeC2 (c2 i)) (bytes (s 1 i))))
          depth pos := by
  apply foldRow_eq_layerN_open x (Semantic.c2Hash H) H d2 _
  · intro i hi
    simp only [PModel.leafWord, Semantic.c2Hash, frameAddress, c2Address_saltedLeaf_open, hpay i hi, hsalt i hi]
  · intro l r
    simp only [Semantic.c2Hash, frameAddress, c2Address_node_open]

theorem foldRow_folded_eq_layerN_open (x : AspisRR.Public) (H : Bytes → State)
    (d3 : PModel.Input) (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (hpay : ∀ i < 2 ^ 18, d3.payload i = FoldedLeafCodec.encodeFolded (v i))
    (hsalt : ∀ i < 2 ^ 18, d3.salt i = s 2 i) :
    ∀ depth, depth ≤ 18 → ∀ pos, pos < 2 ^ (18 - depth) →
      PModel.foldRow x (foldedHash6 H) d3 depth pos =
        layerN AspisRR.RoundKS23.node H
          (fun i => H (BinMerkle32Leaf.leafInput 0x72 (FoldedLeafCodec.encodeFolded (v i)) (bytes (s 2 i))))
          depth pos := by
  apply foldRow_eq_layerN_open x (foldedHash6 H) H d3 _
  · intro i hi
    simp only [PModel.leafWord, foldedHash6, frameAddress, foldedAddress6_saltedLeaf_open, hpay i hi, hsalt i hi]
  · intro l r
    simp only [foldedHash6, frameAddress, foldedAddress6_node_open]

/-! ## 3. ANF `closedOpening6` Decomposition & Record Extraction -/

section
attribute [local irreducible] PVSim.Causal.foldedEvents6 PVSim.Causal.foldedRoot6
  PVSim.Causal.blockAnswers5 PVSim.Causal.queryAnswers5

theorem closedOpening6_success_decompose {C : Type}
    (a : Arith5 C) (m : Material5) (x : AspisRR.Public) (H : Hash)
    (semanticState : State) (attempt : Nat) (ctx : PVSim.Prelude.Context) (seed : State)
    (op : OpeningResult6)
    (hop : op = closedOpening6 a m x H 2 semanticState attempt ctx seed)
    (hcut : op.cut = .success) :
    ∃ (g : Block5) (qv : Vector5 1024) (k : Block5) (w : Vector5 1024)
      (b0 : Block5) (q1 w1 : Vector5 256) (word : Vector5 262144)
      (d3 : PModel.Input) (b1 : Block5) (fm : Vector5 64)
      (qr : QueryReceipt5) (qs : List Nat) (s32 : State),
      g = blockAnswers5 H (H (OpeningFrame5.start 2 semanticState).address) 27
        (a.encode (a.y1 (a.columns (restrictMaterial5 m)) (restrictMaterial5 m).z1)).1 ∧
      qv = a.batch (a.columns (restrictMaterial5 m)) (gammaSample5 g.squeezed) ∧
      k = blockAnswers5 H g.advanced 28 (a.encode (fun _ : Fin 1 => a.inactive qv (restrictMaterial5 m))).1 ∧
      a.weights (restrictMaterial5 m) (ordinarySample5 k.squeezed) = some w ∧
      b0 = blockAnswers5 H k.advanced 29 (a.encode (a.round qv w)).1 ∧
      q1 = a.fold (n := 256) qv (ordinarySample5 b0.squeezed) false ∧
      w1 = a.fold (n := 256) w (ordinarySample5 b0.squeezed) true ∧
      a.evaluate q1 = some word ∧
      d3 = ⟨attempt, fun i => (foldedPayload5 a word i).1,
        answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx seed 0x72 i))⟩ ∧
      b1 = blockAnswers5 H b0.advanced 30 (bytes (foldedRoot6 x H d3 18) ++ (a.encode (a.round q1 w1)).1) ∧
      fm = a.fold (n := 64) q1 (ordinarySample5 b1.squeezed) false ∧
      qr = queryAnswers5 H b1.advanced (a.encode fm).1 ∧
      qr.outcome = .accepted qs s32 ∧
      op.first = [g, k, b0] ∧
      op.second = some b1 ∧
      op.queries = some qr ∧
      op.rho = some (blockAnswers5 H s32 32 []) ∧
      op.tree = foldedEvents6 x H d3 18 := by
  let m' := restrictMaterial5 m
  let cols := a.columns m'
  let g := blockAnswers5 H (H (OpeningFrame5.start 2 semanticState).address) 27
    (a.encode (a.y1 cols m'.z1)).1
  let qv := a.batch cols (gammaSample5 g.squeezed)
  let k := blockAnswers5 H g.advanced 28 (a.encode (fun _ : Fin 1 => a.inactive qv m')).1
  have h1 : op = match a.weights m' (ordinarySample5 k.squeezed) with
      | none => {{ emptyOpening6 .success with
          start := [((OpeningFrame5.start 2 semanticState).address,
            H (OpeningFrame5.start 2 semanticState).address)],
          first := [g, k] } with cut := .weightsAllocation }
      | some w =>
        let b0 := blockAnswers5 H k.advanced 29 (a.encode (a.round qv w)).1
        let q1 := a.fold (n := 256) qv (ordinarySample5 b0.squeezed) false
        let w1 := a.fold (n := 256) w (ordinarySample5 b0.squeezed) true
        let newer : OpeningResult6 :=
          { emptyOpening6 .success with
            start := [((OpeningFrame5.start 2 semanticState).address,
              H (OpeningFrame5.start 2 semanticState).address)],
            first := [g, k] ++ [b0], q1 := some q1 }
        match a.evaluate q1 with
        | none => { newer with cut := .evaluationAllocation }
        | some word =>
          let d3 : PModel.Input := ⟨attempt, fun i => (foldedPayload5 a word i).1,
            answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx seed 0x72 i))⟩
          let b1 := blockAnswers5 H b0.advanced 30
            (bytes (foldedRoot6 x H d3 18) ++ (a.encode (a.round q1 w1)).1)
          let fm := a.fold (n := 64) q1 (ordinarySample5 b1.squeezed) false
          let o2 : OpeningResult6 :=
            { newer with
              saltReads := reads H (saltTrace H ctx seed 0x72),
              tree := foldedEvents6 x H d3 18,
              second := some b1,
              finalMessage := some fm }
          let qr := queryAnswers5 H b1.advanced (a.encode fm).1
          match qr.outcome with
          | .exhausted _ => { o2 with queries := some qr, cut := .queryExhausted }
          | .accepted _ st =>
            { o2 with
              queries := some qr,
              rho := some (blockAnswers5 H st 32 []),
              cut := .success } := by
    rw [hop]; unfold closedOpening6
    rw [ite_eq_right (show (2 : Fin 256) ≠ 2 → False from fun h => h rfl)]
    rfl
  cases hw : a.weights m' (ordinarySample5 k.squeezed) with
  | none =>
    rw [hw] at h1
    have hbad : op.cut = .weightsAllocation := congrArg OpeningResult6.cut h1
    rw [hcut] at hbad; cases hbad
  | some w =>
    rw [hw] at h1
    let b0 := blockAnswers5 H k.advanced 29 (a.encode (a.round qv w)).1
    let q1 := a.fold (n := 256) qv (ordinarySample5 b0.squeezed) false
    let w1 := a.fold (n := 256) w (ordinarySample5 b0.squeezed) true
    let newer : OpeningResult6 :=
      { emptyOpening6 .success with
        start := [((OpeningFrame5.start 2 semanticState).address,
          H (OpeningFrame5.start 2 semanticState).address)],
        first := [g, k] ++ [b0], q1 := some q1 }
    have h2 : op = match a.evaluate q1 with
        | none => { newer with cut := .evaluationAllocation }
        | some word =>
          let d3 : PModel.Input := ⟨attempt, fun i => (foldedPayload5 a word i).1,
            answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx seed 0x72 i))⟩
          let b1 := blockAnswers5 H b0.advanced 30
            (bytes (foldedRoot6 x H d3 18) ++ (a.encode (a.round q1 w1)).1)
          let fm := a.fold (n := 64) q1 (ordinarySample5 b1.squeezed) false
          let o2 : OpeningResult6 :=
            { newer with
              saltReads := reads H (saltTrace H ctx seed 0x72),
              tree := foldedEvents6 x H d3 18,
              second := some b1,
              finalMessage := some fm }
          let qr := queryAnswers5 H b1.advanced (a.encode fm).1
          match qr.outcome with
          | .exhausted _ => { o2 with queries := some qr, cut := .queryExhausted }
          | .accepted _ st =>
            { o2 with
              queries := some qr,
              rho := some (blockAnswers5 H st 32 []),
              cut := .success } := h1
    cases hev : a.evaluate q1 with
    | none =>
      rw [hev] at h2
      have hbad : op.cut = .evaluationAllocation := congrArg OpeningResult6.cut h2
      rw [hcut] at hbad; cases hbad
    | some word =>
      rw [hev] at h2
      let d3 : PModel.Input := ⟨attempt, fun i => (foldedPayload5 a word i).1,
        answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx seed 0x72 i))⟩
      let b1 := blockAnswers5 H b0.advanced 30
        (bytes (foldedRoot6 x H d3 18) ++ (a.encode (a.round q1 w1)).1)
      let fm := a.fold (n := 64) q1 (ordinarySample5 b1.squeezed) false
      let o2 : OpeningResult6 :=
        { newer with
          saltReads := reads H (saltTrace H ctx seed 0x72),
          tree := foldedEvents6 x H d3 18,
          second := some b1,
          finalMessage := some fm }
      let qr := queryAnswers5 H b1.advanced (a.encode fm).1
      have h3 : op = match qr.outcome with
          | .exhausted _ => { o2 with queries := some qr, cut := .queryExhausted }
          | .accepted _ st =>
            { o2 with
              queries := some qr,
              rho := some (blockAnswers5 H st 32 []),
              cut := .success } := h2
      cases hqr : qr.outcome with
      | exhausted _ =>
        rw [hqr] at h3
        have hbad : op.cut = .queryExhausted := congrArg OpeningResult6.cut h3
        rw [hcut] at hbad; cases hbad
      | accepted qs s32 =>
        rw [hqr] at h3
        refine ⟨g, qv, k, w, b0, q1, w1, word, d3, b1, fm, qr, qs, s32,
          rfl, rfl, rfl, hw, rfl, rfl, rfl, hev, rfl, rfl, rfl, rfl, hqr,
          congrArg OpeningResult6.first h3, congrArg OpeningResult6.second h3,
          congrArg OpeningResult6.queries h3, congrArg OpeningResult6.rho h3,
          congrArg OpeningResult6.tree h3⟩

end

private theorem find?_append_left_false_open {α : Type} (p : α → Bool) (A B : List α)
    (hA : ∀ a ∈ A, p a = false) :
    (A ++ B).find? p = B.find? p := by
  induction A with
  | nil => simp
  | cons a rest ih =>
    simp only [List.cons_append, List.find?_cons, hA a List.mem_cons_self]
    exact ih (fun x hx => hA x (List.mem_cons_of_mem a hx))

theorem open_records_extract
    (prior : List PublishedRecord8) (hprior : ∀ r ∈ prior, r.row < 27)
    (g k b0 b1 : Block5) (qr : QueryReceipt5)
    (hg : g.row = 27) (hk : k.row = 28) (hb0 : b0.row = 29) (hb1 : b1.row = 30) :
    let recs := prior ++
      (([g, k, b0].map fun b => PublishedRecord8.mk b.row b.payload) ++
       ((some b1).toList.map fun b => PublishedRecord8.mk b.row b.payload) ++
       ((some qr).toList.map fun q => PublishedRecord8.mk 31 q.payload))
    recordPayload recs 27 = g.payload ∧
    recordPayload recs 28 = k.payload ∧
    recordPayload recs 29 = b0.payload ∧
    recordPayload recs 30 = b1.payload ∧
    recordPayload recs 31 = qr.payload := by
  intro recs
  have hskip : ∀ t, 27 ≤ t →
      recs.find? (fun rec => rec.row == t) =
      ([PublishedRecord8.mk 27 g.payload, PublishedRecord8.mk 28 k.payload,
        PublishedRecord8.mk 29 b0.payload, PublishedRecord8.mk 30 b1.payload,
        PublishedRecord8.mk 31 qr.payload]).find? (fun rec => rec.row == t) := by
    intro t ht
    unfold recs
    rw [find?_append_left_false_open]
    · simp only [List.map_cons, List.map_nil, Option.toList_some, List.cons_append, List.nil_append,
        hg, hk, hb0, hb1]
    · intro a ha
      have := hprior a ha
      simp only [beq_eq_false_iff_ne]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold recordPayload
    rw [hskip _ (by omega)]
    rfl

end CpAlign
end
