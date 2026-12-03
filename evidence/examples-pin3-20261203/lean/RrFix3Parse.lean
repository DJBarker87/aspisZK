import R1SemanticPublicWireRoundTrip
import R2LCompileBankCanonical
import R2LCompileCanonicalBridge
import R2LCompileNextFrontier
import R2LCompileCanonicalSource
import R2LCompileSerializeSuffix
import R2LCompilePublicShape
import R2LInhabStmt

/-! General semantic-public parsing theorem for every compiled relayer payment (`I3.CompileReturn32`)
at the frozen `pin3` format.

Imports ONLY the compiler/wire lane (no soundness-lane or multi-payment composition imports),
compiling comfortably under `-M5000`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

noncomputable section

namespace ManySpend.RrFix3

open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_semantic_terminal pair_forest_trace
open PTOP.R2L PTOP.R2L.Compile PTOP.R2L.Inhab
open AspisR1.SemanticPublicWire AspisR1.SemanticPublicWireRoundTrip
open AspisR1.RetainedFieldByteCodec AspisR1.RetainedExactLimbCodec
open AspisR1.PublicFieldBlockCodec AspisR1.ExactLeafFieldCodec AspisR1.PublicIndexListCodec

/-! ### 1. Exact byte-level agreement between Aeneas `to_le_bytes` and the wire codecs -/

private theorem u32_to_le_bytes_map_modelByte (x : U32) :
    (core.num.U32.to_le_bytes x).val.map Compile.modelByte =
      List.ofFn (AspisR1.RetainedFieldByteCodec.encodeWordLE
        ⟨x.val, by have hx := x.hmax; simpa [AspisR1.RetainedFieldByteCodec.rawWordCount] using hx⟩) := by
  let b0 : BitVec 8 := BitVec.setWidth 8 x.bv
  let b1 : BitVec 8 := BitVec.setWidth 8 (x.bv >>> 8)
  let b2 : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 24 (x.bv >>> 8) >>> 8)
  let b3 : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 16 (BitVec.setWidth 24 (x.bv >>> 8) >>> 8) >>> 8)
  have hbv : x.bv.toLEBytes = [b0, b1, b2, b3] := by
    simp [b0, b1, b2, b3, BitVec.toLEBytes]
  let f : AspisR1.RetainedFieldByteCodec.WordBytes :=
    ![⟨b0.toNat, b0.isLt⟩, ⟨b1.toNat, b1.isLt⟩, ⟨b2.toNat, b2.isLt⟩, ⟨b3.toNat, b3.isLt⟩]
  have hlist : (core.num.U32.to_le_bytes x).val.map Compile.modelByte = List.ofFn f := by
    unfold core.num.U32.to_le_bytes
    rw [Array.from_val, hbv]
    rfl
  have hdec : AspisR1.RetainedFieldByteCodec.decodeWordLE f =
      ⟨x.val, by have hx := x.hmax; simpa [AspisR1.RetainedFieldByteCodec.rawWordCount] using hx⟩ := by
    apply Fin.ext
    change b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat = x.bv.toNat
    simp only [b0, b1, b2, b3, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.reducePow]
    have hx : x.bv.toNat < 2 ^ 32 := x.bv.isLt
    omega
  rw [hlist, ← hdec, AspisR1.RetainedFieldByteCodec.encodeWordLE_decodeWordLE]

private theorem u64_to_le_bytes_map_modelByte (x : U64) :
    (core.num.U64.to_le_bytes x).val.map Compile.modelByte =
      AspisR1.PublicIndexListCodec.encode
        ⟨x.val, by have hx := x.hmax; simpa using hx⟩ := by
  let b0 : BitVec 8 := BitVec.setWidth 8 x.bv
  let b1 : BitVec 8 := BitVec.setWidth 8 (x.bv >>> 8)
  let b2 : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 56 (x.bv >>> 8) >>> 8)
  let b3 : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 48 (BitVec.setWidth 56 (x.bv >>> 8) >>> 8) >>> 8)
  let b4 : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 40 (BitVec.setWidth 48 (BitVec.setWidth 56 (x.bv >>> 8) >>> 8) >>> 8) >>> 8)
  let b5 : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.setWidth 40 (BitVec.setWidth 48 (BitVec.setWidth 56 (x.bv >>> 8) >>> 8) >>> 8) >>> 8) >>> 8)
  let b6 : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 24 (BitVec.setWidth 32 (BitVec.setWidth 40 (BitVec.setWidth 48 (BitVec.setWidth 56 (x.bv >>> 8) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8)
  let b7 : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 16 (BitVec.setWidth 24 (BitVec.setWidth 32 (BitVec.setWidth 40 (BitVec.setWidth 48 (BitVec.setWidth 56 (x.bv >>> 8) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8)
  have hbv : x.bv.toLEBytes = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    simp [b0, b1, b2, b3, b4, b5, b6, b7, BitVec.toLEBytes]
  let f : AspisR1.PublicIndexCodec.IndexBytes :=
    ![⟨b0.toNat, b0.isLt⟩, ⟨b1.toNat, b1.isLt⟩, ⟨b2.toNat, b2.isLt⟩, ⟨b3.toNat, b3.isLt⟩,
      ⟨b4.toNat, b4.isLt⟩, ⟨b5.toNat, b5.isLt⟩, ⟨b6.toNat, b6.isLt⟩, ⟨b7.toNat, b7.isLt⟩]
  have hlist : (core.num.U64.to_le_bytes x).val.map Compile.modelByte = List.ofFn f := by
    unfold core.num.U64.to_le_bytes
    rw [Array.from_val, hbv]
    rfl
  have hdec : AspisR1.PublicIndexListCodec.decode (List.ofFn f) =
      some ⟨x.val, by have hx := x.hmax; simpa using hx⟩ := by
    unfold AspisR1.PublicIndexListCodec.decode
    rw [AspisR1.ListFieldCodec.fixedBytes?_ofFn]
    apply congrArg some
    apply Fin.ext
    change (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) +
        2 ^ 32 * (b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat) =
      x.bv.toNat
    simp only [b0, b1, b2, b3, b4, b5, b6, b7,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.reducePow]
    have hx : x.bv.toNat < 2 ^ 64 := x.bv.isLt
    omega
  rw [hlist]
  exact (AspisR1.PublicIndexListCodec.encode_of_decode (List.ofFn f) _ hdec).symm

/-! ### 2. Constructing the exact `AspisR1.SemanticPublicWire.Wire` from `r0.Public` + `PublicCanonical` -/

/-- Lift a canonical emitted `M31` (`< aspis_core.field.P`) to `AspisR1.SemanticPublicWire.M31`. -/
def m31OfU32 (x : aspis_core.field.M31) (hx : x < aspis_core.field.P) :
    AspisR1.SemanticPublicWire.M31 :=
  m31ResidueEquiv ⟨x.val, by
    have hlt : x.val < aspis_core.field.P.val := (UScalar.lt_equiv x aspis_core.field.P).mp hx
    rw [I2.P_val27] at hlt
    simpa [AspisR1.RetainedFieldByteCodec.m31Modulus,
      AspisR1.RetainedFieldByteCodec.rawCandidateCount] using hlt⟩

theorem m31OfU32_symm_val (x : aspis_core.field.M31) (hx : x < aspis_core.field.P) :
    (m31ResidueEquiv.symm (m31OfU32 x hx)).val = x.val := by
  rw [m31OfU32, RingEquiv.symm_apply_apply]

theorem m31OfU32_ne_zero (x : aspis_core.field.M31) (hx : x < aspis_core.field.P)
    (hnz : x ≠ 0#u32) :
    m31OfU32 x hx ≠ 0 := by
  intro h0
  apply hnz
  have h1 : (m31ResidueEquiv.symm (m31OfU32 x hx)).val = 0 := by
    rw [h0]
    simp
  rw [m31OfU32_symm_val] at h1
  exact UScalar.eq_of_val_eq h1

theorem encodeM31_m31OfU32 (x : aspis_core.field.M31) (hx : x < aspis_core.field.P) :
    AspisR1.ExactLeafFieldCodec.encodeM31 (m31OfU32 x hx) =
      (Compile.wordBytes x).map Compile.modelByte := by
  unfold AspisR1.ExactLeafFieldCodec.encodeM31 AspisR1.ListFieldCodec.encodeM31Bytes
    AspisR1.RetainedFieldByteCodec.encodeM31LE
    AspisR1.RetainedFieldByteCodec.m31AsRawWord
    Compile.wordBytes
  rw [u32_to_le_bytes_map_modelByte]
  simp only [m31OfU32, RingEquiv.symm_apply_apply]

/-- Lift a canonical 8-word emitted digest to `AspisR1.SemanticPublicWire.Digest`. -/
def digestOfArray (d : Array aspis_core.field.M31 8#usize)
    (hd : ∀ v ∈ d.val, v < aspis_core.field.P) :
    AspisR1.SemanticPublicWire.Digest :=
  fun i : Fin 8 =>
    m31OfU32 (d.val[i.val]'(by rw [d.property]; exact i.isLt)) (hd _ (List.getElem_mem _))

theorem digestOfArray_symm_val (d : Array aspis_core.field.M31 8#usize)
    (hd : ∀ v ∈ d.val, v < aspis_core.field.P) (i : Fin 8) :
    (m31ResidueEquiv.symm (digestOfArray d hd i)).val =
      (d.val[i.val]'(by rw [d.property]; exact i.isLt)).val :=
  m31OfU32_symm_val _ _

theorem encodeDigest_digestOfArray (d : Array aspis_core.field.M31 8#usize)
    (hd : ∀ v ∈ d.val, v < aspis_core.field.P) :
    AspisR1.PublicFieldBlockCodec.encodeDigest (digestOfArray d hd) =
      (Compile.encodeWords d.val).map Compile.modelByte := by
  unfold AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.PublicFieldBlockCodec.encodeFields
    AspisR1.FixedWidthDecoder.encode Compile.encodeWords
  rw [List.map_flatMap]
  have hd_eq : d.val = List.ofFn (fun i : Fin 8 => d.val[i.val]'(by rw [d.property]; exact i.isLt)) := by
    apply List.ext_getElem
    · rw [List.length_ofFn, d.property]; rfl
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
  conv_rhs => rw [hd_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, digestOfArray, encodeM31_m31OfU32]

/-- Lift a canonical 20-row emitted frontier to `AspisR1.SemanticPublicWire.Frontier`. -/
def frontierOfArray (f : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (hf : ∀ row ∈ Compile.frontierWords f, ∀ v ∈ row, v < aspis_core.field.P) :
    AspisR1.SemanticPublicWire.Frontier :=
  fun i : Fin 20 =>
    digestOfArray (f.val[i.val]'(by rw [f.property]; exact i.isLt)) (by
      apply hf
      have hget : ∀ (k : Nat) (hk : k < 20),
          (f[k]!).val = (f.val[k]'(by rw [f.property]; exact hk)).val := by
        intro k hk
        rw [Array.getElem!_Nat_eq, getElem!_pos f.val k (by rw [f.property]; exact hk)]
      fin_cases i <;> simp [Compile.frontierWords, hget])

theorem encodeFrontier_frontierOfArray (f : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (hf : ∀ row ∈ Compile.frontierWords f, ∀ v ∈ row, v < aspis_core.field.P) :
    AspisR1.PublicFieldBlockCodec.encodeFrontier (frontierOfArray f hf) =
      (Compile.encodeChunks (Compile.frontierWords f)).map Compile.modelByte := by
  unfold AspisR1.PublicFieldBlockCodec.encodeFrontier AspisR1.FixedWidthDecoder.encode
    Compile.encodeChunks
  rw [List.map_flatMap]
  have hget : ∀ (k : Nat) (hk : k < 20),
      (f[k]!).val = (f.val[k]'(by rw [f.property]; exact hk)).val := by
    intro k hk
    rw [Array.getElem!_Nat_eq, getElem!_pos f.val k (by rw [f.property]; exact hk)]
  simp only [Compile.frontierWords, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, frontierOfArray, encodeDigest_digestOfArray,
    Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
    hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide),
    hget 8 (by decide), hget 9 (by decide), hget 10 (by decide), hget 11 (by decide),
    hget 12 (by decide), hget 13 (by decide), hget 14 (by decide), hget 15 (by decide),
    hget 16 (by decide), hget 17 (by decide), hget 18 (by decide), hget 19 (by decide)]

/-- Lift a 32-byte emitted array to `AspisR1.SemanticPublicWire.Bytes32`. -/
def bytes32OfArray (a : Array U8 32#usize) : AspisR1.SemanticPublicWire.Bytes32 :=
  ⟨a.val.map Compile.modelByte, by rw [List.length_map, a.property]; rfl⟩

/-- Lift a 32-byte emitted array to `Fin 32 → Byte`. -/
def fin32OfArray (a : Array U8 32#usize) : Fin 32 → AspisR1.SemanticPublicWire.Byte :=
  fun i => Compile.modelByte (a.val[i.val]'(by rw [a.property]; exact i.isLt))

theorem list_ofFn_fin32OfArray (a : Array U8 32#usize) :
    List.ofFn (fin32OfArray a) = a.val.map Compile.modelByte := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_map, a.property]; rfl
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_map, fin32OfArray]

/-- Build `AspisR1.SemanticPublicWire.Common` from a canonical `SemanticPublic`. -/
def commonOfSemantic (sp : SemanticPublic) (hcan : PublicCanonical sp) :
    AspisR1.SemanticPublicWire.Common where
  anchor := digestOfArray sp.anchor hcan.anchor
  nullifier := digestOfArray sp.nullifier hcan.nullifier
  assetId := m31OfU32 sp.asset_id hcan.asset
  change := digestOfArray sp.change hcan.change
  nextPairIndex := ⟨sp.transition.live_snapshot.next_pair_index.val, by
    have h := sp.transition.live_snapshot.next_pair_index.hmax; simpa using h⟩
  snapshotFrontier := frontierOfArray sp.transition.live_snapshot.frontier hcan.live
  nextRoot := digestOfArray sp.transition.candidate_afterstate.next_root hcan.root
  nextFrontier := frontierOfArray sp.transition.candidate_afterstate.next_frontier hcan.frontier
  pool := bytes32OfArray sp.pool
  deploymentDomain := bytes32OfArray sp.deployment_domain
  destination := sp.destination.map bytes32OfArray
  fee_amount := ⟨sp.fee_amount.val, by
    have h := sp.fee_amount.hmax
    simpa [AspisR1.RetainedFieldByteCodec.rawWordCount] using h⟩
  fee_payout_token_account := fin32OfArray sp.fee_payout_token_account
  delivery_digest := fin32OfArray sp.delivery_digest
  anchor_sequence := ⟨sp.anchor_sequence.val, by
    have h := sp.anchor_sequence.hmax; simpa using h⟩

/-- Build `AspisR1.SemanticPublicWire.Wire` from a canonical `r0.Public`. -/
def wireOfPublic (pub : r0.Public) (hcan : PublicCanonical (semanticView pub)) :
    AspisR1.SemanticPublicWire.Wire :=
  match pub with
  | .Transfer p t =>
      .transfer (commonOfSemantic (semanticView (.Transfer p t)) hcan)
        (digestOfArray p.recipient_commitment (hcan.recipient _ rfl))
  | .Withdrawal p t =>
      .withdrawal (commonOfSemantic (semanticView (.Withdrawal p t)) hcan)
        (m31OfU32 p.amount (hcan.amount _ rfl))

private theorem afterBytes_commonOfSemantic (sp : SemanticPublic) (hcan : PublicCanonical sp) :
    AspisR1.SemanticPublicWire.afterBytes (commonOfSemantic sp hcan) =
      (Compile.publicSuffixBytes sp).map Compile.modelByte := by
  unfold AspisR1.SemanticPublicWire.afterBytes AspisR1.SemanticPublicWire.bindingBytes
    Compile.publicSuffixBytes
  simp only [List.map_append, commonOfSemantic,
    u64_to_le_bytes_map_modelByte, u32_to_le_bytes_map_modelByte,
    encodeFrontier_frontierOfArray, encodeDigest_digestOfArray,
    list_ofFn_fin32OfArray, AspisR1.SemanticPublicWire.encodeBytes32, bytes32OfArray]
  cases hd : sp.destination with
  | none =>
      simp only [Option.map_none, AspisR1.SemanticPublicWire.encodeDestination,
        core.option.Option.is_some, core.convert.num.FromU8Bool.from,
        List.map_cons, List.map_nil, Compile.modelByte, List.append_nil, List.append_assoc]
      rfl
  | some d =>
      simp only [Option.map_some, AspisR1.SemanticPublicWire.encodeDestination,
        AspisR1.SemanticPublicWire.encodeBytes32, bytes32OfArray,
        core.option.Option.is_some, core.convert.num.FromU8Bool.from,
        List.map_cons, List.map_nil, Compile.modelByte, List.cons_append,
        List.nil_append, List.append_assoc]
      rfl

theorem encode_wireOfPublic (pub : r0.Public) (hcan : PublicCanonical (semanticView pub)) :
    AspisR1.SemanticPublicWire.encode (wireOfPublic pub hcan) =
      Compile.publicModelBytes pub := by
  unfold Compile.publicModelBytes Compile.publicBytesList
  cases pub with
  | Transfer p t =>
      simp only [wireOfPublic, AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header, afterBytes_commonOfSemantic,
        semanticView, List.map_append]
      simp only [commonOfSemantic, encodeDigest_digestOfArray, encodeM31_m31OfU32,
        Compile.encodeWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, core.option.Option.is_some,
        core.convert.num.FromU8Bool.from, Compile.modelByte, List.append_assoc]
      rfl
  | Withdrawal p t =>
      simp only [wireOfPublic, AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header, afterBytes_commonOfSemantic,
        semanticView, List.map_append]
      simp only [commonOfSemantic, encodeDigest_digestOfArray, encodeM31_m31OfU32,
        Compile.encodeWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, core.option.Option.is_some,
        core.convert.num.FromU8Bool.from, Compile.modelByte, List.append_assoc]
      rfl

/-! ### 3. Discharging `PublicOptionShape.canonical` from `I3.CompileReturn32` -/

private theorem repeat_zero_get (k : Nat) (hk : k < 32) :
    (Array.repeat 32#usize 0#u8).val[k]'(by rw [(Array.repeat 32#usize 0#u8).property]; exact hk) = 0#u8 := by
  simp only [Array.repeat, Array.from_val, List.getElem_replicate]

private theorem array_eq_repeat_zero_iff (a : Array U8 32#usize) :
    a.val = (Array.repeat 32#usize 0#u8).val ↔
      ∀ i : Fin 32, fin32OfArray a i = 0 := by
  constructor
  · intro h i
    have hi : a.val[i.val]'(by rw [a.property]; exact i.isLt) = 0#u8 := by
      have hg := congrArg (fun l : List U8 => l[i.val]!) h
      rw [getElem!_pos a.val i.val (by rw [a.property]; exact i.isLt),
          getElem!_pos (Array.repeat 32#usize 0#u8).val i.val
            (by rw [(Array.repeat 32#usize 0#u8).property]; exact i.isLt),
          repeat_zero_get i.val i.isLt] at hg
      exact hg
    simp [fin32OfArray, hi, Compile.modelByte]
  · intro h
    apply List.ext_getElem
    · rw [a.property, (Array.repeat 32#usize 0#u8).property]
    · intro k hk1 hk2
      have hk : k < 32 := by rw [a.property] at hk1; exact hk1
      have hfk := h ⟨k, hk⟩
      have hv : (a.val[k]'hk1).val = 0 := by
        have := congrArg Fin.val hfk
        simpa [fin32OfArray, Compile.modelByte] using this
      have ha : a.val[k]'hk1 = 0#u8 := UScalar.eq_of_val_eq hv
      rw [ha, repeat_zero_get k hk]

private theorem feeCanonical_of_validate_fee (fee : U32) (payout : Array U8 32#usize)
    (h : payment_relation.validate_fee fee payout = ok (.Ok ())) :
    fee.val < 2^30 ∧ (fee.val = 0 ↔ ∀ i : Fin 32, fin32OfArray payout i = 0) := by
  unfold payment_relation.validate_fee at h
  simp only [I1.value_limit_eq, Aeneas.Std.bind_ok] at h
  by_cases hge : fee ≥ 1073741824#u32
  · simp only [hge, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [hge, ↓reduceIte] at h
    have hlt : fee.val < 2^30 := by
      have : ¬ (1073741824 ≤ fee.val) := by
        simpa [UScalar.le_equiv] using hge
      omega
    refine ⟨hlt, ?_⟩
    rw [← array_eq_repeat_zero_iff]
    by_cases hfz : fee = 0#u32
    · simp only [hfz, ↓reduceIte, stmt_byte_array_eq, Aeneas.Std.bind_ok,
        decide_true, Bool.true_bne, Bool.not_eq_true', decide_eq_false_iff_not] at h
      split at h
      · simp only [Result.ok.injEq, reduceCtorEq] at h
      · rename_i hne
        have heq : payout.val = (Array.repeat 32#usize 0#u8).val := by
          by_contra hc; exact hne hc
        exact ⟨fun _ => heq, fun _ => by simp [hfz]⟩
    · simp only [hfz, ↓reduceIte, stmt_byte_array_eq, Aeneas.Std.bind_ok,
        decide_false, Bool.false_bne, decide_eq_true_eq] at h
      split at h
      · simp only [Result.ok.injEq, reduceCtorEq] at h
      · rename_i hne
        have hval_nz : fee.val ≠ 0 := fun hv => hfz (UScalar.eq_of_val_eq hv)
        exact ⟨fun hv => absurd hv hval_nz, fun hp => absurd hp hne⟩

private theorem withdrawal_amount_ne_zero_of_validate
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (h : payment_relation.validate_pool_v1_withdrawal_public_v1 p = ok (.Ok ())) :
    p.amount ≠ 0#u32 := by
  unfold payment_relation.validate_pool_v1_withdrawal_public_v1 at h
  obtain ⟨cp, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  cases r <;> simp only [Aeneas.Std.bind_tc_eq, lift,
    core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
  cases r1 <;> simp only [Aeneas.Std.bind_tc_eq, lift,
    core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  simp only [I1.value_limit_eq, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] at h
  by_cases hz : p.amount = 0#u32
  · simp only [hz, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · exact hz

/-- Every compiled withdrawal (`I3.CompileReturn32 (.Withdrawal p) c`) has `p.amount ≠ 0#u32`. -/
theorem withdrawal_amount_ne_zero (p : payment_relation.PoolV1WithdrawalPublicV1)
    (c : I1.Compilation) (returned : I3.CompileReturn32 (.Withdrawal p) c) :
    p.amount ≠ 0#u32 := by
  obtain ⟨w, ctx, s, h⟩ := returned
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  obtain ⟨r0, _, h⟩ := I1.bind_returns _ _ _ h
  cases r0 <;> simp only [Aeneas.Std.bind_tc_eq, lift,
    core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
  cases r1 <;> simp only [Aeneas.Std.bind_tc_eq, lift,
    core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
  cases r3 <;> simp only [Aeneas.Std.bind_tc_eq, lift,
    core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  cases r2 with
  | Ok u =>
      cases u
      simpa using withdrawal_amount_ne_zero_of_validate _ hr2
  | Err e =>
      simp only [core.result.Result.map_err] at hr3
      obtain ⟨_, _, he⟩ := I1.bind_returns _ _ _ hr3
      simp only [Result.ok.injEq, reduceCtorEq] at he

theorem wireOfPublic_canonical (payment : I3.Payment32) (compiled : I1.Compilation)
    (returned : I3.CompileReturn32 payment compiled)
    (hcan : PublicCanonical (semanticView (I3.publicOf32 payment compiled))) :
    AspisR1.PublicOptionShape.canonical
      (AspisR1.SemanticPublicWire.toPublic
        (wireOfPublic (I3.publicOf32 payment compiled) hcan)) := by
  have hfee := feeCanonical_of_validate_fee _ _ hcan.feeValid
  cases payment with
  | PrivateTransfer p =>
      refine ⟨rfl, rfl, rfl, ?_, hfee⟩
      refine ⟨(bytes32OfArray p.pool).property, (bytes32OfArray p.deployment_domain).property, ?_⟩
      intro d hd; cases hd
  | Withdrawal p =>
      have hnz := withdrawal_amount_ne_zero p compiled returned
      have hnz_m31 : m31OfU32 p.amount (hcan.amount _ rfl) ≠ 0 :=
        m31OfU32_ne_zero p.amount (hcan.amount _ rfl) hnz
      refine ⟨rfl, rfl, ?_, rfl, ?_, hfee⟩
      · intro h0
        exact hnz_m31 (Option.some.inj h0)
      · refine ⟨(bytes32OfArray p.pool).property, (bytes32OfArray p.deployment_domain).property, ?_⟩
        intro d hd
        have heq := Option.some.inj hd
        subst heq
        exact (bytes32OfArray p.destination_token_account).property

/-! ### 4. General theorem: EVERY compiled relayer payment parses under `SemanticPublicWire.parsePublic` -/

/-- **General theorem**: for EVERY compiled relayer payment (`I3.CompileReturn32 payment compiled`),
`AspisR1.SemanticPublicWire.parsePublic (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes`
succeeds (`= some s`), and `s.nullifier` is the payment's public nullifier (both word-by-word and
byte-for-byte). -/
theorem compiled_payment_parses (platform : I1.PlatformWord64)
    (range : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (returned : I3.CompileReturn32 payment compiled) :
    ∃ s : R0P.Public AspisR1.SemanticPublicWire.M31,
      AspisR1.SemanticPublicWire.parsePublic
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes = some s ∧
      (∀ i : Fin 8,
        (m31ResidueEquiv.symm (s.nullifier i)).val =
          ((semanticView (I3.publicOf32 payment compiled)).nullifier.val[i.val]'(by
            rw [(semanticView (I3.publicOf32 payment compiled)).nullifier.property]
            exact i.isLt)).val) ∧
      AspisR1.PublicFieldBlockCodec.encodeDigest s.nullifier =
        (Compile.encodeWords (semanticView (I3.publicOf32 payment compiled)).nullifier.val).map
          Compile.modelByte := by
  have hcan : PublicCanonical (semanticView (I3.publicOf32 payment compiled)) := by
    obtain ⟨ha, hn, hr, hc, ht⟩ := compile_five_canonical platform range mapRow payment compiled returned
    obtain ⟨asset, live, feeValid⟩ := compile_asset_live_canonical platform payment compiled returned
    refine ⟨ha, hn, asset, hr, hc, compile_amount_canonical platform payment compiled returned, live, ht, ?_, feeValid⟩
    cases payment <;> exact compile_next_frontier_canonical platform mapRow _ compiled returned
  let w := wireOfPublic (I3.publicOf32 payment compiled) hcan
  have hwc : AspisR1.PublicOptionShape.canonical (AspisR1.SemanticPublicWire.toPublic w) :=
    wireOfPublic_canonical payment compiled returned hcan
  have hparse : AspisR1.SemanticPublicWire.parsePublic
      (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes =
      some (AspisR1.SemanticPublicWire.toPublic w) := by
    change AspisR1.SemanticPublicWire.parsePublic
      (Compile.publicModelBytes (I3.publicOf32 payment compiled)) = _
    rw [← encode_wireOfPublic (I3.publicOf32 payment compiled) hcan]
    exact parsePublic_encode w hwc
  refine ⟨AspisR1.SemanticPublicWire.toPublic w, hparse, ?_, ?_⟩
  · intro i
    cases payment <;> exact digestOfArray_symm_val _ hcan.nullifier i
  · cases payment <;> exact encodeDigest_digestOfArray _ hcan.nullifier

end ManySpend.RrFix3
end

#print axioms ManySpend.RrFix3.compiled_payment_parses
