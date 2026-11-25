unified build: 3286 modules, 1129 compiled, 0 failed, 0 blocked; forks: 3; headline statements changed: UNMEASURED; headline axiom lists changed: UNMEASURED

Tool record, nothing proved. Continuation in progress: 2157 project modules pending; 8/21 headline measurements available.

Source/evidence snapshot: `c056b5cfbef1c9f9f493827f8f9cc1c92b4f4465`; branch `codex/pv-unify-20261125`. Every accepted compile has a committed LEDGER.tsv receipt before ACK. Accepted project objects are retained from this lane; no earlier project environment objects are used. All project source bytes are in this branch. No shared or emitted source is edited. No theorem statement, premise, standard-library row or axiom is added by a repair.

Forks retained for the selection owner (three codec theorem pairs remain forks under U4 even though the pinned importer accepts matching type/levels/group metadata). Full static differences and both source texts remain in UNIFY-DIFF.tsv and FORKS.tsv. Compiler dependency chains for every historical and unified root are in CODEC-IMPORTS.tsv; actual codec object metadata is in CODEC-DECLARATIONS.tsv.

Fork 1: `PublicCodecAgreement`, `AspisR1.PublicCodecAgreement.u64_emit_eq_index_encode`. FORK; duplicate public theorem jointly reachable by compiler --deps; LEAD TO CONFIRM; no rename

First binding:
```lean
PublicCodecAgreement
import R1PublicByteCodec
import R1PublicIndexListCodec
import R1SemanticPublicWire
import R1PublicByteCodecLaws
import R1SemanticPublicByteBinding
import R1SemanticPublicWireSurjective

/-! Agreement between the compositional public codec and the existing
variant-indexed public wire model. These are Lean representation equalities;
source-parser refinement remains separate.
PIN2 (2026-11-10): both codecs carry the pool/domain/destination suffix. -/
set_option autoImplicit false

namespace AspisR1.PublicCodecAgreement

open AspisR1.RetainedFieldByteCodec

private theorem append_ofFn4 (lo hi : Fin 4 → Byte) :
    List.ofFn lo ++ List.ofFn hi =
      List.ofFn (fun i : Fin 8 =>
        if h : i.val < 4 then lo ⟨i.val, h⟩ else hi ⟨i.val - 4, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    have hi8 : i < 8 := by simpa using hright
    by_cases h : i < 4 <;> simp [h]

theorem u64_emit_eq_index_encode (x : AspisR1.PublicIndexCodec.Index) :
    AspisR1.PublicByteCodec.u64Codec.emit x =
      AspisR1.PublicIndexListCodec.encode x := by
  let halves := AspisR1.PublicByteCodec.u64Equiv.symm x
  have hsplit := append_ofFn4
    (RetainedFieldByteCodec.encodeWordLE halves.1)
    (RetainedFieldByteCodec.encodeWordLE halves.2)
  have hlow : halves.1.val = x.val % RetainedFieldByteCodec.rawWordCount := rfl
  have hhigh : halves.2.val = x.val / RetainedFieldByteCodec.rawWordCount := rfl
  change (List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.1) ++
      List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.2)) =
    List.ofFn (AspisR1.PublicIndexCodec.encode x)
  rw [hsplit]
  apply congrArg List.ofFn
  funext i
  by_cases h : i.val < 4
  · simp only [AspisR1.PublicIndexCodec.encode, dif_pos h]
    change RetainedFieldByteCodec.encodeWordLE halves.1 ⟨i.val, h⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val % RetainedFieldByteCodec.rawWordCount, by
          exact Nat.mod_lt _ (by norm_num [RetainedFieldByteCodec.rawWordCount])⟩
        ⟨i.val, h⟩
    rfl
  · simp only [AspisR1.PublicIndexCodec.encode, dif_neg h]
    change RetainedFieldByteCodec.encodeWordLE halves.2 ⟨i.val - 4, by omega⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val / RetainedFieldByteCodec.rawWordCount, by
          have hx := x.isLt
          norm_num [RetainedFieldByteCodec.rawWordCount] at hx ⊢
          omega⟩
        ⟨i.val - 4, by omega⟩
    rfl

/-- PIN2: every wire carrier projects to an encodable record. -/
theorem toPublic_wireOK (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.WireOK (AspisR1.SemanticPublicWire.toPublic w) := by
  rcases w with ⟨c, r⟩ | ⟨c, a⟩ <;>
  · refine ⟨c.nextPairIndex.isLt, c.pool.property, c.deploymentDomain.property, ?_⟩
    exact AspisR1.PublicByteCodec.all_map_val c.destination

theorem encode_toPublic_eq_wire_encode (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.encode (AspisR1.SemanticPublicWire.toPublic w) =
      some (AspisR1.SemanticPublicWire.encode w) := by
  rcases w with ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, recipient⟩ |
    ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, amount⟩ <;>
  cases destination <;>
  · rw [AspisR1.PublicByteCodec.encode, dif_pos (toPublic_wireOK _)]
    simp [
        AspisR1.PublicByteCodec.publicCodec,
        AspisR1.PublicByteCodec.publicFieldsEquiv,
        AspisR1.PublicByteCodec.toFields,
        AspisR1.PublicByteCodec.fieldsCodec,
        AspisR1.PublicByteCodec.PrefixCodec.transport,
        AspisR1.PublicByteCodec.PrefixCodec.pair,
        AspisR1.PublicByteCodec.PrefixCodec.fixed,
        AspisR1.PublicByteCodec.PrefixCodec.option,
        AspisR1.PublicByteCodec.variantCodec,
        AspisR1.PublicByteCodec.digestCodec,
        AspisR1.PublicByteCodec.m31Codec,
        AspisR1.PublicByteCodec.frontierCodec,
        AspisR1.PublicByteCodec.bytes32Codec,
        AspisR1.PublicByteCodec.destOf,
        AspisR1.PublicByteCodec.encodeFrontier,
        AspisR1.PublicByteCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeFields,
        AspisR1.PublicFieldBlockCodec.encodeFrontier,
        AspisR1.SemanticPublicWire.toPublic,
        AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header,
        AspisR1.SemanticPublicWire.afterBytes,
        AspisR1.SemanticPublicWire.bindingBytes,
        AspisR1.SemanticPublicWire.encodeBytes32,
        AspisR1.SemanticPublicWire.encodeDestination,
        u64_emit_eq_index_encode] <;>
    rfl

/-- Encoding checks only the u64 index bound and (PIN2) the 32-byte lengths of
the binding fields (`WireOK`). In particular, malformed option
shapes and zero withdrawals can be emitted, although checked parsing rejects
them. The wire carrier's total encoder has a smaller input type. -/
theorem encode_none_iff (pub : PublicByteCodec.BasePublic) :
    PublicByteCodec.encode pub = none ↔ ¬ PublicByteCodec.WireOK pub := by
  unfold PublicByteCodec.encode
  split
  next hi =>
    constructor
    · intro h
      cases h
    · intro hn
      exact False.elim (hn hi)
  next hi =>
    exact ⟨fun _ => hi, fun _ => rfl⟩

theorem encode_exists_iff (pub : PublicByteCodec.BasePublic) :
    (∃ bytes, PublicByteCodec.encode pub = some bytes) ↔ PublicByteCodec.WireOK pub := by
  constructor
  · rintro ⟨bytes, h⟩
    exact PublicByteCodec.encode_success_wireOK pub bytes h
  · intro hi
    exact ⟨PublicByteCodec.publicCodec.emit ⟨pub, hi⟩, by
      simp only [PublicByteCodec.encode, dif_pos hi]⟩

/-- Every public value and byte list is covered. The live checked wire parser
accepts exactly a compositional encoding whose option shape is canonical. -/
theorem parsePublic_eq_some_iff (bytes : PublicByteCodec.Bytes)
    (pub : PublicByteCodec.BasePublic) :
    SemanticPublicWire.parsePublic bytes = some pub ↔
      PublicByteCodec.encode pub = some bytes ∧ PublicOptionShape.canonical pub := by
  constructor
  · intro h
    obtain ⟨wire, hw, hb⟩ := SemanticPublicByteBinding.parsed_exact_bytes bytes pub h
    refine ⟨?_, SemanticPublicWire.parsePublic_canonical bytes pub h⟩
    rw [← hw, encode_toPublic_eq_wire_encode, hb]
  · rintro ⟨he, hc⟩
    obtain ⟨wire, hw⟩ := SemanticPublicWireSurjective.exists_wire pub hc
      (PublicByteCodec.encode_success_bound pub bytes he)
    have hs : PublicByteCodec.encode (SemanticPublicWire.toPublic wire) = some bytes := by
      simpa only [hw] using he
    have hb : SemanticPublicWire.encode wire = bytes :=
      Option.some.inj ((encode_toPublic_eq_wire_encode wire).symm.trans hs)
    have hwc : PublicOptionShape.canonical (SemanticPublicWire.toPublic wire) := by
      simpa only [hw] using hc
    rw [← hb, SemanticPublicWireRoundTrip.parsePublic_encode wire hwc, hw]

theorem encode_eq_some_iff_parsePublic (pub : PublicByteCodec.BasePublic)
    (bytes : PublicByteCodec.Bytes) (hc : PublicOptionShape.canonical pub) :
    PublicByteCodec.encode pub = some bytes ↔
      SemanticPublicWire.parsePublic bytes = some pub := by
  exact ⟨fun he => (parsePublic_eq_some_iff bytes pub).mpr ⟨he, hc⟩,
    fun hp => ((parsePublic_eq_some_iff bytes pub).mp hp).1⟩

/-- All-byte agreement includes every malformed, truncated and trailing input.
It compares checked parsers, so the common zero-withdrawal rejection is retained. -/
theorem decode_eq_parsePublic (bytes : PublicByteCodec.Bytes) :
    PublicByteCodec.decode bytes = SemanticPublicWire.parsePublic bytes := by
  apply Option.ext
  intro pub
  rw [PublicByteCodec.decode_eq_some_iff, parsePublic_eq_some_iff,
    PublicOptionShape.check_eq_true_iff]

/-- Directly supplies the live hpub premise without changing its consumer. -/
theorem parsePublic_of_decode (bytes : PublicByteCodec.Bytes)
    (pub : PublicByteCodec.BasePublic)
    (h : PublicByteCodec.decode bytes = some pub) :
    SemanticPublicWire.parsePublic bytes = some pub := by
  rw [← decode_eq_parsePublic]
  exact h

/-- Raw wire decoding permits zero: it is the checked parsers that reject it. -/
theorem zero_withdrawal_raw_decode (c : SemanticPublicWire.Common) :
    SemanticPublicWire.decode (SemanticPublicWire.encode (.withdrawal c 0)) =
      some (.withdrawal c 0) :=
  SemanticPublicWireRoundTrip.decode_encode (.withdrawal c 0)

theorem zero_withdrawal_checked_reject (c : SemanticPublicWire.Common) :
    SemanticPublicWire.parsePublic (SemanticPublicWire.encode (.withdrawal c 0)) = none ∧
      PublicByteCodec.decode (SemanticPublicWire.encode (.withdrawal c 0)) = none := by
  have hp : SemanticPublicWire.parsePublic
      (SemanticPublicWire.encode (.withdrawal c 0)) = none := by
    simp [SemanticPublicWire.parsePublic, SemanticPublicWireRoundTrip.decode_encode,
      SemanticPublicWire.toPublic, PublicOptionShape.check]
  exact ⟨hp, by rw [decode_eq_parsePublic, hp]⟩

#print axioms u64_emit_eq_index_encode
#print axioms toPublic_wireOK
#print axioms encode_toPublic_eq_wire_encode
#print axioms encode_none_iff
#print axioms encode_exists_iff
#print axioms parsePublic_eq_some_iff
#print axioms encode_eq_some_iff_parsePublic
#print axioms decode_eq_parsePublic
#print axioms parsePublic_of_decode
#print axioms zero_withdrawal_raw_decode
#print axioms zero_withdrawal_checked_reject

end AspisR1.PublicCodecAgreement
```

Selected/other binding or diagnostic:
```lean
R1PublicCodecAgreement
import R1PublicByteCodec
import R1PublicIndexListCodec
import R1SemanticPublicWire

/-! Agreement between the compositional public codec and the existing
variant-indexed public wire model. These are Lean representation equalities;
source-parser refinement remains separate.
PIN2 (2026-11-10): both codecs carry the pool/domain/destination suffix. -/
set_option autoImplicit false

namespace AspisR1.PublicCodecAgreement

open AspisR1.RetainedFieldByteCodec

private theorem append_ofFn4 (lo hi : Fin 4 → Byte) :
    List.ofFn lo ++ List.ofFn hi =
      List.ofFn (fun i : Fin 8 =>
        if h : i.val < 4 then lo ⟨i.val, h⟩ else hi ⟨i.val - 4, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    have hi8 : i < 8 := by simpa using hright
    by_cases h : i < 4 <;> simp [h]

theorem u64_emit_eq_index_encode (x : AspisR1.PublicIndexCodec.Index) :
    AspisR1.PublicByteCodec.u64Codec.emit x =
      AspisR1.PublicIndexListCodec.encode x := by
  let halves := AspisR1.PublicByteCodec.u64Equiv.symm x
  have hsplit := append_ofFn4
    (RetainedFieldByteCodec.encodeWordLE halves.1)
    (RetainedFieldByteCodec.encodeWordLE halves.2)
  have hlow : halves.1.val = x.val % RetainedFieldByteCodec.rawWordCount := rfl
  have hhigh : halves.2.val = x.val / RetainedFieldByteCodec.rawWordCount := rfl
  change (List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.1) ++
      List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.2)) =
    List.ofFn (AspisR1.PublicIndexCodec.encode x)
  rw [hsplit]
  apply congrArg List.ofFn
  funext i
  by_cases h : i.val < 4
  · simp only [AspisR1.PublicIndexCodec.encode, dif_pos h]
    change RetainedFieldByteCodec.encodeWordLE halves.1 ⟨i.val, h⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val % RetainedFieldByteCodec.rawWordCount, by
          exact Nat.mod_lt _ (by norm_num [RetainedFieldByteCodec.rawWordCount])⟩
        ⟨i.val, h⟩
    rfl
  · simp only [AspisR1.PublicIndexCodec.encode, dif_neg h]
    change RetainedFieldByteCodec.encodeWordLE halves.2 ⟨i.val - 4, by omega⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val / RetainedFieldByteCodec.rawWordCount, by
          have hx := x.isLt
          norm_num [RetainedFieldByteCodec.rawWordCount] at hx ⊢
          omega⟩
        ⟨i.val - 4, by omega⟩
    rfl

/-- PIN2: every wire carrier projects to an encodable record. -/
theorem toPublic_wireOK (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.WireOK (AspisR1.SemanticPublicWire.toPublic w) := by
  rcases w with ⟨c, r⟩ | ⟨c, a⟩ <;>
  · refine ⟨c.nextPairIndex.isLt, c.pool.property, c.deploymentDomain.property, ?_⟩
    exact AspisR1.PublicByteCodec.all_map_val c.destination

theorem encode_toPublic_eq_wire_encode (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.encode (AspisR1.SemanticPublicWire.toPublic w) =
      some (AspisR1.SemanticPublicWire.encode w) := by
  rcases w with ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, recipient⟩ |
    ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, amount⟩ <;>
  cases destination <;>
  · rw [AspisR1.PublicByteCodec.encode, dif_pos (toPublic_wireOK _)]
    simp [
        AspisR1.PublicByteCodec.publicCodec,
        AspisR1.PublicByteCodec.publicFieldsEquiv,
        AspisR1.PublicByteCodec.toFields,
        AspisR1.PublicByteCodec.fieldsCodec,
        AspisR1.PublicByteCodec.PrefixCodec.transport,
        AspisR1.PublicByteCodec.PrefixCodec.pair,
        AspisR1.PublicByteCodec.PrefixCodec.fixed,
        AspisR1.PublicByteCodec.PrefixCodec.option,
        AspisR1.PublicByteCodec.variantCodec,
        AspisR1.PublicByteCodec.digestCodec,
        AspisR1.PublicByteCodec.m31Codec,
        AspisR1.PublicByteCodec.frontierCodec,
        AspisR1.PublicByteCodec.bytes32Codec,
        AspisR1.PublicByteCodec.destOf,
        AspisR1.PublicByteCodec.encodeFrontier,
        AspisR1.PublicByteCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeFields,
        AspisR1.PublicFieldBlockCodec.encodeFrontier,
        AspisR1.SemanticPublicWire.toPublic,
        AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header,
        AspisR1.SemanticPublicWire.afterBytes,
        AspisR1.SemanticPublicWire.bindingBytes,
        AspisR1.SemanticPublicWire.encodeBytes32,
        AspisR1.SemanticPublicWire.encodeDestination,
        u64_emit_eq_index_encode] <;>
    rfl

#print axioms u64_emit_eq_index_encode
#print axioms toPublic_wireOK
#print axioms encode_toPublic_eq_wire_encode

end AspisR1.PublicCodecAgreement
```

Fork 2: `PublicCodecAgreement`, `AspisR1.PublicCodecAgreement.encode_toPublic_eq_wire_encode`. FORK; duplicate public theorem jointly reachable by compiler --deps; LEAD TO CONFIRM; no rename

First binding:
```lean
PublicCodecAgreement
import R1PublicByteCodec
import R1PublicIndexListCodec
import R1SemanticPublicWire
import R1PublicByteCodecLaws
import R1SemanticPublicByteBinding
import R1SemanticPublicWireSurjective

/-! Agreement between the compositional public codec and the existing
variant-indexed public wire model. These are Lean representation equalities;
source-parser refinement remains separate.
PIN2 (2026-11-10): both codecs carry the pool/domain/destination suffix. -/
set_option autoImplicit false

namespace AspisR1.PublicCodecAgreement

open AspisR1.RetainedFieldByteCodec

private theorem append_ofFn4 (lo hi : Fin 4 → Byte) :
    List.ofFn lo ++ List.ofFn hi =
      List.ofFn (fun i : Fin 8 =>
        if h : i.val < 4 then lo ⟨i.val, h⟩ else hi ⟨i.val - 4, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    have hi8 : i < 8 := by simpa using hright
    by_cases h : i < 4 <;> simp [h]

theorem u64_emit_eq_index_encode (x : AspisR1.PublicIndexCodec.Index) :
    AspisR1.PublicByteCodec.u64Codec.emit x =
      AspisR1.PublicIndexListCodec.encode x := by
  let halves := AspisR1.PublicByteCodec.u64Equiv.symm x
  have hsplit := append_ofFn4
    (RetainedFieldByteCodec.encodeWordLE halves.1)
    (RetainedFieldByteCodec.encodeWordLE halves.2)
  have hlow : halves.1.val = x.val % RetainedFieldByteCodec.rawWordCount := rfl
  have hhigh : halves.2.val = x.val / RetainedFieldByteCodec.rawWordCount := rfl
  change (List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.1) ++
      List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.2)) =
    List.ofFn (AspisR1.PublicIndexCodec.encode x)
  rw [hsplit]
  apply congrArg List.ofFn
  funext i
  by_cases h : i.val < 4
  · simp only [AspisR1.PublicIndexCodec.encode, dif_pos h]
    change RetainedFieldByteCodec.encodeWordLE halves.1 ⟨i.val, h⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val % RetainedFieldByteCodec.rawWordCount, by
          exact Nat.mod_lt _ (by norm_num [RetainedFieldByteCodec.rawWordCount])⟩
        ⟨i.val, h⟩
    rfl
  · simp only [AspisR1.PublicIndexCodec.encode, dif_neg h]
    change RetainedFieldByteCodec.encodeWordLE halves.2 ⟨i.val - 4, by omega⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val / RetainedFieldByteCodec.rawWordCount, by
          have hx := x.isLt
          norm_num [RetainedFieldByteCodec.rawWordCount] at hx ⊢
          omega⟩
        ⟨i.val - 4, by omega⟩
    rfl

/-- PIN2: every wire carrier projects to an encodable record. -/
theorem toPublic_wireOK (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.WireOK (AspisR1.SemanticPublicWire.toPublic w) := by
  rcases w with ⟨c, r⟩ | ⟨c, a⟩ <;>
  · refine ⟨c.nextPairIndex.isLt, c.pool.property, c.deploymentDomain.property, ?_⟩
    exact AspisR1.PublicByteCodec.all_map_val c.destination

theorem encode_toPublic_eq_wire_encode (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.encode (AspisR1.SemanticPublicWire.toPublic w) =
      some (AspisR1.SemanticPublicWire.encode w) := by
  rcases w with ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, recipient⟩ |
    ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, amount⟩ <;>
  cases destination <;>
  · rw [AspisR1.PublicByteCodec.encode, dif_pos (toPublic_wireOK _)]
    simp [
        AspisR1.PublicByteCodec.publicCodec,
        AspisR1.PublicByteCodec.publicFieldsEquiv,
        AspisR1.PublicByteCodec.toFields,
        AspisR1.PublicByteCodec.fieldsCodec,
        AspisR1.PublicByteCodec.PrefixCodec.transport,
        AspisR1.PublicByteCodec.PrefixCodec.pair,
        AspisR1.PublicByteCodec.PrefixCodec.fixed,
        AspisR1.PublicByteCodec.PrefixCodec.option,
        AspisR1.PublicByteCodec.variantCodec,
        AspisR1.PublicByteCodec.digestCodec,
        AspisR1.PublicByteCodec.m31Codec,
        AspisR1.PublicByteCodec.frontierCodec,
        AspisR1.PublicByteCodec.bytes32Codec,
        AspisR1.PublicByteCodec.destOf,
        AspisR1.PublicByteCodec.encodeFrontier,
        AspisR1.PublicByteCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeFields,
        AspisR1.PublicFieldBlockCodec.encodeFrontier,
        AspisR1.SemanticPublicWire.toPublic,
        AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header,
        AspisR1.SemanticPublicWire.afterBytes,
        AspisR1.SemanticPublicWire.bindingBytes,
        AspisR1.SemanticPublicWire.encodeBytes32,
        AspisR1.SemanticPublicWire.encodeDestination,
        u64_emit_eq_index_encode] <;>
    rfl

/-- Encoding checks only the u64 index bound and (PIN2) the 32-byte lengths of
the binding fields (`WireOK`). In particular, malformed option
shapes and zero withdrawals can be emitted, although checked parsing rejects
them. The wire carrier's total encoder has a smaller input type. -/
theorem encode_none_iff (pub : PublicByteCodec.BasePublic) :
    PublicByteCodec.encode pub = none ↔ ¬ PublicByteCodec.WireOK pub := by
  unfold PublicByteCodec.encode
  split
  next hi =>
    constructor
    · intro h
      cases h
    · intro hn
      exact False.elim (hn hi)
  next hi =>
    exact ⟨fun _ => hi, fun _ => rfl⟩

theorem encode_exists_iff (pub : PublicByteCodec.BasePublic) :
    (∃ bytes, PublicByteCodec.encode pub = some bytes) ↔ PublicByteCodec.WireOK pub := by
  constructor
  · rintro ⟨bytes, h⟩
    exact PublicByteCodec.encode_success_wireOK pub bytes h
  · intro hi
    exact ⟨PublicByteCodec.publicCodec.emit ⟨pub, hi⟩, by
      simp only [PublicByteCodec.encode, dif_pos hi]⟩

/-- Every public value and byte list is covered. The live checked wire parser
accepts exactly a compositional encoding whose option shape is canonical. -/
theorem parsePublic_eq_some_iff (bytes : PublicByteCodec.Bytes)
    (pub : PublicByteCodec.BasePublic) :
    SemanticPublicWire.parsePublic bytes = some pub ↔
      PublicByteCodec.encode pub = some bytes ∧ PublicOptionShape.canonical pub := by
  constructor
  · intro h
    obtain ⟨wire, hw, hb⟩ := SemanticPublicByteBinding.parsed_exact_bytes bytes pub h
    refine ⟨?_, SemanticPublicWire.parsePublic_canonical bytes pub h⟩
    rw [← hw, encode_toPublic_eq_wire_encode, hb]
  · rintro ⟨he, hc⟩
    obtain ⟨wire, hw⟩ := SemanticPublicWireSurjective.exists_wire pub hc
      (PublicByteCodec.encode_success_bound pub bytes he)
    have hs : PublicByteCodec.encode (SemanticPublicWire.toPublic wire) = some bytes := by
      simpa only [hw] using he
    have hb : SemanticPublicWire.encode wire = bytes :=
      Option.some.inj ((encode_toPublic_eq_wire_encode wire).symm.trans hs)
    have hwc : PublicOptionShape.canonical (SemanticPublicWire.toPublic wire) := by
      simpa only [hw] using hc
    rw [← hb, SemanticPublicWireRoundTrip.parsePublic_encode wire hwc, hw]

theorem encode_eq_some_iff_parsePublic (pub : PublicByteCodec.BasePublic)
    (bytes : PublicByteCodec.Bytes) (hc : PublicOptionShape.canonical pub) :
    PublicByteCodec.encode pub = some bytes ↔
      SemanticPublicWire.parsePublic bytes = some pub := by
  exact ⟨fun he => (parsePublic_eq_some_iff bytes pub).mpr ⟨he, hc⟩,
    fun hp => ((parsePublic_eq_some_iff bytes pub).mp hp).1⟩

/-- All-byte agreement includes every malformed, truncated and trailing input.
It compares checked parsers, so the common zero-withdrawal rejection is retained. -/
theorem decode_eq_parsePublic (bytes : PublicByteCodec.Bytes) :
    PublicByteCodec.decode bytes = SemanticPublicWire.parsePublic bytes := by
  apply Option.ext
  intro pub
  rw [PublicByteCodec.decode_eq_some_iff, parsePublic_eq_some_iff,
    PublicOptionShape.check_eq_true_iff]

/-- Directly supplies the live hpub premise without changing its consumer. -/
theorem parsePublic_of_decode (bytes : PublicByteCodec.Bytes)
    (pub : PublicByteCodec.BasePublic)
    (h : PublicByteCodec.decode bytes = some pub) :
    SemanticPublicWire.parsePublic bytes = some pub := by
  rw [← decode_eq_parsePublic]
  exact h

/-- Raw wire decoding permits zero: it is the checked parsers that reject it. -/
theorem zero_withdrawal_raw_decode (c : SemanticPublicWire.Common) :
    SemanticPublicWire.decode (SemanticPublicWire.encode (.withdrawal c 0)) =
      some (.withdrawal c 0) :=
  SemanticPublicWireRoundTrip.decode_encode (.withdrawal c 0)

theorem zero_withdrawal_checked_reject (c : SemanticPublicWire.Common) :
    SemanticPublicWire.parsePublic (SemanticPublicWire.encode (.withdrawal c 0)) = none ∧
      PublicByteCodec.decode (SemanticPublicWire.encode (.withdrawal c 0)) = none := by
  have hp : SemanticPublicWire.parsePublic
      (SemanticPublicWire.encode (.withdrawal c 0)) = none := by
    simp [SemanticPublicWire.parsePublic, SemanticPublicWireRoundTrip.decode_encode,
      SemanticPublicWire.toPublic, PublicOptionShape.check]
  exact ⟨hp, by rw [decode_eq_parsePublic, hp]⟩

#print axioms u64_emit_eq_index_encode
#print axioms toPublic_wireOK
#print axioms encode_toPublic_eq_wire_encode
#print axioms encode_none_iff
#print axioms encode_exists_iff
#print axioms parsePublic_eq_some_iff
#print axioms encode_eq_some_iff_parsePublic
#print axioms decode_eq_parsePublic
#print axioms parsePublic_of_decode
#print axioms zero_withdrawal_raw_decode
#print axioms zero_withdrawal_checked_reject

end AspisR1.PublicCodecAgreement
```

Selected/other binding or diagnostic:
```lean
R1PublicCodecAgreement
import R1PublicByteCodec
import R1PublicIndexListCodec
import R1SemanticPublicWire

/-! Agreement between the compositional public codec and the existing
variant-indexed public wire model. These are Lean representation equalities;
source-parser refinement remains separate.
PIN2 (2026-11-10): both codecs carry the pool/domain/destination suffix. -/
set_option autoImplicit false

namespace AspisR1.PublicCodecAgreement

open AspisR1.RetainedFieldByteCodec

private theorem append_ofFn4 (lo hi : Fin 4 → Byte) :
    List.ofFn lo ++ List.ofFn hi =
      List.ofFn (fun i : Fin 8 =>
        if h : i.val < 4 then lo ⟨i.val, h⟩ else hi ⟨i.val - 4, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    have hi8 : i < 8 := by simpa using hright
    by_cases h : i < 4 <;> simp [h]

theorem u64_emit_eq_index_encode (x : AspisR1.PublicIndexCodec.Index) :
    AspisR1.PublicByteCodec.u64Codec.emit x =
      AspisR1.PublicIndexListCodec.encode x := by
  let halves := AspisR1.PublicByteCodec.u64Equiv.symm x
  have hsplit := append_ofFn4
    (RetainedFieldByteCodec.encodeWordLE halves.1)
    (RetainedFieldByteCodec.encodeWordLE halves.2)
  have hlow : halves.1.val = x.val % RetainedFieldByteCodec.rawWordCount := rfl
  have hhigh : halves.2.val = x.val / RetainedFieldByteCodec.rawWordCount := rfl
  change (List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.1) ++
      List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.2)) =
    List.ofFn (AspisR1.PublicIndexCodec.encode x)
  rw [hsplit]
  apply congrArg List.ofFn
  funext i
  by_cases h : i.val < 4
  · simp only [AspisR1.PublicIndexCodec.encode, dif_pos h]
    change RetainedFieldByteCodec.encodeWordLE halves.1 ⟨i.val, h⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val % RetainedFieldByteCodec.rawWordCount, by
          exact Nat.mod_lt _ (by norm_num [RetainedFieldByteCodec.rawWordCount])⟩
        ⟨i.val, h⟩
    rfl
  · simp only [AspisR1.PublicIndexCodec.encode, dif_neg h]
    change RetainedFieldByteCodec.encodeWordLE halves.2 ⟨i.val - 4, by omega⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val / RetainedFieldByteCodec.rawWordCount, by
          have hx := x.isLt
          norm_num [RetainedFieldByteCodec.rawWordCount] at hx ⊢
          omega⟩
        ⟨i.val - 4, by omega⟩
    rfl

/-- PIN2: every wire carrier projects to an encodable record. -/
theorem toPublic_wireOK (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.WireOK (AspisR1.SemanticPublicWire.toPublic w) := by
  rcases w with ⟨c, r⟩ | ⟨c, a⟩ <;>
  · refine ⟨c.nextPairIndex.isLt, c.pool.property, c.deploymentDomain.property, ?_⟩
    exact AspisR1.PublicByteCodec.all_map_val c.destination

theorem encode_toPublic_eq_wire_encode (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.encode (AspisR1.SemanticPublicWire.toPublic w) =
      some (AspisR1.SemanticPublicWire.encode w) := by
  rcases w with ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, recipient⟩ |
    ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, amount⟩ <;>
  cases destination <;>
  · rw [AspisR1.PublicByteCodec.encode, dif_pos (toPublic_wireOK _)]
    simp [
        AspisR1.PublicByteCodec.publicCodec,
        AspisR1.PublicByteCodec.publicFieldsEquiv,
        AspisR1.PublicByteCodec.toFields,
        AspisR1.PublicByteCodec.fieldsCodec,
        AspisR1.PublicByteCodec.PrefixCodec.transport,
        AspisR1.PublicByteCodec.PrefixCodec.pair,
        AspisR1.PublicByteCodec.PrefixCodec.fixed,
        AspisR1.PublicByteCodec.PrefixCodec.option,
        AspisR1.PublicByteCodec.variantCodec,
        AspisR1.PublicByteCodec.digestCodec,
        AspisR1.PublicByteCodec.m31Codec,
        AspisR1.PublicByteCodec.frontierCodec,
        AspisR1.PublicByteCodec.bytes32Codec,
        AspisR1.PublicByteCodec.destOf,
        AspisR1.PublicByteCodec.encodeFrontier,
        AspisR1.PublicByteCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeFields,
        AspisR1.PublicFieldBlockCodec.encodeFrontier,
        AspisR1.SemanticPublicWire.toPublic,
        AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header,
        AspisR1.SemanticPublicWire.afterBytes,
        AspisR1.SemanticPublicWire.bindingBytes,
        AspisR1.SemanticPublicWire.encodeBytes32,
        AspisR1.SemanticPublicWire.encodeDestination,
        u64_emit_eq_index_encode] <;>
    rfl

#print axioms u64_emit_eq_index_encode
#print axioms toPublic_wireOK
#print axioms encode_toPublic_eq_wire_encode

end AspisR1.PublicCodecAgreement
```

Fork 3: `PublicCodecAgreement`, `AspisR1.PublicCodecAgreement.toPublic_wireOK`. FORK; duplicate public theorem jointly reachable by compiler --deps; LEAD TO CONFIRM; no rename

First binding:
```lean
PublicCodecAgreement
import R1PublicByteCodec
import R1PublicIndexListCodec
import R1SemanticPublicWire
import R1PublicByteCodecLaws
import R1SemanticPublicByteBinding
import R1SemanticPublicWireSurjective

/-! Agreement between the compositional public codec and the existing
variant-indexed public wire model. These are Lean representation equalities;
source-parser refinement remains separate.
PIN2 (2026-11-10): both codecs carry the pool/domain/destination suffix. -/
set_option autoImplicit false

namespace AspisR1.PublicCodecAgreement

open AspisR1.RetainedFieldByteCodec

private theorem append_ofFn4 (lo hi : Fin 4 → Byte) :
    List.ofFn lo ++ List.ofFn hi =
      List.ofFn (fun i : Fin 8 =>
        if h : i.val < 4 then lo ⟨i.val, h⟩ else hi ⟨i.val - 4, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    have hi8 : i < 8 := by simpa using hright
    by_cases h : i < 4 <;> simp [h]

theorem u64_emit_eq_index_encode (x : AspisR1.PublicIndexCodec.Index) :
    AspisR1.PublicByteCodec.u64Codec.emit x =
      AspisR1.PublicIndexListCodec.encode x := by
  let halves := AspisR1.PublicByteCodec.u64Equiv.symm x
  have hsplit := append_ofFn4
    (RetainedFieldByteCodec.encodeWordLE halves.1)
    (RetainedFieldByteCodec.encodeWordLE halves.2)
  have hlow : halves.1.val = x.val % RetainedFieldByteCodec.rawWordCount := rfl
  have hhigh : halves.2.val = x.val / RetainedFieldByteCodec.rawWordCount := rfl
  change (List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.1) ++
      List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.2)) =
    List.ofFn (AspisR1.PublicIndexCodec.encode x)
  rw [hsplit]
  apply congrArg List.ofFn
  funext i
  by_cases h : i.val < 4
  · simp only [AspisR1.PublicIndexCodec.encode, dif_pos h]
    change RetainedFieldByteCodec.encodeWordLE halves.1 ⟨i.val, h⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val % RetainedFieldByteCodec.rawWordCount, by
          exact Nat.mod_lt _ (by norm_num [RetainedFieldByteCodec.rawWordCount])⟩
        ⟨i.val, h⟩
    rfl
  · simp only [AspisR1.PublicIndexCodec.encode, dif_neg h]
    change RetainedFieldByteCodec.encodeWordLE halves.2 ⟨i.val - 4, by omega⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val / RetainedFieldByteCodec.rawWordCount, by
          have hx := x.isLt
          norm_num [RetainedFieldByteCodec.rawWordCount] at hx ⊢
          omega⟩
        ⟨i.val - 4, by omega⟩
    rfl

/-- PIN2: every wire carrier projects to an encodable record. -/
theorem toPublic_wireOK (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.WireOK (AspisR1.SemanticPublicWire.toPublic w) := by
  rcases w with ⟨c, r⟩ | ⟨c, a⟩ <;>
  · refine ⟨c.nextPairIndex.isLt, c.pool.property, c.deploymentDomain.property, ?_⟩
    exact AspisR1.PublicByteCodec.all_map_val c.destination

theorem encode_toPublic_eq_wire_encode (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.encode (AspisR1.SemanticPublicWire.toPublic w) =
      some (AspisR1.SemanticPublicWire.encode w) := by
  rcases w with ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, recipient⟩ |
    ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, amount⟩ <;>
  cases destination <;>
  · rw [AspisR1.PublicByteCodec.encode, dif_pos (toPublic_wireOK _)]
    simp [
        AspisR1.PublicByteCodec.publicCodec,
        AspisR1.PublicByteCodec.publicFieldsEquiv,
        AspisR1.PublicByteCodec.toFields,
        AspisR1.PublicByteCodec.fieldsCodec,
        AspisR1.PublicByteCodec.PrefixCodec.transport,
        AspisR1.PublicByteCodec.PrefixCodec.pair,
        AspisR1.PublicByteCodec.PrefixCodec.fixed,
        AspisR1.PublicByteCodec.PrefixCodec.option,
        AspisR1.PublicByteCodec.variantCodec,
        AspisR1.PublicByteCodec.digestCodec,
        AspisR1.PublicByteCodec.m31Codec,
        AspisR1.PublicByteCodec.frontierCodec,
        AspisR1.PublicByteCodec.bytes32Codec,
        AspisR1.PublicByteCodec.destOf,
        AspisR1.PublicByteCodec.encodeFrontier,
        AspisR1.PublicByteCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeFields,
        AspisR1.PublicFieldBlockCodec.encodeFrontier,
        AspisR1.SemanticPublicWire.toPublic,
        AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header,
        AspisR1.SemanticPublicWire.afterBytes,
        AspisR1.SemanticPublicWire.bindingBytes,
        AspisR1.SemanticPublicWire.encodeBytes32,
        AspisR1.SemanticPublicWire.encodeDestination,
        u64_emit_eq_index_encode] <;>
    rfl

/-- Encoding checks only the u64 index bound and (PIN2) the 32-byte lengths of
the binding fields (`WireOK`). In particular, malformed option
shapes and zero withdrawals can be emitted, although checked parsing rejects
them. The wire carrier's total encoder has a smaller input type. -/
theorem encode_none_iff (pub : PublicByteCodec.BasePublic) :
    PublicByteCodec.encode pub = none ↔ ¬ PublicByteCodec.WireOK pub := by
  unfold PublicByteCodec.encode
  split
  next hi =>
    constructor
    · intro h
      cases h
    · intro hn
      exact False.elim (hn hi)
  next hi =>
    exact ⟨fun _ => hi, fun _ => rfl⟩

theorem encode_exists_iff (pub : PublicByteCodec.BasePublic) :
    (∃ bytes, PublicByteCodec.encode pub = some bytes) ↔ PublicByteCodec.WireOK pub := by
  constructor
  · rintro ⟨bytes, h⟩
    exact PublicByteCodec.encode_success_wireOK pub bytes h
  · intro hi
    exact ⟨PublicByteCodec.publicCodec.emit ⟨pub, hi⟩, by
      simp only [PublicByteCodec.encode, dif_pos hi]⟩

/-- Every public value and byte list is covered. The live checked wire parser
accepts exactly a compositional encoding whose option shape is canonical. -/
theorem parsePublic_eq_some_iff (bytes : PublicByteCodec.Bytes)
    (pub : PublicByteCodec.BasePublic) :
    SemanticPublicWire.parsePublic bytes = some pub ↔
      PublicByteCodec.encode pub = some bytes ∧ PublicOptionShape.canonical pub := by
  constructor
  · intro h
    obtain ⟨wire, hw, hb⟩ := SemanticPublicByteBinding.parsed_exact_bytes bytes pub h
    refine ⟨?_, SemanticPublicWire.parsePublic_canonical bytes pub h⟩
    rw [← hw, encode_toPublic_eq_wire_encode, hb]
  · rintro ⟨he, hc⟩
    obtain ⟨wire, hw⟩ := SemanticPublicWireSurjective.exists_wire pub hc
      (PublicByteCodec.encode_success_bound pub bytes he)
    have hs : PublicByteCodec.encode (SemanticPublicWire.toPublic wire) = some bytes := by
      simpa only [hw] using he
    have hb : SemanticPublicWire.encode wire = bytes :=
      Option.some.inj ((encode_toPublic_eq_wire_encode wire).symm.trans hs)
    have hwc : PublicOptionShape.canonical (SemanticPublicWire.toPublic wire) := by
      simpa only [hw] using hc
    rw [← hb, SemanticPublicWireRoundTrip.parsePublic_encode wire hwc, hw]

theorem encode_eq_some_iff_parsePublic (pub : PublicByteCodec.BasePublic)
    (bytes : PublicByteCodec.Bytes) (hc : PublicOptionShape.canonical pub) :
    PublicByteCodec.encode pub = some bytes ↔
      SemanticPublicWire.parsePublic bytes = some pub := by
  exact ⟨fun he => (parsePublic_eq_some_iff bytes pub).mpr ⟨he, hc⟩,
    fun hp => ((parsePublic_eq_some_iff bytes pub).mp hp).1⟩

/-- All-byte agreement includes every malformed, truncated and trailing input.
It compares checked parsers, so the common zero-withdrawal rejection is retained. -/
theorem decode_eq_parsePublic (bytes : PublicByteCodec.Bytes) :
    PublicByteCodec.decode bytes = SemanticPublicWire.parsePublic bytes := by
  apply Option.ext
  intro pub
  rw [PublicByteCodec.decode_eq_some_iff, parsePublic_eq_some_iff,
    PublicOptionShape.check_eq_true_iff]

/-- Directly supplies the live hpub premise without changing its consumer. -/
theorem parsePublic_of_decode (bytes : PublicByteCodec.Bytes)
    (pub : PublicByteCodec.BasePublic)
    (h : PublicByteCodec.decode bytes = some pub) :
    SemanticPublicWire.parsePublic bytes = some pub := by
  rw [← decode_eq_parsePublic]
  exact h

/-- Raw wire decoding permits zero: it is the checked parsers that reject it. -/
theorem zero_withdrawal_raw_decode (c : SemanticPublicWire.Common) :
    SemanticPublicWire.decode (SemanticPublicWire.encode (.withdrawal c 0)) =
      some (.withdrawal c 0) :=
  SemanticPublicWireRoundTrip.decode_encode (.withdrawal c 0)

theorem zero_withdrawal_checked_reject (c : SemanticPublicWire.Common) :
    SemanticPublicWire.parsePublic (SemanticPublicWire.encode (.withdrawal c 0)) = none ∧
      PublicByteCodec.decode (SemanticPublicWire.encode (.withdrawal c 0)) = none := by
  have hp : SemanticPublicWire.parsePublic
      (SemanticPublicWire.encode (.withdrawal c 0)) = none := by
    simp [SemanticPublicWire.parsePublic, SemanticPublicWireRoundTrip.decode_encode,
      SemanticPublicWire.toPublic, PublicOptionShape.check]
  exact ⟨hp, by rw [decode_eq_parsePublic, hp]⟩

#print axioms u64_emit_eq_index_encode
#print axioms toPublic_wireOK
#print axioms encode_toPublic_eq_wire_encode
#print axioms encode_none_iff
#print axioms encode_exists_iff
#print axioms parsePublic_eq_some_iff
#print axioms encode_eq_some_iff_parsePublic
#print axioms decode_eq_parsePublic
#print axioms parsePublic_of_decode
#print axioms zero_withdrawal_raw_decode
#print axioms zero_withdrawal_checked_reject

end AspisR1.PublicCodecAgreement
```

Selected/other binding or diagnostic:
```lean
R1PublicCodecAgreement
import R1PublicByteCodec
import R1PublicIndexListCodec
import R1SemanticPublicWire

/-! Agreement between the compositional public codec and the existing
variant-indexed public wire model. These are Lean representation equalities;
source-parser refinement remains separate.
PIN2 (2026-11-10): both codecs carry the pool/domain/destination suffix. -/
set_option autoImplicit false

namespace AspisR1.PublicCodecAgreement

open AspisR1.RetainedFieldByteCodec

private theorem append_ofFn4 (lo hi : Fin 4 → Byte) :
    List.ofFn lo ++ List.ofFn hi =
      List.ofFn (fun i : Fin 8 =>
        if h : i.val < 4 then lo ⟨i.val, h⟩ else hi ⟨i.val - 4, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    have hi8 : i < 8 := by simpa using hright
    by_cases h : i < 4 <;> simp [h]

theorem u64_emit_eq_index_encode (x : AspisR1.PublicIndexCodec.Index) :
    AspisR1.PublicByteCodec.u64Codec.emit x =
      AspisR1.PublicIndexListCodec.encode x := by
  let halves := AspisR1.PublicByteCodec.u64Equiv.symm x
  have hsplit := append_ofFn4
    (RetainedFieldByteCodec.encodeWordLE halves.1)
    (RetainedFieldByteCodec.encodeWordLE halves.2)
  have hlow : halves.1.val = x.val % RetainedFieldByteCodec.rawWordCount := rfl
  have hhigh : halves.2.val = x.val / RetainedFieldByteCodec.rawWordCount := rfl
  change (List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.1) ++
      List.ofFn (RetainedFieldByteCodec.encodeWordLE halves.2)) =
    List.ofFn (AspisR1.PublicIndexCodec.encode x)
  rw [hsplit]
  apply congrArg List.ofFn
  funext i
  by_cases h : i.val < 4
  · simp only [AspisR1.PublicIndexCodec.encode, dif_pos h]
    change RetainedFieldByteCodec.encodeWordLE halves.1 ⟨i.val, h⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val % RetainedFieldByteCodec.rawWordCount, by
          exact Nat.mod_lt _ (by norm_num [RetainedFieldByteCodec.rawWordCount])⟩
        ⟨i.val, h⟩
    rfl
  · simp only [AspisR1.PublicIndexCodec.encode, dif_neg h]
    change RetainedFieldByteCodec.encodeWordLE halves.2 ⟨i.val - 4, by omega⟩ =
      RetainedFieldByteCodec.encodeWordLE
        ⟨x.val / RetainedFieldByteCodec.rawWordCount, by
          have hx := x.isLt
          norm_num [RetainedFieldByteCodec.rawWordCount] at hx ⊢
          omega⟩
        ⟨i.val - 4, by omega⟩
    rfl

/-- PIN2: every wire carrier projects to an encodable record. -/
theorem toPublic_wireOK (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.WireOK (AspisR1.SemanticPublicWire.toPublic w) := by
  rcases w with ⟨c, r⟩ | ⟨c, a⟩ <;>
  · refine ⟨c.nextPairIndex.isLt, c.pool.property, c.deploymentDomain.property, ?_⟩
    exact AspisR1.PublicByteCodec.all_map_val c.destination

theorem encode_toPublic_eq_wire_encode (w : AspisR1.SemanticPublicWire.Wire) :
    AspisR1.PublicByteCodec.encode (AspisR1.SemanticPublicWire.toPublic w) =
      some (AspisR1.SemanticPublicWire.encode w) := by
  rcases w with ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, recipient⟩ |
    ⟨⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩, amount⟩ <;>
  cases destination <;>
  · rw [AspisR1.PublicByteCodec.encode, dif_pos (toPublic_wireOK _)]
    simp [
        AspisR1.PublicByteCodec.publicCodec,
        AspisR1.PublicByteCodec.publicFieldsEquiv,
        AspisR1.PublicByteCodec.toFields,
        AspisR1.PublicByteCodec.fieldsCodec,
        AspisR1.PublicByteCodec.PrefixCodec.transport,
        AspisR1.PublicByteCodec.PrefixCodec.pair,
        AspisR1.PublicByteCodec.PrefixCodec.fixed,
        AspisR1.PublicByteCodec.PrefixCodec.option,
        AspisR1.PublicByteCodec.variantCodec,
        AspisR1.PublicByteCodec.digestCodec,
        AspisR1.PublicByteCodec.m31Codec,
        AspisR1.PublicByteCodec.frontierCodec,
        AspisR1.PublicByteCodec.bytes32Codec,
        AspisR1.PublicByteCodec.destOf,
        AspisR1.PublicByteCodec.encodeFrontier,
        AspisR1.PublicByteCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeDigest,
        AspisR1.PublicFieldBlockCodec.encodeFields,
        AspisR1.PublicFieldBlockCodec.encodeFrontier,
        AspisR1.SemanticPublicWire.toPublic,
        AspisR1.SemanticPublicWire.encode,
        AspisR1.SemanticPublicWire.header,
        AspisR1.SemanticPublicWire.afterBytes,
        AspisR1.SemanticPublicWire.bindingBytes,
        AspisR1.SemanticPublicWire.encodeBytes32,
        AspisR1.SemanticPublicWire.encodeDestination,
        u64_emit_eq_index_encode] <;>
    rfl

#print axioms u64_emit_eq_index_encode
#print axioms toPublic_wireOK
#print axioms encode_toPublic_eq_wire_encode

end AspisR1.PublicCodecAgreement
```

Repairs (complete before/after text and source pins: UNIFY-REPAIRS.tsv; exact theorem statement comparison: REPAIR-INVARIANTS.tsv):

| Module | Kind | Status | Source commit | New SHA-256 | Added premises |
|---|---|---|---|---|---|
| TraceReadDecomposeP | fixture extension forced by a shared structure | compiled | 19df1f91f72301defbc199c6cf9a3253fe3ee697 | 8238d2a1c9f74cb9eb01c354aab42bded3c50e3073f625797da400bda162af01 | none |

U2 extends TraceReadDecomposeP.semanticPublic with exactly `pool := List.replicate 32 0`, `deploymentDomain := List.replicate 32 0`, and `destination := none`. These are neutral fixture fields for the selected shared structure. Dependants are compiled from their selected unchanged source unless individually listed as repaired. No fixture-dependent theorem statement is changed.

U1 failed/replacement receipts, side by side (all 5G/6G, swap 0; first calls -M5000, replacements -M5500):

| Module | Failed run: exit / wall / RSS KiB | Replacement: exit / wall / RSS KiB |
|---|---|---|
| ProverAspis.Funs | closure-00175: 134 / 129.95 s / 5122680 | emission-runner-match-1: 0 / 73.04 s / 5788484 |
| R1Line18Geometry | closure-00402: 1 / 24.07 s / 5120880 | geometry-runner-match-1: 0 / 14.89 s / 4985768 |

The initial two-line Aeneas/Mathlib probe failed at -M5000 (exit 134, 9.17 s, RSS 6559040 KiB, swap 0); it was isolated and never repeated. It is outside the selected project-module count. No inference about the x20 Discriminant hunk is drawn from these failures. All later first-time project targets use their recorded -M5500 recipe. BinHonestStartFrames first uses 5G/6G -M5500; a named U1 one-off alone permits 7G/8G -M7000 after a memory failure. LEDGER.tsv records whether that exception was needed.

Final statuses for the 54 static candidate modules, without separate candidate compiles:

| Module | Outcome | Repairs | Failed dependants | Uncompiled dependants |
|---|---|---|---|---|
| AspisFormal.CircleFibreRoots | pending dependant outcome | TraceReadDecomposeP | - | 1092 |
| AspisRowStarts | pending dependant outcome | - | - | 609 |
| AspisRowStarts40 | pending dependant outcome | - | - | 605 |
| AspisRows40FinalStarts | pending dependant outcome | - | - | 703 |
| AspisRows40Starts | pending dependant outcome | - | - | 705 |
| BinHonestQueryBudget | pending dependant outcome | - | - | 814 |
| D0InstanceAdmission | pending dependant outcome | - | - | 776 |
| D0ScheduleAdmission | pending dependant outcome | - | - | 777 |
| Frozen2StartChargeCompletion | pending dependant outcome | - | - | 570 |
| Frozen2StartChargePrefix | pending dependant outcome | - | - | 571 |
| OracleDecisionPrereqStarts | pending dependant outcome | - | - | 793 |
| OraclePortActualAcceptanceC6 | pending dependant outcome | - | - | 720 |
| OraclePortCandidateChecksC4 | pending dependant outcome | - | - | 739 |
| OraclePortDataChoiceDraft | pending dependant outcome | - | - | 746 |
| OraclePortExperiment | pending dependant outcome | - | - | 787 |
| OraclePortFrozen2Reached | pending dependant outcome | - | - | 573 |
| OraclePortFrozen2Roots | pending dependant outcome | - | - | 572 |
| OraclePortFrozenOrderChecks | pending dependant outcome | - | - | 690 |
| OraclePortFrozenOrderDecision | pending dependant outcome | - | - | 714 |
| OraclePortReachedRootsC6 | pending dependant outcome | - | - | 721 |
| OraclePortReachedRunC6 | pending dependant outcome | - | - | 723 |
| OraclePortRuntimeBindingC7 | pending dependant outcome | - | - | 718 |
| OraclePortSelectedConsumerC6 | pending dependant outcome | - | - | 730 |
| OraclePortShortCircuitDecision | pending dependant outcome | - | - | 715 |
| OraclePortStoredAdmissionC4 | pending dependant outcome | - | - | 753 |
| OraclePortStoredProjectionC4 | pending dependant outcome | - | - | 731 |
| OraclePortStoredReductionC7 | pending dependant outcome | - | - | 719 |
| PublicCodecAgreement | pending dependant outcome | - | - | 830 |
| PublicOptionShape | pending dependant outcome | - | - | 1045 |
| PublicRawAmountGuardAgreement | pending dependant outcome | - | - | 1 |
| PublicRawCore | pending dependant outcome | - | - | 830 |
| PublicRawCoreAgreement | pending dependant outcome | - | - | 1 |
| R0P.CircleSampler | pending dependant outcome | - | - | 1031 |
| R0P.Core | pending dependant outcome | TraceReadDecomposeP | - | 1067 |
| R15WriterModel | pending dependant outcome | - | - | 783 |
| R16CanonReduction | pending dependant outcome | - | - | 780 |
| R16DecisionErasure | pending dependant outcome | - | - | 781 |
| R19BudgetOriginalReads | pending dependant outcome | - | - | 808 |
| R1PublicByteCodec | pending dependant outcome | - | - | 830 |
| R1PublicByteCodecLaws | pending dependant outcome | - | - | 830 |
| R1PublicCodecAgreement | pending dependant outcome | - | - | 830 |
| R1PublicSourceBoundary | pending dependant outcome | - | - | 1 |
| R1PublicSourceRaw | pending dependant outcome | - | - | 1 |
| R1PublicSourceRawMap | pending dependant outcome | - | - | 1 |
| R1PublicSourceRawSuccess | pending dependant outcome | - | - | 1 |
| R1SelectedTranscriptParams | pending dependant outcome | - | - | 1040 |
| R1SemanticPublicByteBinding | pending dependant outcome | - | - | 1040 |
| R1SemanticPublicCodecComplete | pending dependant outcome | - | - | 1040 |
| R1SemanticPublicWire | pending dependant outcome | - | - | 1040 |
| R1SemanticPublicWireInjective | pending dependant outcome | - | - | 1040 |
| R1SemanticPublicWireRoundTrip | pending dependant outcome | - | - | 1040 |
| R1SemanticPublicWireSound | pending dependant outcome | - | - | 1040 |
| R1SpendDataMap | pending dependant outcome | - | - | 983 |
| R1VerifierCallBudget | pending dependant outcome | - | - | 808 |

SELECTION-UPDATES.tsv contains 84 landing actions: every accepted repaired/extended source with path, commit and SHA-256; every retained fork; and every dropped unified-closure row. A drop is from this privacy closure; global retention is LEAD TO CONFIRM. The selection owner should apply replacement rows and adjudicate fork rows, rather than silently replacing shared source. DecoderQueryAccounting and AeneasFromResidualCompat both drop out. None of the four extra query-accounting declarations is used (RESTRICTIONS.tsv), so no replacement wrapper or shim is added.

Codec reachability: historical code roots ValidJoin49ay and ComposeDegree42 reach both PublicCodecAgreement and R1PublicCodecAgreement; the other four code roots reach neither. In the unified graph, those same two code roots and all seven composition roots reach both; the four other code roots and all specification roots reach neither. Both codec modules stay selected. Dependency data comes from Lean --deps --deps-json, with 314 direct-import lists cross-checked against actual .olean data. This settles the requested overlap without a text-scan inference or renaming.

Headline comparison (full literal headers, source pins, #check output and axiom lists: HEADLINES-BEFORE.tsv and HEADLINES-AFTER.tsv; all diffs: HEADLINE-DIFF.tsv). Unknown measurements remain UNMEASURED. Each measured headline has a rejected-row constant-closure audit; no rejected row is accepted.

| Environment | Headline | Module | AFTER | Header changed | Axioms changed | Source changed |
|---|---|---|---|---|---|---|
| code | I3.validCov_join49_literal | ValidJoin49ay | unmeasured | false | unmeasured | false |
| code | I3.composeFinalV_degree42 | ComposeDegree42 | unmeasured | false | unmeasured | false |
| code | I3.checks_never_fire38 | Never38m | unmeasured | false | unmeasured | false |
| code | I3.entry_sumcheck_corollary38 | Reach38k | unmeasured | false | unmeasured | false |
| code | I3.bind_entry32 | CompilerRowBindEntry32b | unmeasured | false | unmeasured | false |
| code | I3.hpre_join39 | ModelJoin39a | unmeasured | false | unmeasured | false |
| compose | PTOP.ComposeReplayX.compose_finalW | ComposeFinalWr | unmeasured | false | unmeasured | false |
| compose | PTOP.ComposeReplayX.compose_finalX | ComposeReplayXvr | unmeasured | false | unmeasured | false |
| compose | PTOP.ComposeStop46P.total_numeric46 | ComposeStop46P | unmeasured | false | unmeasured | false |
| compose | PVSim.Causal.class_count21 | ComposeInterface21P | unmeasured | false | unmeasured | false |
| compose | PTOP.ComposeWidths35P.different_kinds35 | ComposeWidths35P | unmeasured | false | unmeasured | false |
| compose | PTOP.ComposeReplayX.replayLogX_member | ComposeReplayXuo | unmeasured | false | unmeasured | false |
| compose | FieldInstanceW.instW | FieldInstanceW | unmeasured | false | unmeasured | false |
| spec | PTOP.SpecAttemptPivot.top_code_pivot | PivotInstanceTop | measured | false | false | false |
| spec | PTOP.SearchRank.searchColumns_rank_eq | SearchRankIsLinearRank | measured | false | false | false |
| spec | PTOP.GuardChartPivot.chart_rank | GuardChartPivot | measured | false | false | false |
| spec | PTOP.GuardChartPivot.support_transpose | GuardChartPivot | measured | false | false | false |
| spec | PTOP.GuardChartPivot.subblock_surjective | GuardChartSubblock | measured | false | false | false |
| spec | PTOP.GuardChartPivot.G4aAt_full_carrier_surjective | GuardChartSubblock | measured | false | false | false |
| spec | PTOP.GuardChartPivot.early_guard_of_full_guard | EarlyTraceGuard | measured | false | false | false |
| spec | PTOP.GuardChartPivot.lane_accept_iff_rank_eq | LaneAcceptEquality | measured | false | false | false |

BEFORE/AFTER tables bind every headline to its file, commit and SHA-256. ROOTS.tsv lists all six code, seven composition and six specification declaring roots (21 headlines). BUILD.md gives the from-origin staging command, complete root list, ordered LEAN_PATH, toolchain/library pins, -M setting and every one-off. MANIFEST.tsv pins every staged project module. STAGING-CHECK.tsv records the git-only empty-directory preflight; LIBRARY.tsv pins x20 source/objects and Mathlib. Mathlib/packages and Aeneas are referenced by path; no earlier project objects are reused.

Earlier source closure check (superseded by source repairs; final check pending):

```
commit ec3b50780c5f90fc22c318329b11aa514b6a8c3f: roots 19, closure modules found 3325
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 1441
```
Exit 3; wall 43.885 s; RSS 168816 KiB; swap 0. Repository-wide alternative source copies produce the reported ambiguity; the runner uses only the hash-checked single-source overlay. Exact diagnostics and checker hash: CLOSURE.tsv.

Resources: target peak RSS 6559040 KiB; swap 0; sum of target wall times 4460.181 s. Exploratory budget 12/400; unchanged-source closure builds are excluded. Controller wall overlaps child target work and is not added to the target sum. All exact commands, exit codes, wall times, RSS, swap, source revisions and source hashes are in LEDGER.tsv. Raw logs/timings stay on the host.

Controller controller-final: exit 0, wall 7950.0 s, RSS 6559040 KiB, swap 0.

Retained lane: OFFLOADS/codex-pv-unify-20261125, reached as BUILD_USER@BUILD_HOST. No cleanup, push, stash, history rewrite or unrelated-worktree edit. All sources, objects and raw host receipts remain retained. Continue the existing retained-object controller and collector; never launch a second controller or repeat an accepted compile.
