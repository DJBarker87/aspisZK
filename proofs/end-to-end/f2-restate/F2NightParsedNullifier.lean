import F2NightDeliveryFields
import F2NightCalledRows
import R1SemanticPublicWireSound

/-! Recover the exact nullifier of a successful source parse from its
32-byte block, using the typed compiler's little-endian word encoding. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open Aeneas.Std ProverAspis PTOP.R2L
open AspisR1
open AspisR1.SemanticPublicWire (Wire)
open AspisE2E.F2Fac (typed routed Matches wordsOf)
open AspisE2E.WitnessHardnessN1 (Key)
open ManySpend.Multi ManySpend.RrFix
open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame AspisRR.RealStatement AspisRR.RealSimSplit AspisWX
open AspisE2E.F2Law AspisR1.SpendRelation

private theorem nullifierSlice {α : Type} (headBytes nf suffix : List α)
    (hp : headBytes.length = 33) (hn : nf.length = 32) :
    ((headBytes ++ (nf ++ suffix)).drop 33).take 32 = nf := by
  rw [← hp, List.drop_left, ← hn, List.take_left]

private theorem wire_nullifierSlice (w : Wire) :
    ((SemanticPublicWire.encode w).drop 33).take 32 =
      PublicFieldBlockCodec.encodeDigest (SemanticPublicWire.toPublic w).nullifier := by
  cases w <;> rename_i c val
  all_goals
    simp only [SemanticPublicWire.encode, SemanticPublicWire.header,
      SemanticPublicWire.toPublic, List.append_assoc]
    rw [← List.append_assoc [(_ : SemanticPublicWire.Byte)] (PublicFieldBlockCodec.encodeDigest c.anchor)]
    exact nullifierSlice _ _ _
      (by simp only [List.length_append, List.length_singleton, PublicFieldBlockCodec.encodeDigest_length])
      (PublicFieldBlockCodec.encodeDigest_length c.nullifier)

private theorem parsed_nullifierSlice (bytes : List SemanticPublicWire.Byte) (u : AspisRREnv.RealStatementTy)
    (h : SemanticPublicWire.parsePublic bytes = some u) :
    (bytes.drop 33).take 32 = PublicFieldBlockCodec.encodeDigest u.nullifier := by
  unfold SemanticPublicWire.parsePublic at h
  split at h
  · cases h
  · obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · cases h
      rw [← SemanticPublicWireSound.encode_of_decode bytes w hw, wire_nullifierSlice]
    · cases h

theorem typed_parse_nullifier
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (nf : Key) (u : AspisRREnv.RealStatementTy)
    (hw : (Compile.semanticView pub).nullifier = wordsOf nf)
    (hp : AspisRREnv.realSourceParser.parse (Compile.sourcePublic pub) = some u) :
    u.nullifier = nf := by
  let p := Compile.semanticView pub
  let tag : U8 := match p.variant with | .PrivateTransfer => 0#u8 | .Withdrawal => 1#u8
  have hanchor :
      ([tag].map Compile.modelByte ++ (Compile.encodeWords p.anchor.val).map Compile.modelByte).length =
        33 := by
    simp only [List.length_append, List.length_map, List.length_singleton,
      Compile.encode_words_length, p.anchor.property]
    rfl
  have hwords : (Compile.encodeWords p.nullifier.val).map Compile.modelByte =
      PublicFieldBlockCodec.encodeDigest nf := by
    change (Compile.encodeWords (Compile.semanticView pub).nullifier.val).map Compile.modelByte = _
    rw [hw]
    exact digest_words_bytes nf
  have hslice : (((Compile.sourcePublic pub).pubBytes).drop 33).take 32 =
      PublicFieldBlockCodec.encodeDigest nf := by
    change (((Compile.publicBytesList p).map Compile.modelByte).drop 33).take 32 = _
    simp only [Compile.publicBytesList, List.map_append, List.append_assoc]
    rw [← List.append_assoc]
    exact (nullifierSlice _ _ _ hanchor (by rw [hwords, PublicFieldBlockCodec.encodeDigest_length])).trans hwords
  have hc := (parsed_nullifierSlice _ u hp).symm.trans hslice
  have hd := congrArg PublicFieldBlockCodec.decodeDigest hc
  simp only [PublicFieldBlockCodec.decodeDigest_encodeDigest, Option.some.injEq] at hd
  exact hd

/-- A successful parser preserves the challenged nullifier at the selected
salt occurrence. An unselected row supplies no such attribution. -/
theorem routed_parse_selected_salt (cs : List CompiledPayment) (hn : 0 < cs.length)
    (note : Nat) (nk : Key) (salts : List Key) (i : Nat) (u : AspisRREnv.RealStatementTy)
    (hm : Matches salts nk (typed cs[fixedEntry cs.length hn note]) (some i))
    (hp : AspisRREnv.realSourceParser.parse (routed cs hn note) = some u) :
    ∃ salt, salts[i]? = some salt ∧ u.nullifier = R0P.nullifierHash nk salt := by
  obtain ⟨salt, hs, hw⟩ := hm
  exact ⟨salt, hs, typed_parse_nullifier _ _ u hw hp⟩

/-- A selected compiler row at each successful request suffices for the
handed-nullifier condition, using its own user's salt list. -/
theorem firstObservation_honestNF_of_selected
    {Secrets Witness Publication Q A Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets AspisRR.Public Witness ManySpend.Request Publication Q A Unit
      Store SimStore Seed Sample SimSample) [DecidableEq Q]
    (E : Environment AspisRR.Public Witness Publication Q A Unit Seed)
    (x0 : AspisRR.Public) (C : Campaign AspisRR.Public Witness ManySpend.Request Publication Q A Unit)
    (extract : Extractor (Witness := Wspend) (Publication := Publication) (Q := Q) (A := A))
    (d : Draw Secrets Q A Seed) (cs : List CompiledPayment) (hn : 0 < cs.length)
    (hO : Function.uncurry (pubOracle RP.base d.family) = F2Fac.answer (routed cs hn))
    {NU : Nat} (key : Fin NU → Key) (salts : Fin NU → List Key)
    (hSelected : ∀ r x,
      (r, x) ∈ handedRequests (pubOracle RP.base d.family)
        (witnessAdversaryFirst RP E AspisRREnv.realSourceParser () x0 C extract (wview d)) →
      ∀ u, AspisRREnv.realSourceParser.parse (routed cs hn r.note) = some u →
        ∃ j i, Matches (salts j) (key j) (typed cs[fixedEntry cs.length hn r.note]) (some i)) :
    ∀ u ∈ (firstObservation RP E AspisRREnv.realSourceParser () x0 C extract d).handed.filterMap
      AspisRREnv.realSourceParser.parse,
        ∃ j, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key j) salt := by
  apply firstObservation_honestNF_of_calledRows RP E x0 C extract d cs hn hO key
  intro r x hr u hu
  obtain ⟨j, i, hm⟩ := hSelected r x hr u hu
  obtain ⟨salt, _, hf⟩ := routed_parse_selected_salt cs hn r.note (key j) (salts j) i u hm hu
  exact ⟨j, salt, hf⟩

#print axioms typed_parse_nullifier
#print axioms routed_parse_selected_salt
#print axioms firstObservation_honestNF_of_selected

end AspisE2E.F2Night
