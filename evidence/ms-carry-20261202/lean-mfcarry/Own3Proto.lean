import Own2Proto
import MultiCompiled

/-! Determinism of `Own2.protocolOfPublic` and `Own2.ownProtoOf` with respect to
the serialized public input `Compile.sourcePublic`.
Every field read by `terminalOfPublic`, `indexOfPublic`, and `variantOfPublic`
appears in `publicBytesList (semanticView pub)` under injective byte encodings
(`U32.to_le_bytes`, `U64.to_le_bytes`, `modelByte`), and no unserialized field
of `transition` is read. Consequently:
1. `protocolOfPublic_eq_of_sourcePublic_eq`: `Compile.sourcePublic pub1 = Compile.sourcePublic pub2`
   implies `protocolOfPublic ownEffects pub1 = protocolOfPublic ownEffects pub2`.
2. `ownProtoOf_sourcePublic`: `ownProtoOf ownEffects (Compile.sourcePublic pub) =
   some (protocolOfPublic ownEffects pub)` (eliminating `Classical.choose` ambiguity).
3. `ownProtoOf_compiled_relation_eq`: on every compiled table row, `ownProtoOf`
   produces the exact same `ManySpend.Relation` and `ManySpend.WitnessValid` as
   the row's protocol. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical

namespace ManySpend.Own3

open Aeneas Aeneas.Std ProverAspis
open PTOP.R2L PTOP.Satisfier
open ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal
open ManySpend.Own2 ManySpend.Multi V1Close

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private theorem modelByte_inj : Function.Injective Compile.modelByte := by
  intro a b h
  have hv : a.val = b.val := congrArg Fin.val h
  exact UScalar.eq_of_val_eq hv

private theorem bitvec_toLEBytes_inj {w : Nat} (a b : BitVec w)
    (h : a.toLEBytes = b.toLEBytes) : a = b := by
  ext i hi
  have h1 := BitVec.toLEBytes_getElem!_testBit a (i / 8) (i % 8) (Nat.mod_lt i (by omega))
  have h2 := BitVec.toLEBytes_getElem!_testBit b (i / 8) (i % 8) (Nat.mod_lt i (by omega))
  have hidx : 8 * (i / 8) + i % 8 = i := by omega
  rw [hidx] at h1 h2
  have hget : a[i]! = b[i]! := by rw [← h1, ← h2, h]
  simpa [getElem!_pos a i hi, getElem!_pos b i hi] using hget

private theorem u32_to_le_bytes_inj (a b : U32)
    (h : (core.num.U32.to_le_bytes a).val = (core.num.U32.to_le_bytes b).val) : a = b := by
  have ha : (core.num.U32.to_le_bytes a).val = a.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simpa [Aeneas.Std.lift, Aeneas.Std.WP.spec_ok] using core.num.U32.to_le_bytes.step_spec a
  have hb : (core.num.U32.to_le_bytes b).val = b.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simpa [Aeneas.Std.lift, Aeneas.Std.WP.spec_ok] using core.num.U32.to_le_bytes.step_spec b
  rw [ha, hb] at h
  have hbv := bitvec_toLEBytes_inj a.bv b.bv
    (List.map_injective_iff.mpr (fun _ _ heq => by cases heq; rfl) h)
  cases a; cases b; cases hbv; rfl

private theorem u64_to_le_bytes_inj (a b : U64)
    (h : (core.num.U64.to_le_bytes a).val = (core.num.U64.to_le_bytes b).val) : a = b := by
  have ha : (core.num.U64.to_le_bytes a).val = a.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simpa [Aeneas.Std.lift, Aeneas.Std.WP.spec_ok] using core.num.U64.to_le_bytes.step_spec a
  have hb : (core.num.U64.to_le_bytes b).val = b.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simpa [Aeneas.Std.lift, Aeneas.Std.WP.spec_ok] using core.num.U64.to_le_bytes.step_spec b
  rw [ha, hb] at h
  have hbv := bitvec_toLEBytes_inj a.bv b.bv
    (List.map_injective_iff.mpr (fun _ _ heq => by cases heq; rfl) h)
  cases a; cases b; cases hbv; rfl

private theorem encodeWords_inj :
    ∀ (xs ys : List aspis_core.field.M31),
      Compile.encodeWords xs = Compile.encodeWords ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
      have hlen := congrArg List.length h
      simp only [Compile.encodeWords, List.flatMap_nil, List.flatMap_cons,
        List.length_nil, List.length_append, Compile.word_bytes_length] at hlen
      omega
  | x :: xs, [], h => by
      have hlen := congrArg List.length h
      simp only [Compile.encodeWords, List.flatMap_nil, List.flatMap_cons,
        List.length_nil, List.length_append, Compile.word_bytes_length] at hlen
      omega
  | x :: xs, y :: ys, h => by
      simp only [Compile.encodeWords, List.flatMap_cons] at h
      have hlen : (Compile.wordBytes x).length = (Compile.wordBytes y).length := by
        rw [Compile.word_bytes_length, Compile.word_bytes_length]
      obtain ⟨hxy, hrest⟩ := List.append_inj h hlen
      rw [u32_to_le_bytes_inj x y hxy, encodeWords_inj xs ys hrest]

private theorem array8_eq_of_encodeWords_eq
    (a b : Array aspis_core.field.M31 8#usize)
    (h : Compile.encodeWords a.val = Compile.encodeWords b.val) : a = b :=
  Aeneas.Std.Array.ext a b (encodeWords_inj a.val b.val h)

private theorem encodeChunks_inj_8 :
    ∀ (xs ys : List (List aspis_core.field.M31)),
      (∀ x ∈ xs, x.length = 8) → (∀ y ∈ ys, y.length = 8) →
      Compile.encodeChunks xs = Compile.encodeChunks ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hy, h => by
      have hlen := congrArg List.length h
      have hy8 := hy y (List.mem_cons_self)
      simp only [Compile.encodeChunks, List.flatMap_nil, List.flatMap_cons,
        List.length_nil, List.length_append, Compile.encode_words_length, hy8] at hlen
      omega
  | x :: xs, [], hx, _, h => by
      have hlen := congrArg List.length h
      have hx8 := hx x (List.mem_cons_self)
      simp only [Compile.encodeChunks, List.flatMap_nil, List.flatMap_cons,
        List.length_nil, List.length_append, Compile.encode_words_length, hx8] at hlen
      omega
  | x :: xs, y :: ys, hx, hy, h => by
      simp only [Compile.encodeChunks, List.flatMap_cons] at h
      have hlen : (Compile.encodeWords x).length = (Compile.encodeWords y).length := by
        rw [Compile.encode_words_length, Compile.encode_words_length,
          hx x List.mem_cons_self, hy y List.mem_cons_self]
      obtain ⟨hxy, hrest⟩ := List.append_inj h hlen
      rw [encodeWords_inj x y hxy,
        encodeChunks_inj_8 xs ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
          (fun z hz => hy z (List.mem_cons_of_mem _ hz)) hrest]

private theorem frontierWords_len8
    (f : Array (Array aspis_core.field.M31 8#usize) 20#usize) :
    ∀ x ∈ Compile.frontierWords f, x.length = 8 := by
  have row : ∀ i : Nat, (f[i]!).val.length = 8 := fun i => (f[i]!).property
  intro x hx
  simp only [Compile.frontierWords, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact row _

private theorem frontier_eq_of_encodeChunks_eq
    (f1 f2 : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (h : Compile.encodeChunks (Compile.frontierWords f1) =
         Compile.encodeChunks (Compile.frontierWords f2)) :
    f1 = f2 := by
  have hfw := encodeChunks_inj_8 (Compile.frontierWords f1) (Compile.frontierWords f2)
    (frontierWords_len8 f1) (frontierWords_len8 f2) h
  have hval : f1.val = f2.val := by
    apply List.ext_getElem (by rw [f1.property, f2.property])
    intro i hi1 hi2
    have hi20 : i < 20 := by simpa [f1.property] using hi1
    have hidx : (f1[i]!).val = (f2[i]!).val := by
      have hget := congrArg (fun l => l[i]!) hfw
      interval_cases i <;> simpa [Compile.frontierWords] using hget
    have h1 : f1.val[i]'hi1 = f1[i]! := by simp [getElem!_pos f1.val i hi1]
    have h2 : f2.val[i]'hi2 = f2[i]! := by simp [getElem!_pos f2.val i hi2]
    rw [h1, h2]
    exact Aeneas.Std.Array.ext _ _ hidx
  exact Aeneas.Std.Array.ext f1 f2 hval

/-- All semantic fields read by `terminalOfPublic`, `indexOfPublic`, and
`variantOfPublic` are uniquely determined by `Compile.sourcePublic pub`. -/
private theorem semantic_fields_eq_of_sourcePublic_eq
    (pub1 pub2 : r0.Public)
    (h : Compile.sourcePublic pub1 = Compile.sourcePublic pub2) :
    let s1 := Compile.semanticView pub1
    let s2 := Compile.semanticView pub2
    Own2.variantOfPublic pub1 = Own2.variantOfPublic pub2 ∧
    s1.variant = s2.variant ∧
    s1.anchor = s2.anchor ∧
    s1.nullifier = s2.nullifier ∧
    s1.asset_id = s2.asset_id ∧
    s1.recipient = s2.recipient ∧
    s1.change = s2.change ∧
    s1.withdrawal_amount = s2.withdrawal_amount ∧
    s1.transition.live_snapshot.next_pair_index = s2.transition.live_snapshot.next_pair_index ∧
    s1.transition.live_snapshot.frontier = s2.transition.live_snapshot.frontier ∧
    s1.transition.candidate_afterstate.next_root = s2.transition.candidate_afterstate.next_root ∧
    s1.transition.candidate_afterstate.next_frontier = s2.transition.candidate_afterstate.next_frontier ∧
    s1.fee_amount = s2.fee_amount := by
  have hmb : Compile.publicModelBytes pub1 = Compile.publicModelBytes pub2 :=
    congrArg (fun x : AspisRR.Public => x.pubBytes) h
  have hbytes : Compile.publicBytesList (Compile.semanticView pub1) =
      Compile.publicBytesList (Compile.semanticView pub2) :=
    List.map_injective_iff.mpr modelByte_inj hmb
  have hhead := congrArg List.head? hbytes
  rw [Compile.public_list_head pub1, Compile.public_list_head pub2] at hhead
  cases pub1 with
  | Transfer p1 t1 =>
    cases pub2 with
    | Withdrawal p2 t2 => simp at hhead
    | Transfer p2 t2 =>
      simp only [Compile.semanticView, Compile.publicBytesList, Compile.publicSuffixBytes,
        List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at hbytes
      obtain ⟨hanc, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length, p1.anchor_root.property, p2.anchor_root.property])
      obtain ⟨hnul, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length, p1.nullifier.property, p2.nullifier.property])
      obtain ⟨hass, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length]; rfl)
      have hbytes := (List.cons.inj hbytes).2
      obtain ⟨hrec, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length, p1.recipient_commitment.property, p2.recipient_commitment.property])
      obtain ⟨hchg, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length, p1.change_commitment.property, p2.change_commitment.property])
      have hbytes := (List.cons.inj hbytes).2
      obtain ⟨hidx, hbytes⟩ := List.append_inj hbytes
        (by rw [(core.num.U64.to_le_bytes _).property, (core.num.U64.to_le_bytes _).property])
      obtain ⟨hfr, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.frontier_bytes_length, Compile.frontier_bytes_length])
      obtain ⟨hnr, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length,
          t1.candidate_afterstate.next_root.property, t2.candidate_afterstate.next_root.property])
      obtain ⟨hnf, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.frontier_bytes_length, Compile.frontier_bytes_length])
      obtain ⟨_, hbytes⟩ := List.append_inj hbytes
        (by rw [p1.pool.property, p2.pool.property])
      obtain ⟨_, hbytes⟩ := List.append_inj hbytes
        (by rw [p1.deployment_domain.property, p2.deployment_domain.property])
      have hbytes := (List.cons.inj hbytes).2
      obtain ⟨hfee, _⟩ := List.append_inj hbytes
        (by rw [(core.num.U32.to_le_bytes _).property, (core.num.U32.to_le_bytes _).property])
      have hass' : p1.asset_id = p2.asset_id := by
        have := encodeWords_inj [p1.asset_id] [p2.asset_id] hass
        simpa using this
      exact ⟨rfl, rfl,
        array8_eq_of_encodeWords_eq _ _ hanc,
        array8_eq_of_encodeWords_eq _ _ hnul,
        hass',
        congrArg some (array8_eq_of_encodeWords_eq _ _ hrec),
        array8_eq_of_encodeWords_eq _ _ hchg,
        rfl,
        u64_to_le_bytes_inj _ _ hidx,
        frontier_eq_of_encodeChunks_eq _ _ hfr,
        array8_eq_of_encodeWords_eq _ _ hnr,
        frontier_eq_of_encodeChunks_eq _ _ hnf,
        u32_to_le_bytes_inj _ _ hfee⟩
  | Withdrawal p1 t1 =>
    cases pub2 with
    | Transfer p2 t2 => simp at hhead
    | Withdrawal p2 t2 =>
      simp only [Compile.semanticView, Compile.publicBytesList, Compile.publicSuffixBytes,
        List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at hbytes
      obtain ⟨hanc, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length, p1.anchor_root.property, p2.anchor_root.property])
      obtain ⟨hnul, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length, p1.nullifier.property, p2.nullifier.property])
      obtain ⟨hass, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length]; rfl)
      have hbytes := (List.cons.inj hbytes).2
      obtain ⟨hchg, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length, p1.change_commitment.property, p2.change_commitment.property])
      have hbytes := (List.cons.inj hbytes).2
      obtain ⟨hamt, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length]; rfl)
      obtain ⟨hidx, hbytes⟩ := List.append_inj hbytes
        (by rw [(core.num.U64.to_le_bytes _).property, (core.num.U64.to_le_bytes _).property])
      obtain ⟨hfr, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.frontier_bytes_length, Compile.frontier_bytes_length])
      obtain ⟨hnr, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.encode_words_length, Compile.encode_words_length,
          t1.candidate_afterstate.next_root.property, t2.candidate_afterstate.next_root.property])
      obtain ⟨hnf, hbytes⟩ := List.append_inj hbytes
        (by rw [Compile.frontier_bytes_length, Compile.frontier_bytes_length])
      obtain ⟨_, hbytes⟩ := List.append_inj hbytes
        (by rw [p1.pool.property, p2.pool.property])
      obtain ⟨_, hbytes⟩ := List.append_inj hbytes
        (by rw [p1.deployment_domain.property, p2.deployment_domain.property])
      have hbytes := (List.cons.inj hbytes).2
      obtain ⟨_, hbytes⟩ := List.append_inj hbytes
        (by rw [p1.destination_token_account.property, p2.destination_token_account.property])
      obtain ⟨hfee, _⟩ := List.append_inj hbytes
        (by rw [(core.num.U32.to_le_bytes _).property, (core.num.U32.to_le_bytes _).property])
      have hass' : p1.asset_id = p2.asset_id := by
        have := encodeWords_inj [p1.asset_id] [p2.asset_id] hass
        simpa using this
      have hamt' : p1.amount = p2.amount := by
        have := encodeWords_inj [p1.amount] [p2.amount] hamt
        simpa using this
      exact ⟨rfl, rfl,
        array8_eq_of_encodeWords_eq _ _ hanc,
        array8_eq_of_encodeWords_eq _ _ hnul,
        hass',
        rfl,
        array8_eq_of_encodeWords_eq _ _ hchg,
        congrArg some hamt',
        u64_to_le_bytes_inj _ _ hidx,
        frontier_eq_of_encodeChunks_eq _ _ hfr,
        array8_eq_of_encodeWords_eq _ _ hnr,
        frontier_eq_of_encodeChunks_eq _ _ hnf,
        u32_to_le_bytes_inj _ _ hfee⟩

private theorem digestWalkPolynomial_congr
    (s1 s2 : I3.DigestSource)
    (hidx : s1.next_pair_index = s2.next_pair_index)
    (hfr : s1.frontier = s2.frontier)
    (high low z old : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact) :
    ∀ n, I3.digestWalkPolynomial s1 high low z old n =
         I3.digestWalkPolynomial s2 high low z old n
  | 0 => rfl
  | n + 1 => by
      simp only [I3.digestWalkPolynomial, I3.digestAppendPolynomial, I3.digestEmptyChoice,
        hidx, hfr, digestWalkPolynomial_congr s1 s2 hidx hfr high low z old n]

private theorem completeTerminalPolynomial_congr
    (s1 s2 : SemanticPublic)
    (hv : s1.variant = s2.variant)
    (hanc : s1.anchor = s2.anchor)
    (hnul : s1.nullifier = s2.nullifier)
    (hass : s1.asset_id = s2.asset_id)
    (hrec : s1.recipient = s2.recipient)
    (hchg : s1.change = s2.change)
    (hamt : s1.withdrawal_amount = s2.withdrawal_amount)
    (hidx : s1.transition.live_snapshot.next_pair_index = s2.transition.live_snapshot.next_pair_index)
    (hfr : s1.transition.live_snapshot.frontier = s2.transition.live_snapshot.frontier)
    (hnr : s1.transition.candidate_afterstate.next_root = s2.transition.candidate_afterstate.next_root)
    (hnf : s1.transition.candidate_afterstate.next_frontier = s2.transition.candidate_afterstate.next_frontier)
    (hfee : s1.fee_amount = s2.fee_amount)
    (lambda : aspis_core.field.QM31)
    (chi theta mu : AspisV8R15.ExactTowerBase.QM31Exact)
    (zc : Fin 10 → AspisV8R15.ExactTowerBase.QM31Exact)
    (p coord : Nat → Polynomial AspisV8R15.ExactTowerBase.QM31Exact) :
    I3.completeTerminalPolynomial s1 lambda chi theta mu zc p coord =
    I3.completeTerminalPolynomial s2 lambda chi theta mu zc p coord := by
  unfold I3.completeTerminalPolynomial I3.completeCompositionPolynomial
    I3.assembledCompositionPolynomial I3.semanticPackedPolynomial
    I3.semanticScalarPolynomial I3.publicDigestPolynomial
    I3.digestPublicRootPolynomial I3.digestPublicPrefixPolynomial
    I3.digestRecipientPolynomial I3.digestNullifierPolynomial I3.digestAnchorPolynomial
  rw [hv, hanc, hnul, hass, hrec, hchg, hamt, hidx, hnr, hnf, hfee,
    digestWalkPolynomial_congr s1.transition.live_snapshot s2.transition.live_snapshot hidx hfr]

/-- Everything `protocolOfPublic` reads from `pub : r0.Public` is a deterministic
function of `Compile.sourcePublic pub`. -/
theorem protocolOfPublic_eq_of_sourcePublic_eq
    (ownEffects : Compile.SourceEffects) (pub1 pub2 : r0.Public)
    (h : Compile.sourcePublic pub1 = Compile.sourcePublic pub2) :
    Own2.protocolOfPublic ownEffects pub1 = Own2.protocolOfPublic ownEffects pub2 := by
  obtain ⟨hvar, hv, hanc, hnul, hass, hrec, hchg, hamt, hidx, hfr, hnr, hnf, hfee⟩ :=
    semantic_fields_eq_of_sourcePublic_eq pub1 pub2 h
  have hterm : Own2.terminalOfPublic pub1 = Own2.terminalOfPublic pub2 := by
    funext q pt c
    unfold Own2.terminalOfPublic I3.terminal40
    rw [completeTerminalPolynomial_congr _ _ hv hanc hnul hass hrec hchg hamt hidx hfr hnr hnf hfee]
  have hindex : Own2.indexOfPublic pub1 = Own2.indexOfPublic pub2 := by
    unfold Own2.indexOfPublic
    rw [hidx]
  unfold Own2.protocolOfPublic
  rw [hterm, hindex, hvar]

/-- `ownProtoOf` is independent of `Classical.choose`: on `Compile.sourcePublic pub`
it returns `some (protocolOfPublic ownEffects pub)`. -/
theorem ownProtoOf_sourcePublic
    (ownEffects : Compile.SourceEffects) (pub : r0.Public) :
    Own2.ownProtoOf ownEffects (Compile.sourcePublic pub) =
      some (Own2.protocolOfPublic ownEffects pub) := by
  have h : Own2.IsSemanticStatement (Compile.sourcePublic pub) := ⟨pub, rfl⟩
  simp only [Own2.ownProtoOf, h, ↓reduceDIte]
  exact congrArg some (protocolOfPublic_eq_of_sourcePublic_eq ownEffects (Classical.choose h) pub
    (Classical.choose_spec h))

/-- On any compiled payment's public input, `ownProtoOf` returns a protocol whose
`ManySpend.WitnessValid` and `ManySpend.Relation` are identical to the row's protocol. -/
theorem ownProtoOf_compiled_relation_eq
    (ownEffects : Compile.SourceEffects) (c : CompiledPayment) :
    let row := compiledRow c
    let P_own := Own2.protocolOfPublic ownEffects (I3.publicOf32 c.payment c.compiled)
    Own2.ownProtoOf ownEffects row.publicInput = some P_own ∧
    (∀ w, ManySpend.WitnessValid Compile.maskPivot P_own.g P_own.base (protocolLayout P_own)
        P_own.words P_own.tower P_own.terminal row.publicInput w =
      ManySpend.WitnessValid Compile.maskPivot row.protocol.g row.protocol.base
        (protocolLayout row.protocol) row.protocol.words row.protocol.tower
        row.protocol.terminal row.publicInput w) ∧
    (∀ w, ManySpend.Relation Compile.maskPivot P_own.g P_own.base (protocolLayout P_own)
        P_own.words P_own.tower P_own.terminal row.publicInput w =
      ManySpend.Relation Compile.maskPivot row.protocol.g row.protocol.base
        (protocolLayout row.protocol) row.protocol.words row.protocol.tower
        row.protocol.terminal row.publicInput w) := by
  intro row P_own
  have hpub : row.publicInput = Compile.sourcePublic (I3.publicOf32 c.payment c.compiled) := rfl
  have hproto : Own2.ownProtoOf ownEffects row.publicInput = some P_own := by
    rw [hpub]
    exact ownProtoOf_sourcePublic ownEffects (I3.publicOf32 c.payment c.compiled)
  have hterm : P_own.terminal = row.protocol.terminal :=
    (Own2.protocolOfPublic_compiled_fields ownEffects c.payment c.compiled).1
  refine ⟨hproto, ?_, ?_⟩
  · intro w
    change ManySpend.WitnessValid Compile.maskPivot P_own.g P_own.base (protocolLayout P_own)
        P_own.words P_own.tower P_own.terminal row.publicInput w =
      ManySpend.WitnessValid Compile.maskPivot P_own.g P_own.base (protocolLayout P_own)
        P_own.words P_own.tower row.protocol.terminal row.publicInput w
    rw [hterm]
  · intro w
    change ManySpend.Relation Compile.maskPivot P_own.g P_own.base (protocolLayout P_own)
        P_own.words P_own.tower P_own.terminal row.publicInput w =
      ManySpend.Relation Compile.maskPivot P_own.g P_own.base (protocolLayout P_own)
        P_own.words P_own.tower row.protocol.terminal row.publicInput w
    rw [hterm]

end ManySpend.Own3
end

#print axioms ManySpend.Own3.protocolOfPublic_eq_of_sourcePublic_eq
#print axioms ManySpend.Own3.ownProtoOf_sourcePublic
#print axioms ManySpend.Own3.ownProtoOf_compiled_relation_eq
