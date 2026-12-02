import R1SemanticPublicWire

/-! A successful mathematical wire decode reconstructs the exact input list.
The theorem is about the Lean codec only; source-parser correspondence is a
separate obligation.
PIN2 (2026-11-10): the common suffix includes the pool/domain/destination fields. -/
set_option autoImplicit false
namespace AspisR1.SemanticPublicWireSound

open AspisR1.SemanticPublicWire

private theorem expect_sound (tag : Byte) (bytes rest : List Byte)
    (h : expect tag bytes = some rest) : bytes = tag :: rest := by
  cases bytes with
  | nil => simp [expect] at h
  | cons head tail =>
      by_cases hh : head = tag
      · simp [expect, hh] at h
        subst head
        subst rest
        rfl
      · simp [expect, hh] at h

private theorem readDestination_sound (bytes : List Byte) (d : Option Bytes32)
    (rest : List Byte) (h : readDestination bytes = some (d, rest)) :
    bytes = encodeDestination d ++ rest := by
  cases bytes with
  | nil => simp [readDestination] at h
  | cons tag tail =>
      by_cases h0 : tag = 0
      · subst tag
        simp [readDestination] at h
        obtain ⟨hd, hr⟩ := h
        subst d
        subst rest
        rfl
      · by_cases h1 : tag = 1
        · subst tag
          have h' : (readBytes32 tail).map (fun p => (some p.1, p.2)) = some (d, rest) := by
            simpa only [readDestination, if_neg h0, if_true] using h
          cases hb : readBytes32 tail with
          | none => rw [hb] at h'; cases h'
          | some bp =>
              rcases bp with ⟨b, rest'⟩
              rw [hb] at h'
              have hp : ((some b, rest') : Option Bytes32 × List Byte) = (d, rest) :=
                Option.some.inj h'
              have hd' : some b = d := congrArg Prod.fst hp
              have hr' : rest' = rest := congrArg Prod.snd hp
              subst hd' hr'
              have htail : tail = encodeBytes32 b ++ rest' :=
                PublicByteCursor.read_sound 32 decodeBytes32 encodeBytes32 tail b rest'
                  (by intro bs x hx; exact encodeBytes32_of_decodeBytes32 bs x hx) hb
              rw [htail]
              rfl
        · simp [readDestination, h0, h1] at h

/-- Relayer v2: the fixed-width u32 fee read returns its encoding (length arithmetic only). -/
private theorem decodeFee_back (bs : List Byte) (x : RetainedFieldByteCodec.RawWord)
    (h : decodeFee bs = some x) :
    List.ofFn (RetainedFieldByteCodec.encodeWordLE x) = bs := by
  cases hf : RetainedFieldByteCodec.fixedBytes? 4 bs with
  | none => simp [decodeFee, hf] at h
  | some word =>
      have hw : RetainedFieldByteCodec.decodeWordLE word = x := by
        simpa [decodeFee, hf] using h
      calc
        List.ofFn (RetainedFieldByteCodec.encodeWordLE x)
            = List.ofFn word := by
          rw [← hw, RetainedFieldByteCodec.encodeWordLE_decodeWordLE]
        _ = bs := ListFieldCodec.fixedBytes?_sound 4 bs word hf

theorem decodeAfter_sound (anchor nullifier : Digest) (assetId : M31)
    (change : Digest) (bytes : List Byte) (c : Common)
    (h : decodeAfter anchor nullifier assetId change bytes = some c) :
    c.anchor = anchor ∧ c.nullifier = nullifier ∧ c.assetId = assetId ∧
      c.change = change ∧ bytes = afterBytes c := by
  unfold decodeAfter at h
  obtain ⟨⟨index, rest1⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨snapshot, rest2⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨root, rest3⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨frontier, rest4⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨pool, rest5⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨domain, rest6⟩, hdm, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨destination, rest7⟩, hds, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨fee, rest8⟩, hfee, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨payout, rest9⟩, hpay, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨digest, rest10⟩, hdig, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨⟨anchorSeq, rest11⟩, hseq, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  split at h
  · rename_i hemp
    have hnil : rest11 = [] := List.isEmpty_iff.mp hemp
    subst hnil
    have hc : c = ⟨anchor, nullifier, assetId, change,
        index, snapshot, root, frontier, pool, domain,
        destination, fee, payout, digest, anchorSeq⟩ := (Option.some.inj h).symm
    have hiBytes : bytes = PublicIndexListCodec.encode index ++ rest1 :=
      PublicByteCursor.read_sound 8 PublicIndexListCodec.decode
        PublicIndexListCodec.encode bytes index rest1
        (by intro bs x hx; exact PublicIndexListCodec.encode_of_decode bs x hx)
        hi
    have hsBytes : rest1 = PublicFieldBlockCodec.encodeFrontier snapshot ++ rest2 :=
      PublicByteCursor.read_sound 640 PublicFieldBlockCodec.decodeFrontier
        PublicFieldBlockCodec.encodeFrontier rest1 snapshot rest2
        (by intro bs x hx; exact PublicFieldBlockCodec.encodeFrontier_of_decodeFrontier bs x hx)
        hs
    have hrBytes : rest2 = PublicFieldBlockCodec.encodeDigest root ++ rest3 :=
      PublicByteCursor.read_sound 32 PublicFieldBlockCodec.decodeDigest
        PublicFieldBlockCodec.encodeDigest rest2 root rest3
        (by intro bs x hx; exact PublicFieldBlockCodec.encodeDigest_of_decodeDigest bs x hx)
        hr
    have hfBytes : rest3 = PublicFieldBlockCodec.encodeFrontier frontier ++ rest4 :=
      PublicByteCursor.read_sound 640 PublicFieldBlockCodec.decodeFrontier
        PublicFieldBlockCodec.encodeFrontier rest3 frontier rest4
        (by intro bs x hx; exact PublicFieldBlockCodec.encodeFrontier_of_decodeFrontier bs x hx)
        hf
    have hpBytes : rest4 = encodeBytes32 pool ++ rest5 :=
      PublicByteCursor.read_sound 32 decodeBytes32 encodeBytes32 rest4 pool rest5
        (by intro bs x hx; exact encodeBytes32_of_decodeBytes32 bs x hx) hp
    have hdmBytes : rest5 = encodeBytes32 domain ++ rest6 :=
      PublicByteCursor.read_sound 32 decodeBytes32 encodeBytes32 rest5 domain rest6
        (by intro bs x hx; exact encodeBytes32_of_decodeBytes32 bs x hx) hdm
    have hdsBytes : rest6 = encodeDestination destination ++ rest7 :=
      readDestination_sound rest6 destination rest7 hds
    have hfeeBytes : rest7 = List.ofFn (RetainedFieldByteCodec.encodeWordLE fee) ++ rest8 :=
      PublicByteCursor.read_sound 4 decodeFee
        (fun x => List.ofFn (RetainedFieldByteCodec.encodeWordLE x)) rest7 fee rest8
        (by intro bs x hx; exact decodeFee_back bs x hx) hfee
    have hpayBytes : rest8 = List.ofFn payout ++ rest9 :=
      PublicByteCursor.read_sound 32 (RetainedFieldByteCodec.fixedBytes? 32)
        (fun f => List.ofFn f) rest8 payout rest9
        (by intro bs x hx; exact ListFieldCodec.fixedBytes?_sound 32 bs x hx) hpay
    have hdigBytes : rest9 = List.ofFn digest ++ rest10 :=
      PublicByteCursor.read_sound 32 (RetainedFieldByteCodec.fixedBytes? 32)
        (fun f => List.ofFn f) rest9 digest rest10
        (by intro bs x hx; exact ListFieldCodec.fixedBytes?_sound 32 bs x hx) hdig
    have hseqBytes : rest10 = PublicIndexListCodec.encode anchorSeq ++ [] :=
      PublicByteCursor.read_sound 8 PublicIndexListCodec.decode
        PublicIndexListCodec.encode rest10 anchorSeq []
        (by intro bs x hx; exact PublicIndexListCodec.encode_of_decode bs x hx)
        hseq
    subst hc
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [hiBytes, hsBytes, hrBytes, hfBytes, hpBytes, hdmBytes, hdsBytes, hfeeBytes,
      hpayBytes, hdigBytes, hseqBytes]
    simp only [afterBytes, bindingBytes, List.append_assoc, List.append_nil]
  · cases h

private theorem decodeTransfer_sound (bytes : List Byte) (wire : Wire)
    (h : decodeTransfer bytes = some wire) :
    ∃ c recipient, wire = .transfer c recipient ∧ encode wire = 0 :: bytes := by
  unfold decodeTransfer at h
  cases ha : readDigest bytes with
  | none => simp [ha] at h
  | some ap =>
      rcases ap with ⟨anchor, rest1⟩
      simp [ha] at h
      cases hn : readDigest rest1 with
      | none => simp [hn] at h
      | some np =>
          rcases np with ⟨nullifier, rest2⟩
          simp [hn] at h
          cases hx : readField rest2 with
          | none => simp [hx] at h
          | some xp =>
              rcases xp with ⟨asset, rest3⟩
              simp [hx] at h
              cases ht : expect 1 rest3 with
              | none => simp [ht] at h
              | some rest4 =>
                  simp [ht] at h
                  cases hr : readDigest rest4 with
                  | none => simp [hr] at h
                  | some rp =>
                      rcases rp with ⟨recipientRead, rest5⟩
                      simp [hr] at h
                      cases hc : readDigest rest5 with
                      | none => simp [hc] at h
                      | some cp =>
                          rcases cp with ⟨changeRead, rest6⟩
                          simp [hc] at h
                          cases hz : expect 0 rest6 with
                          | none => simp [hz] at h
                          | some rest7 =>
                              simp [hz] at h
                              cases haft : decodeAfter anchor nullifier asset changeRead rest7 with
                              | none => simp [haft] at h
                              | some decoded =>
                                  simp [haft] at h
                                  cases wire with
                                  | transfer c recipient =>
                                    have hparts : decoded = c ∧ recipientRead = recipient := by
                                      simpa using h
                                    rcases hparts with ⟨hdecoded, hrecipient⟩
                                    subst decoded
                                    subst recipientRead
                                    rcases decodeAfter_sound anchor nullifier asset changeRead rest7 c haft with
                                      ⟨hanchor, hnullifier, hasset, hchange, hafter⟩
                                    have hAnchorBytes := PublicByteCursor.read_sound 32
                                      PublicFieldBlockCodec.decodeDigest PublicFieldBlockCodec.encodeDigest
                                      bytes anchor rest1
                                      (by intro bs x hx; exact PublicFieldBlockCodec.encodeDigest_of_decodeDigest bs x hx) ha
                                    have hNullifierBytes := PublicByteCursor.read_sound 32
                                      PublicFieldBlockCodec.decodeDigest PublicFieldBlockCodec.encodeDigest
                                      rest1 nullifier rest2
                                      (by intro bs x hx; exact PublicFieldBlockCodec.encodeDigest_of_decodeDigest bs x hx) hn
                                    have hAssetBytes := PublicByteCursor.read_sound 4
                                      ExactLeafFieldCodec.decodeM31 ExactLeafFieldCodec.encodeM31
                                      rest2 asset rest3
                                      (by intro bs x hx; exact ExactLeafFieldCodec.encodeM31_of_decodeM31 bs x hx) hx
                                    have hRecipientBytes := PublicByteCursor.read_sound 32
                                      PublicFieldBlockCodec.decodeDigest PublicFieldBlockCodec.encodeDigest
                                      rest4 recipient rest5
                                      (by intro bs x hx; exact PublicFieldBlockCodec.encodeDigest_of_decodeDigest bs x hx) hr
                                    have hChangeBytes := PublicByteCursor.read_sound 32
                                      PublicFieldBlockCodec.decodeDigest PublicFieldBlockCodec.encodeDigest
                                      rest5 changeRead rest6
                                      (by intro bs x hx; exact PublicFieldBlockCodec.encodeDigest_of_decodeDigest bs x hx) hc
                                    have hSep1 : rest3 = 1 :: rest4 := expect_sound 1 rest3 rest4 ht
                                    have hSep0 : rest6 = 0 :: rest7 := expect_sound 0 rest6 rest7 hz
                                    have hrest : bytes = header c ++ [1] ++
                                      PublicFieldBlockCodec.encodeDigest recipient ++
                                      PublicFieldBlockCodec.encodeDigest c.change ++ [0] ++ afterBytes c := by
                                      rw [hAnchorBytes, hNullifierBytes, hAssetBytes, hSep1,
                                        hRecipientBytes, hChangeBytes, hSep0, hafter]
                                      rw [← hanchor, ← hnullifier, ← hasset, ← hchange]
                                      simp only [header, List.append_assoc]
                                      simp only [List.singleton_append]
                                    refine ⟨c, recipient, rfl, ?_⟩
                                    simpa [encode] using
                                      (congrArg (fun xs : List Byte => 0 :: xs) hrest).symm
                                  | withdrawal c amount => cases h

private theorem decodeWithdrawal_sound (bytes : List Byte) (wire : Wire)
    (h : decodeWithdrawal bytes = some wire) :
    ∃ c amount, wire = .withdrawal c amount ∧ encode wire = 1 :: bytes := by
  unfold decodeWithdrawal at h
  cases ha : readDigest bytes with
  | none => simp [ha] at h
  | some ap =>
      rcases ap with ⟨anchor, rest1⟩
      simp [ha] at h
      cases hn : readDigest rest1 with
      | none => simp [hn] at h
      | some np =>
          rcases np with ⟨nullifier, rest2⟩
          simp [hn] at h
          cases hx : readField rest2 with
          | none => simp [hx] at h
          | some xp =>
              rcases xp with ⟨asset, rest3⟩
              simp [hx] at h
              cases hz : expect 0 rest3 with
              | none => simp [hz] at h
              | some rest4 =>
                  simp [hz] at h
                  cases hc : readDigest rest4 with
                  | none => simp [hc] at h
                  | some cp =>
                      rcases cp with ⟨changeRead, rest5⟩
                      simp [hc] at h
                      cases ht : expect 1 rest5 with
                      | none => simp [ht] at h
                      | some rest6 =>
                          simp [ht] at h
                          cases hm : readField rest6 with
                          | none => simp [hm] at h
                          | some mp =>
                              rcases mp with ⟨amountRead, rest7⟩
                              simp [hm] at h
                              cases haFt : decodeAfter anchor nullifier asset changeRead rest7 with
                              | none => simp [haFt] at h
                              | some decoded =>
                                  simp [haFt] at h
                                  cases wire with
                                  | withdrawal c amount =>
                                    have hparts : decoded = c ∧ amountRead = amount := by
                                      simpa using h
                                    rcases hparts with ⟨hdecoded, hamount⟩
                                    subst decoded
                                    subst amountRead
                                    rcases decodeAfter_sound anchor nullifier asset changeRead rest7 c haFt with
                                      ⟨hanchor, hnullifier, hasset, hchange, hafter⟩
                                    have hAnchorBytes := PublicByteCursor.read_sound 32
                                      PublicFieldBlockCodec.decodeDigest PublicFieldBlockCodec.encodeDigest
                                      bytes anchor rest1
                                      (by intro bs x hx; exact PublicFieldBlockCodec.encodeDigest_of_decodeDigest bs x hx) ha
                                    have hNullifierBytes := PublicByteCursor.read_sound 32
                                      PublicFieldBlockCodec.decodeDigest PublicFieldBlockCodec.encodeDigest
                                      rest1 nullifier rest2
                                      (by intro bs x hx; exact PublicFieldBlockCodec.encodeDigest_of_decodeDigest bs x hx) hn
                                    have hAssetBytes := PublicByteCursor.read_sound 4
                                      ExactLeafFieldCodec.decodeM31 ExactLeafFieldCodec.encodeM31
                                      rest2 asset rest3
                                      (by intro bs x hx; exact ExactLeafFieldCodec.encodeM31_of_decodeM31 bs x hx) hx
                                    have hChangeBytes := PublicByteCursor.read_sound 32
                                      PublicFieldBlockCodec.decodeDigest PublicFieldBlockCodec.encodeDigest
                                      rest4 changeRead rest5
                                      (by intro bs x hx; exact PublicFieldBlockCodec.encodeDigest_of_decodeDigest bs x hx) hc
                                    have hAmountBytes := PublicByteCursor.read_sound 4
                                      ExactLeafFieldCodec.decodeM31 ExactLeafFieldCodec.encodeM31
                                      rest6 amount rest7
                                      (by intro bs x hx; exact ExactLeafFieldCodec.encodeM31_of_decodeM31 bs x hx) hm
                                    have hSep0 : rest3 = 0 :: rest4 := expect_sound 0 rest3 rest4 hz
                                    have hSep1 : rest5 = 1 :: rest6 := expect_sound 1 rest5 rest6 ht
                                    have hrest : bytes = header c ++ [0] ++
                                      PublicFieldBlockCodec.encodeDigest c.change ++ [1] ++
                                      ExactLeafFieldCodec.encodeM31 amount ++ afterBytes c := by
                                      rw [hAnchorBytes, hNullifierBytes, hAssetBytes, hSep0,
                                        hChangeBytes, hSep1, hAmountBytes, hafter]
                                      rw [← hanchor, ← hnullifier, ← hasset, ← hchange]
                                      simp only [header, List.append_assoc]
                                      simp only [List.singleton_append]
                                    refine ⟨c, amount, rfl, ?_⟩
                                    simpa [encode] using
                                      (congrArg (fun xs : List Byte => 1 :: xs) hrest).symm
                                  | transfer c recipient => cases h

theorem encode_of_decode (bytes : List Byte) (wire : Wire)
    (h : decode bytes = some wire) : encode wire = bytes := by
  cases bytes with
  | nil => simp [decode] at h
  | cons tag rest =>
      change (if tag = 0 then decodeTransfer rest
        else if tag = 1 then decodeWithdrawal rest else none) = some wire at h
      by_cases hzero : tag = 0
      · simp [hzero] at h
        obtain ⟨c, recipient, hwire, hbody⟩ := decodeTransfer_sound rest wire h
        rw [hwire]
        have hbody' : encode (.transfer c recipient) = 0 :: rest := by
          simpa [hwire] using hbody
        simpa [hzero] using hbody'
      · by_cases hone : tag = 1
        · simp [hone] at h
          obtain ⟨c, amount, hwire, hbody⟩ := decodeWithdrawal_sound rest wire h
          rw [hwire]
          have hbody' : encode (.withdrawal c amount) = 1 :: rest := by
            simpa [hwire] using hbody
          simpa [hzero, hone] using hbody'
        · simp [hzero, hone] at h

#print axioms decodeAfter_sound
#print axioms encode_of_decode
end AspisR1.SemanticPublicWireSound
