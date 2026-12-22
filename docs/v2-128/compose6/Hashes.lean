import compose5.Withdrawal

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std
open V2.Sound.RO V2.Sound.RO.Exchange V2.Refine V2.Refine.Fwd8 V2.Refine.Rev
open V2.Refine.Iff.Fixture V2.Refine.Iff.Accepting V2.Funds10 V2.Funds10.Sample

/-- Exact byte lists hashed by the three Pool/adapter SHA-256 calls outside
the 1,263-entry verifier trace `frozenTrace`. -/
def carrierParts : Slice (Slice U8) :=
  (Array.make 2#usize
    [AspisV2Pool.aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN,
      suffix.to_slice]).to_slice

def seedParts : Slice (Slice U8) :=
  (Array.make 3#usize
    [AspisV2Pool.pair_forest_w24.NULLIFIER_MARKER_24_SEED_DOMAIN.to_slice,
      pk_master.to_slice, serialBytes.to_slice]).to_slice

def bindingParts : Slice (Slice U8) :=
  (Array.make 9#usize
    [(Array.make 28#usize [
        65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 58#u8, 86#u8, 50#u8, 58#u8, 70#u8,
        53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 65#u8, 83#u8, 82#u8, 50#u8, 52#u8,
        45#u8, 66#u8, 73#u8, 78#u8, 68#u8, 73#u8, 78#u8, 71#u8]).to_slice,
      profile.to_slice, release.to_slice, program.to_slice, domain.to_slice,
      (Array.make 1#usize [3#u8]).to_slice,
      (core.num.U64.to_le_bytes 1#u64).to_slice,
      (core.num.U64.to_le_bytes 1#u64).to_slice,
      payBytes.to_slice]).to_slice

def carrierKey : Exchange.Bytes := keyBytes carrierParts
def seedKey : Exchange.Bytes := keyBytes seedParts
def bindingKey : Exchange.Bytes := keyBytes bindingParts

theorem carrierKey_length : carrierKey.length = 216 := by
  unfold carrierKey carrierParts keyBytes
  simp [V2.Refine.bytes_length, Array.val_to_slice, Array.property,
    AspisV2Pool.aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN]

theorem seedKey_length : seedKey.length = 92 := by
  unfold seedKey seedParts keyBytes
  simp [V2.Refine.bytes_length, Array.val_to_slice, Array.property,
    AspisV2Pool.pair_forest_w24.NULLIFIER_MARKER_24_SEED_DOMAIN]

theorem bindingKey_length : bindingKey.length = 489 := by
  unfold bindingKey bindingParts keyBytes
  simp [V2.Refine.bytes_length, Array.val_to_slice, Array.property]

private theorem encoded_length (n : ℕ) (w : ℕ → ℕ) : (Fwd8.encoded n w).length = n := by
  simp [Fwd8.encoded]

private theorem octets_length (d : V2.Sound.RO.Digest) : (octets d).length = 32 := by
  simp [octets]

private theorem le32_length (n : ℕ) : (le32 n).length = 4 := by
  simp [le32]

private theorem fixtureFrame_length_ne (r : ℕ) :
    32 + (fixtureFrame r).length ≠ 92 ∧
    32 + (fixtureFrame r).length ≠ 216 ∧
    32 + (fixtureFrame r).length ≠ 489 := by
  have hpLen : (fixtureFramePayload r).length ∈
      [0, 20, 32, 40, 80, 240, 272, 540, 1800, 2400, 2560] := by
    unfold fixtureFramePayload
    split_ifs
    · simp [octets_length]
    · simp [encoded_length]
    · simp [encoded_length]
    · simp [encoded_length]
    · simp [encoded_length]
    · simp [encoded_length]
    · simp [encoded_length]
    · simp [octets_length, encoded_length]
    · simp [encoded_length]
    · simp [frozenClaimsBytes, encoded_length]
    · simp [encoded_length]
    · simp
  unfold fixtureFrame
  cases hs : shape r with
  | none => simp
  | some p =>
    rcases p with ⟨tag, n⟩
    have htag : tag.length ≤ 1 := by
      unfold shape at hs
      split_ifs at hs
      all_goals
        first
        | (injection hs with h; cases h; simp)
        | (split at hs <;> (try cases hs) <;> simp)
    simp only [List.length_append, List.length_cons, List.length_nil, le32_length]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpLen
    rcases hpLen with h | h | h | h | h | h | h | h | h | h | h <;> omega

private theorem frozenKey_length_ne (i : Fin 1263) :
    (frozenKey i).length ≠ 92 ∧ (frozenKey i).length ≠ 216 ∧ (frozenKey i).length ≠ 489 := by
  unfold frozenKey keyOfSpec
  match htag : specTag i.val with
  | 0 =>
    simp only [↓reduceIte, List.length_append, octets_length]
    have h1 : Pin3Wire.pin3Header.length = 74 := by decide
    have h2 : fixturePubBytes.length = 2037 := fixturePubBytes_length
    omega
  | 1 =>
    simp only [List.length_append, octets_length]
    exact fixtureFrame_length_ne (specB i.val)
  | 2 => simp [octets_length]
  | 3 => simp [octets_length]
  | 4 => simp [octets_length]
  | 5 => simp [octets_length]
  | 6 => simp [octets_length]
  | 7 =>
    have hr : Exchange.reseed.length = 34 := by decide
    simp [hr, octets_length]
  | 8 =>
    unfold openingLeaf0
    simp [List.length_append, encoded_length, octets_length]
  | 9 =>
    unfold openingLeaf1
    simp [List.length_append, encoded_length, octets_length]
  | 10 =>
    unfold openingLeaf2
    simp [List.length_append, encoded_length, octets_length]
  | n + 11 =>
    unfold branch
    simp [octets_length]

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (a, b) :: t, k, v, h => by
    simp only [List.lookup] at h
    by_cases hka : (k == a) = true
    · rw [hka] at h
      have hkeq : k = a := eq_of_beq hka
      have hveq : b = v := Option.some.inj h
      subst hkeq; subst hveq
      exact List.mem_cons_self
    · have hfalse : (k == a) = false := Bool.eq_false_iff.mpr hka
      rw [hfalse] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem frozenTrace_lookup_none_of_len {k : Exchange.Bytes}
    (h : k.length = 92 ∨ k.length = 216 ∨ k.length = 489) :
    frozenTrace.lookup k = none := by
  cases hlu : frozenTrace.lookup k with
  | none => rfl
  | some d =>
    have hmem : (k, d) ∈ frozenTrace := lookup_mem hlu
    unfold frozenTrace at hmem
    rw [List.mem_reverse, List.mem_ofFn] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hkeq : frozenKey i = k := congrArg Prod.fst hi
    have hne := frozenKey_length_ne i
    rw [hkeq] at hne
    rcases h with h92 | h216 | h489
    · exact False.elim (hne.1 h92)
    · exact False.elim (hne.2.1 h216)
    · exact False.elim (hne.2.2 h489)

/-- Continuation outside the 1,263-entry verifier trace `frozenTrace` that also
assigns the three recorded Pool/adapter SHA-256 digests (carrier, marker seed,
and terminal binding). -/
def poolContinuation (k : Exchange.Bytes) : Block :=
  if k = carrierKey then payment.delivery_digest
  else if k = seedKey then seedDigest
  else if k = bindingKey then binding
  else Array.repeat 32#usize 0#u8

private theorem hashv_of_sha {H : Exchange.Bytes → Block} (spec : SHA H)
    (ext : JointExternalAgreement24) (parts : Slice (Slice U8)) :
    ∃ d, AspisV2Pool.solana_sha256_hasher.hashv parts = .ok d ∧
      AspisV2Pool.solana_hash.Hash.to_bytes d = .ok (H (keyBytes parts)) := by
  have hs := spec parts
  cases hv : _root_.solana_sha256_hasher.hashv parts with
  | ret d =>
    change _root_.solana_sha256_hasher.hashv parts = .ok d at hv
    simp only [hv, bind_ok] at hs
    refine ⟨d, (ext.hashv_eq parts).trans hv, (ext.hash_to_bytes_eq d).trans hs⟩
  | vis e k => rw [hv] at hs; simp at hs
  | div => rw [hv] at hs; simp at hs

theorem carrierHash_of_sha (spec : SHA (extendLog poolContinuation))
    (ext : JointExternalAgreement24) : CarrierHash := by
  obtain ⟨d, h1, h2⟩ := hashv_of_sha spec ext carrierParts
  have hlu : frozenTrace.lookup carrierKey = none :=
    frozenTrace_lookup_none_of_len (.inr (.inl carrierKey_length))
  have hev : extendLog poolContinuation (keyBytes carrierParts) = payment.delivery_digest := by
    change extendLog poolContinuation carrierKey = _
    rw [extendLog, hlu, poolContinuation, ite_eq_left rfl]
  rw [hev] at h2
  exact ⟨d, h1, h2⟩

theorem seedHash_of_sha (spec : SHA (extendLog poolContinuation))
    (ext : JointExternalAgreement24) : SeedHash := by
  obtain ⟨d, h1, h2⟩ := hashv_of_sha spec ext seedParts
  have hlu : frozenTrace.lookup seedKey = none :=
    frozenTrace_lookup_none_of_len (.inl seedKey_length)
  have hne : seedKey ≠ carrierKey := by
    intro h; have := congrArg List.length h
    rw [seedKey_length, carrierKey_length] at this; omega
  have hev : extendLog poolContinuation (keyBytes seedParts) = seedDigest := by
    change extendLog poolContinuation seedKey = _
    rw [extendLog, hlu, poolContinuation, ite_eq_right hne, ite_eq_left rfl]
  rw [hev] at h2
  exact ⟨d, h1, h2⟩

theorem digestRow_of_sha (spec : SHA (extendLog poolContinuation))
    (ext : JointExternalAgreement24) : digestRow := by
  obtain ⟨d, h1, h2⟩ := hashv_of_sha spec ext bindingParts
  have hlu : frozenTrace.lookup bindingKey = none :=
    frozenTrace_lookup_none_of_len (.inr (.inr bindingKey_length))
  have hne1 : bindingKey ≠ carrierKey := by
    intro h; have := congrArg List.length h
    rw [bindingKey_length, carrierKey_length] at this; omega
  have hne2 : bindingKey ≠ seedKey := by
    intro h; have := congrArg List.length h
    rw [bindingKey_length, seedKey_length] at this; omega
  have hev : extendLog poolContinuation (keyBytes bindingParts) = binding := by
    change extendLog poolContinuation bindingKey = _
    rw [extendLog, hlu, poolContinuation, ite_eq_right hne1, ite_eq_right hne2, ite_eq_left rfl]
  rw [hev] at h2
  unfold digestRow AspisV2Pool.pair_forest_w24.binding_24
  simp only [lift, bind_ok]
  change (do
    let d' ← AspisV2Pool.solana_sha256_hasher.hashv bindingParts
    AspisV2Pool.solana_hash.Hash.to_bytes d') = .ok binding
  rw [h1, bind_tc_ok, h2]

#print axioms frozenTrace_lookup_none_of_len
#print axioms carrierHash_of_sha
#print axioms seedHash_of_sha
#print axioms digestRow_of_sha
end V2.Compose.Step3.Capture
