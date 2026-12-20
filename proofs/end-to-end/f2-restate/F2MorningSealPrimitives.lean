import F2MorningSealBytes

/-! The Rust sealing call order at the primitive boundary. Primitive
implementations and the law of the inputs are left explicit. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std AspisE2E.F2Night

inductive SealFailure where
  | randomness
  | nonCanonicalDigest
  | valueOutOfRange
  | assetIdOutOfRange
  | commitmentMismatch
  | encapsulation
  | aead

structure NoteSealInput where
  openingOwner : ExactBytes 32
  openingValue : U32
  openingAsset : U32
  openingSalt : ExactBytes 32
  pool : ExactBytes 32
  domain : ExactBytes 32
  leaf : U64
  commitment : ExactBytes 32

def NoteSealInput.plaintext (input : NoteSealInput) : ExactBytes 80 :=
  notePlaintextBytes input.openingOwner input.openingValue input.openingAsset input.openingSalt

def NoteSealInput.context (input : NoteSealInput) : ExactBytes 144 :=
  noteContextBytes input.pool input.domain input.leaf input.commitment

structure NoteSealPrimitives where
  recompute : ExactBytes 32 → U32 → U32 → ExactBytes 32 → Except SealFailure (ExactBytes 32)
  encapsulate : ExactBytes 1216 → ExactBytes 64 → Option (ExactBytes 32 × ExactBytes 1120)
  sha256 : List U8 → ExactBytes 32
  hkdfExtract : ExactBytes 32 → ExactBytes 32 → ExactBytes 32
  hkdfExpandOne : ExactBytes 32 → List U8 → U8
  hkdfExpand44 : ExactBytes 32 → List U8 → ExactBytes 44
  encrypt : ExactBytes 32 → ExactBytes 12 → List U8 → ExactBytes 80 →
    Option (ExactBytes 80 × ExactBytes 16)

def encryptNoteBody (p : NoteSealPrimitives) (prk : ExactBytes 32) (info aad : List U8)
    (plaintext : ExactBytes 80) : Option (ExactBytes 96) := do
  let okm := p.hkdfExpand44 prk info
  let key : ExactBytes 32 := ⟨okm.val.take 32, by simp [okm.property]⟩
  let nonce : ExactBytes 12 := ⟨okm.val.drop 32, by simp [okm.property]⟩
  let (ciphertext, tag) ← p.encrypt key nonce aad plaintext
  return ⟨ciphertext.val ++ tag.val, by simp [ciphertext.property, tag.property]⟩

def checkSealCommitment (p : NoteSealPrimitives) (input : NoteSealInput) : Except SealFailure Unit := do
  let computed ← p.recompute input.openingOwner input.openingValue input.openingAsset input.openingSalt
  if computed.val = input.commitment.val then return ()
  else throw .commitmentMismatch

def sealRecipientPrimitives (p : NoteSealPrimitives) (input : NoteSealInput)
    (recipient : ExactBytes 1216) (entropy : Option (ExactBytes 64)) :
    Except SealFailure RecipientCipher := do
  let some seed := entropy | throw .randomness
  checkSealCommitment p input
  let some (secret, kem) := p.encapsulate recipient seed | throw .encapsulation
  let prk := p.hkdfExtract (p.sha256 (recipientKdfSaltPreimage input.context kem)) secret
  let some body := encryptNoteBody p prk recipientAeadInfo (recipientAad input.context).val
    input.plaintext | throw .aead
  return recipientEnvelopeImage kem body

def sealChangePayload (p : NoteSealPrimitives) (input : NoteSealInput) (changeKey : ExactBytes 32)
    (entropy : Option (ExactBytes 24)) : Except SealFailure (U8 × ExactBytes 24 × ExactBytes 96) := do
  let some salt := entropy | throw .randomness
  checkSealCommitment p input
  let prk := p.hkdfExtract (p.sha256 (changeKdfSaltPreimage input.context salt)) changeKey
  let viewTag := p.hkdfExpandOne prk changeViewInfo
  let some body := encryptNoteBody p prk changeAeadInfo (changeAad input.context viewTag salt).val
    input.plaintext | throw .aead
  return (viewTag, salt, body)

def frameChangePayload : U8 × ExactBytes 24 × ExactBytes 96 → ChangeCipher
  | (tag, salt, body) => changeEnvelopeImage tag salt body

def sealChangePrimitives (p : NoteSealPrimitives) (input : NoteSealInput) (changeKey : ExactBytes 32)
    (entropy : Option (ExactBytes 24)) : Except SealFailure ChangeCipher :=
  (sealChangePayload p input changeKey entropy).map frameChangePayload

theorem sealChangePayload_success_entropy (p : NoteSealPrimitives) (input : NoteSealInput)
    (changeKey : ExactBytes 32) (entropy : Option (ExactBytes 24)) (tag : U8) (salt : ExactBytes 24)
    (body : ExactBytes 96)
    (h : sealChangePayload p input changeKey entropy = .ok (tag, salt, body)) :
    entropy = some salt := by
  cases entropy with
  | none => simp [sealChangePayload] at h
  | some drawn =>
    cases hCommit : checkSealCommitment p input with
    | error err =>
      simp only [sealChangePayload, hCommit] at h
      change Except.error err = Except.ok (tag, salt, body) at h
      contradiction
    | ok pass =>
      simp [sealChangePayload, hCommit] at h
      split at h
      · simp_all
      · contradiction

theorem frameChangePayload_visibleSalt (payload : U8 × ExactBytes 24 × ExactBytes 96) :
    ((frameChangePayload payload).val.drop 16).take 24 = payload.2.1.val := by
  rcases payload with ⟨tag, salt, body⟩
  exact changeEnvelopeImage_visibleSalt tag salt body

#print axioms sealRecipientPrimitives
#print axioms sealChangePrimitives
#print axioms sealChangePayload_success_entropy
#print axioms frameChangePayload_visibleSalt
end AspisE2E.F2Morning
