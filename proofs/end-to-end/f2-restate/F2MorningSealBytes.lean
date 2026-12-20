import F2MorningEnvelopeImage

/-! Byte-level inputs for the successful envelope paths in
`crates/aspis-pq-notes/src/envelope.rs`. -/
set_option autoImplicit false
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std AspisE2E.F2Night

def poolFormatBindingBytes : List U8 :=
  [65#u8, 83#u8, 80#u8, 80#u8, 79#u8, 79#u8, 76#u8, 49#u8] ++
    [2#u8, 2#u8, 1#u8, 3#u8, 1#u8, 20#u8, 8#u8, 1#u8, 1#u8, 2#u8,
     2#u8, 1#u8, 1#u8] ++ List.replicate 11 0#u8

def notePlaintextBytes (owner : ExactBytes 32) (value asset : U32) (salt : ExactBytes 32) :
    ExactBytes 80 :=
  ⟨[65#u8, 83#u8, 80#u8, 78#u8, 1#u8, 1#u8, 0#u8, 0#u8] ++
    owner.val ++ (core.num.U32.to_le_bytes value).val ++ (core.num.U32.to_le_bytes asset).val ++
    salt.val, by simp [owner.property, salt.property, (core.num.U32.to_le_bytes value).property,
      (core.num.U32.to_le_bytes asset).property]⟩

def noteContextBytes (pool domain : ExactBytes 32) (leaf : U64) (commitment : ExactBytes 32) :
    ExactBytes 144 :=
  ⟨[65#u8, 83#u8, 78#u8, 67#u8, 1#u8, 1#u8, 0#u8, 0#u8] ++ poolFormatBindingBytes ++
    pool.val ++ domain.val ++ (core.num.U64.to_le_bytes leaf).val ++ commitment.val,
    by simp [poolFormatBindingBytes, pool.property, domain.property, commitment.property,
      (core.num.U64.to_le_bytes leaf).property]⟩

def recipientKdfSaltDomain : List U8 :=
  [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 58#u8, 112#u8, 113#u8, 45#u8, 110#u8,
   111#u8, 116#u8, 101#u8, 115#u8, 58#u8, 118#u8, 50#u8, 58#u8, 114#u8, 101#u8,
   99#u8, 105#u8, 112#u8, 105#u8, 101#u8, 110#u8, 116#u8, 45#u8, 107#u8, 100#u8,
   102#u8, 45#u8, 115#u8, 97#u8, 108#u8, 116#u8]

def recipientAeadInfo : List U8 :=
  [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 58#u8, 112#u8, 113#u8, 45#u8, 110#u8,
   111#u8, 116#u8, 101#u8, 115#u8, 58#u8, 118#u8, 50#u8, 58#u8, 114#u8, 101#u8,
   99#u8, 105#u8, 112#u8, 105#u8, 101#u8, 110#u8, 116#u8, 58#u8, 97#u8, 101#u8,
   97#u8, 100#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 110#u8, 111#u8, 110#u8,
   99#u8, 101#u8]

def changeKdfSaltDomain : List U8 :=
  [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 58#u8, 112#u8, 113#u8, 45#u8, 110#u8,
   111#u8, 116#u8, 101#u8, 115#u8, 58#u8, 118#u8, 50#u8, 58#u8, 99#u8, 104#u8,
   97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 100#u8, 102#u8, 45#u8, 115#u8,
   97#u8, 108#u8, 116#u8]

def changeViewInfo : List U8 :=
  [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 58#u8, 112#u8, 113#u8, 45#u8, 110#u8,
   111#u8, 116#u8, 101#u8, 115#u8, 58#u8, 118#u8, 50#u8, 58#u8, 99#u8, 104#u8,
   97#u8, 110#u8, 103#u8, 101#u8, 58#u8, 118#u8, 105#u8, 101#u8, 119#u8, 45#u8,
   116#u8, 97#u8, 103#u8]

def changeAeadInfo : List U8 :=
  [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 58#u8, 112#u8, 113#u8, 45#u8, 110#u8,
   111#u8, 116#u8, 101#u8, 115#u8, 58#u8, 118#u8, 50#u8, 58#u8, 99#u8, 104#u8,
   97#u8, 110#u8, 103#u8, 101#u8, 58#u8, 97#u8, 101#u8, 97#u8, 100#u8, 45#u8,
   107#u8, 101#u8, 121#u8, 45#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8]

def recipientKdfSaltPreimage (ctx : ExactBytes 144) (kem : ExactBytes 1120) : List U8 :=
  recipientKdfSaltDomain ++ envelopePrefix 1#u8 100#u8 122#u8 ++ ctx.val ++ kem.val

def changeKdfSaltPreimage (ctx : ExactBytes 144) (salt : ExactBytes 24) : List U8 :=
  changeKdfSaltDomain ++ envelopePrefix 2#u8 0#u8 0#u8 ++ ctx.val ++ salt.val

def recipientAad (ctx : ExactBytes 144) : ExactBytes 160 :=
  ⟨envelopePrefix 1#u8 100#u8 122#u8 ++ [0#u8] ++ ctx.val,
    by simp [envelopePrefix, ctx.property]⟩

def changeAad (ctx : ExactBytes 144) (tag : U8) (salt : ExactBytes 24) : ExactBytes 184 :=
  ⟨envelopePrefix 2#u8 0#u8 0#u8 ++ [tag] ++ salt.val ++ ctx.val,
    by simp [envelopePrefix, salt.property, ctx.property]⟩

theorem changeEnvelopeImage_visibleSalt (tag : U8) (salt : ExactBytes 24)
    (body : ExactBytes 96) :
    ((changeEnvelopeImage tag salt body).val.drop 16).take 24 = salt.val := by
  have h : (envelopePrefix 2#u8 0#u8 0#u8 ++ [tag]).length = 16 := rfl
  change (((envelopePrefix 2#u8 0#u8 0#u8 ++ [tag]) ++ (salt.val ++ body.val)).drop 16).take 24 = _
  rw [← h, List.drop_left, List.take_left' salt.property]

#print axioms notePlaintextBytes
#print axioms noteContextBytes
#print axioms recipientAad
#print axioms changeAad
#print axioms changeEnvelopeImage_visibleSalt
end AspisE2E.F2Morning
