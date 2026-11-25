/- Authored extension interface reused from the reference recorded in VALUE-REFERENCE.json.
Only the import and namespace change; the retained emission is never edited. -/
import SourcePortField
namespace PVSourcePort.Extension
open Aeneas Aeneas.Std Result ProverAspis
abbrev C := aspis_core.field.CM31
abbrev Q := aspis_core.field.QM31
abbrev K := M31.K
/-- Coordinates in K[i]/(i²+1); multiplication is cmul, not the product-ring multiplication. -/
abbrev CK := K × K
/-- Coordinates in CK[j]/(j²-(2+i)); multiplication is qmul. -/
abbrev QK := CK × CK
def canonicalC (a : C) : Prop := M31.Canonical a.a ∧ M31.Canonical a.b
def canonicalQ (a : Q) : Prop := canonicalC a.c0 ∧ canonicalC a.c1
def decodeC (a : C) : CK := (M31.decode a.a, M31.decode a.b)
def decodeQ (a : Q) : QK := (decodeC a.c0, decodeC a.c1)
def cmul (a b : CK) : CK := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)
def qmul (a b : QK) : QK :=
  (cmul a.1 b.1 + cmul (2, 1) (cmul a.2 b.2), cmul a.1 b.2 + cmul a.2 b.1)
@[step] theorem cadd_spec (PlatformWord64 : System.Platform.numBits = 64)
    (a b : C) (ha : canonicalC a) (hb : canonicalC b) :
    aspis_core.field.CM31.add a b ⦃ z => canonicalC z ∧ decodeC z = decodeC a + decodeC b ⦄ := by
  unfold aspis_core.field.CM31.add
  progress with M31.add_spec PlatformWord64 a.a b.a ha.1 hb.1 as ⟨x, hx, ex⟩
  progress with M31.add_spec PlatformWord64 a.b b.b ha.2 hb.2 as ⟨y, hy, ey⟩
  exact ⟨⟨hx, hy⟩, Prod.ext ex ey⟩
@[step] theorem csub_spec (PlatformWord64 : System.Platform.numBits = 64)
    (a b : C) (ha : canonicalC a) (hb : canonicalC b) :
    aspis_core.field.CM31.sub a b ⦃ z => canonicalC z ∧ decodeC z = decodeC a - decodeC b ⦄ := by
  unfold aspis_core.field.CM31.sub
  progress with M31.sub_spec PlatformWord64 a.a b.a ha.1 hb.1 as ⟨x, hx, ex⟩
  progress with M31.sub_spec PlatformWord64 a.b b.b ha.2 hb.2 as ⟨y, hy, ey⟩
  exact ⟨⟨hx, hy⟩, Prod.ext ex ey⟩
@[step] theorem cneg_spec (a : C) (ha : canonicalC a) :
    aspis_core.field.CM31.neg a ⦃ z => canonicalC z ∧ decodeC z = -decodeC a ⦄ := by
  unfold aspis_core.field.CM31.neg
  progress with M31.neg_spec a.a ha.1 as ⟨x, hx, ex⟩
  progress with M31.neg_spec a.b ha.2 as ⟨y, hy, ey⟩
  exact ⟨⟨hx, hy⟩, Prod.ext ex ey⟩
@[step] theorem qadd_spec (PlatformWord64 : System.Platform.numBits = 64)
    (a b : Q) (ha : canonicalQ a) (hb : canonicalQ b) :
    aspis_core.field.QM31.add a b ⦃ z => canonicalQ z ∧ decodeQ z = decodeQ a + decodeQ b ⦄ := by
  unfold aspis_core.field.QM31.add
  progress with cadd_spec PlatformWord64 a.c0 b.c0 ha.1 hb.1 as ⟨x, hx, ex⟩
  progress with cadd_spec PlatformWord64 a.c1 b.c1 ha.2 hb.2 as ⟨y, hy, ey⟩
  exact ⟨⟨hx, hy⟩, Prod.ext ex ey⟩
@[step] theorem qsub_spec (PlatformWord64 : System.Platform.numBits = 64)
    (a b : Q) (ha : canonicalQ a) (hb : canonicalQ b) :
    aspis_core.field.QM31.sub a b ⦃ z => canonicalQ z ∧ decodeQ z = decodeQ a - decodeQ b ⦄ := by
  unfold aspis_core.field.QM31.sub
  progress with csub_spec PlatformWord64 a.c0 b.c0 ha.1 hb.1 as ⟨x, hx, ex⟩
  progress with csub_spec PlatformWord64 a.c1 b.c1 ha.2 hb.2 as ⟨y, hy, ey⟩
  exact ⟨⟨hx, hy⟩, Prod.ext ex ey⟩
@[step] theorem qneg_spec (a : Q) (ha : canonicalQ a) :
    aspis_core.field.QM31.neg a ⦃ z => canonicalQ z ∧ decodeQ z = -decodeQ a ⦄ := by
  unfold aspis_core.field.QM31.neg
  progress with cneg_spec a.c0 ha.1 as ⟨x, hx, ex⟩
  progress with cneg_spec a.c1 ha.2 as ⟨y, hy, ey⟩
  exact ⟨⟨hx, hy⟩, Prod.ext ex ey⟩
#print axioms cadd_spec
#print axioms csub_spec
#print axioms cneg_spec
#print axioms qadd_spec
#print axioms qsub_spec
#print axioms qneg_spec
end PVSourcePort.Extension
