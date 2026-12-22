import P9.Wire

noncomputable section
namespace V2.Refine.Pin3Wire
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! V2-PIN-5 native wire layer: `P5.Grammar.header` (`74` bytes, `...-fg5`) and
`P9.Wire.format` (`ASPIS5F5`) already match `AspisV2/Funs.lean` (`323ccaad`) directly,
so the historical PIN-3 header/magic relabellings (`swapHeader`, `swapMagic`,
`mapTrace`, `swapUser`) are identities. The module name and theorem signatures are
retained for compatibility with downstream `refine/`, `fwd8/`, `rev/`, and `iff/` modules. -/

def pin3MagicBytes : Bytes := "ASPIS5F5".toUTF8.data.toList

def pin3Header : Bytes := header

theorem pin3Header_length : pin3Header.length = 74 := by decide
theorem header_length : header.length = 74 := by decide
theorem pin3MagicBytes_length : pin3MagicBytes.length = 8 := by decide

def pin3Format (x : Bytes) : Prop := format x

def pin3ParseProof {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes)
    (stops : Stops) (pubBytes : Bytes) : Option Digest :=
  parseProof t b x claims stops pubBytes

/-- Under V2-PIN-5, `swapHeader` is the identity (no header relabelling). -/
def swapHeader (k : Bytes) : Bytes := k

theorem swapHeader_involutive (k : Bytes) : swapHeader (swapHeader k) = k := rfl

theorem swapHeader_injective : Function.Injective swapHeader := Function.injective_id

theorem swapHeader_of_len_ne {k : Bytes} (_h1 : k.length ≠ 2142) (_h2 : k.length ≠ 2139) :
    swapHeader k = k := rfl

theorem swapHeader_pin3Initial (pub root : Bytes) (_hp : pub.length = 2037) (_hr : root.length = 32) :
    swapHeader (pin3Header ++ pub ++ root) = header ++ pub ++ root := rfl

theorem swapHeader_pin2Initial (pub root : Bytes) (_hp : pub.length = 2037) (_hr : root.length = 32) :
    swapHeader (header ++ pub ++ root) = pin3Header ++ pub ++ root := rfl

/-- Under V2-PIN-5, `swapMagic` is the identity (proof magic is natively `ASPIS5F5`). -/
def swapMagic (x : Bytes) : Bytes := x

theorem swapMagic_length (x : Bytes) : (swapMagic x).length = x.length := rfl

theorem swapMagic_take6 (x : Bytes) : (swapMagic x).take 6 = x.take 6 := rfl

theorem swapMagic_drop_ge7 (x : Bytes) (o : ℕ) (_ho : 7 ≤ o) : (swapMagic x).drop o = x.drop o := rfl

theorem swapMagic_slice_ge7 (x : Bytes) (o n : ℕ) (_ho : 7 ≤ o) :
    slice (swapMagic x) o n = slice x o n := rfl

theorem swapMagic_get6 (x : Bytes) (_hx : x.length = 65372) :
    (swapMagic x)[6]? = x[6]? := rfl

theorem swapMagic_involutive (x : Bytes) : swapMagic (swapMagic x) = x := rfl

theorem pin3Format_iff_format_swapMagic (x : Bytes) :
    pin3Format x ↔ format (swapMagic x) := Iff.rfl

/-- Under V2-PIN-5, `mapTrace` is the identity (no trace key relabelling). -/
def mapTrace (t : Exchange.Trace) : Exchange.Trace := t

theorem mapTrace_involutive (t : Exchange.Trace) : mapTrace (mapTrace t) = t := rfl

theorem mapTrace_length (t : Exchange.Trace) : (mapTrace t).length = t.length := rfl

theorem mapTrace_lookup (t : Exchange.Trace) (k : Bytes) :
    (mapTrace t).lookup (swapHeader k) = t.lookup k := rfl

theorem mapTrace_lookup_fixed (t : Exchange.Trace) {k : Bytes} (_hk : swapHeader k = k) :
    (mapTrace t).lookup k = t.lookup k := rfl

theorem mapTrace_entry {Q : ℕ} (t : Exchange.Trace) (i : Fin Q) :
    entry (mapTrace t) i = (entry t i).map (fun p => (swapHeader p.1, p.2)) := by
  unfold mapTrace swapHeader
  cases entry t i <;> rfl

theorem mapTrace_input {Q : ℕ} (t : Exchange.Trace) (i : Fin Q) :
    input (mapTrace t) i = swapHeader (input t i) := rfl

theorem mapTrace_output {Q : ℕ} (t : Exchange.Trace) (i : Fin Q) :
    output (mapTrace t) i = output t i := rfl

theorem pieces_swapMagic (x claims : Bytes) (r size : ℕ) :
    Sequential.pieces (swapMagic x) claims r size = Sequential.pieces x claims r size := rfl

theorem frameBytes_swapMagic (x claims : Bytes) (r : ℕ) :
    frameBytes (swapMagic x) claims r = frameBytes x claims r := rfl

theorem step_mapTrace {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes)
    (stops : Stops) (state : Digest) (r : ℕ) :
    Sequential.step (mapTrace t) b (swapMagic x) claims stops state r =
      Sequential.step t b x claims stops state r := rfl

theorem pin3ParseProof_eq_parseProof {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes)
    (stops : Stops) (pubBytes : Bytes) :
    pin3ParseProof t b x claims stops pubBytes =
      parseProof (mapTrace t) b (swapMagic x) claims stops pubBytes := rfl

/-- Under V2-PIN-5, `swapUser` is the identity. -/
def swapUser (u : Exchange.User) : Exchange.User := u

theorem mapTrace_byteRun (u : Exchange.User) (n : ℕ) (t : Exchange.Trace) (y : Exchange.Words n) :
    mapTrace (Exchange.byteRun u n t y) = Exchange.byteRun (swapUser u) n (mapTrace t) y := rfl

#print axioms swapHeader_involutive
#print axioms swapMagic_involutive
#print axioms pin3Format_iff_format_swapMagic
#print axioms pin3ParseProof_eq_parseProof
#print axioms mapTrace_byteRun
end V2.Refine.Pin3Wire
