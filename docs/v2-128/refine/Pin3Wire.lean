import P9.Wire

noncomputable section
namespace V2.Refine.Pin3Wire
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def pin3MagicBytes : Bytes := "ASPIS5FG".toUTF8.data.toList

def pin3Header : Bytes :=
  "UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg".toUTF8.data.toList ++
    [0, 245, 7, 0, 0]

theorem pin3Header_length : pin3Header.length = 73 := by decide
theorem header_length : header.length = 70 := by decide
theorem pin3MagicBytes_length : pin3MagicBytes.length = 8 := by decide

def pin3Format (x : Bytes) : Prop :=
  x.length = 65372 ∧ x.take 16 = pin3MagicBytes ++ [2] ++ List.replicate 7 0 ∧
  ∀ i < 21, let o := 12952 + 928 * i
            wordsOK (slice x o 672) 672 ∧ wordsOK (slice x (o + 736) 160) 160

def pin3ParseProof {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes)
    (stops : Stops) (pubBytes : Bytes) : Option Digest := do
  guard (pubBytes.length = 2037 ∧ pin3Format x)
  let key := pin3Header ++ pubBytes ++ slice x 16 32
  guard (input t (b .copy 0).pos = key)
  let init ← t.lookup key
  rows.foldlM (Sequential.step t b x claims stops) init

/-- Involution on random-oracle query keys exchanging PIN-3 initial transcript keys
(`pin3Header ++ pub ++ root`, length 2142) with PIN-2 initial transcript keys
(`header ++ pub ++ root`, length 2139) and fixing every other byte string. -/
def swapHeader (k : Bytes) : Bytes :=
  if k.length = 2142 ∧ k.take 73 = pin3Header then header ++ k.drop 73
  else if k.length = 2139 ∧ k.take 70 = header then pin3Header ++ k.drop 70
  else k

theorem swapHeader_involutive (k : Bytes) : swapHeader (swapHeader k) = k := by
  by_cases h1 : k.length = 2142 ∧ k.take 73 = pin3Header
  · have hs : swapHeader k = header ++ k.drop 73 := by unfold swapHeader; rw [ite_eq_left h1]
    rw [hs]
    have hlen : (header ++ k.drop 73).length = 2139 := by
      rw [List.length_append, header_length, List.length_drop, h1.1]
    have htake : (header ++ k.drop 73).take 70 = header := by
      rw [← header_length, List.take_left]
    have hne : ¬ ((header ++ k.drop 73).length = 2142 ∧ (header ++ k.drop 73).take 73 = pin3Header) :=
      fun h => by omega
    unfold swapHeader
    rw [ite_eq_right hne, ite_eq_left ⟨hlen, htake⟩]
    rw [← header_length, List.drop_left, ← h1.2, List.take_append_drop]
  · by_cases h2 : k.length = 2139 ∧ k.take 70 = header
    · have hs : swapHeader k = pin3Header ++ k.drop 70 := by
        unfold swapHeader; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hs]
      have hlen : (pin3Header ++ k.drop 70).length = 2142 := by
        rw [List.length_append, pin3Header_length, List.length_drop, h2.1]
      have htake : (pin3Header ++ k.drop 70).take 73 = pin3Header := by
        rw [← pin3Header_length, List.take_left]
      unfold swapHeader
      rw [ite_eq_left ⟨hlen, htake⟩]
      rw [← pin3Header_length, List.drop_left, ← h2.2, List.take_append_drop]
    · have hs : swapHeader k = k := by unfold swapHeader; rw [ite_eq_right h1, ite_eq_right h2]
      rw [hs, hs]

theorem swapHeader_injective : Function.Injective swapHeader :=
  Function.LeftInverse.injective swapHeader_involutive

theorem swapHeader_of_len_ne {k : Bytes} (h1 : k.length ≠ 2142) (h2 : k.length ≠ 2139) :
    swapHeader k = k := by
  unfold swapHeader
  rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)]

theorem swapHeader_pin3Initial (pub root : Bytes) (hp : pub.length = 2037) (hr : root.length = 32) :
    swapHeader (pin3Header ++ pub ++ root) = header ++ pub ++ root := by
  have hlen : (pin3Header ++ pub ++ root).length = 2142 := by
    simp [pin3Header_length, hp, hr]
  have htake : (pin3Header ++ pub ++ root).take 73 = pin3Header := by
    rw [List.append_assoc, ← pin3Header_length, List.take_left]
  unfold swapHeader
  rw [ite_eq_left ⟨hlen, htake⟩, List.append_assoc, ← pin3Header_length, List.drop_left, ← List.append_assoc]

theorem swapHeader_pin2Initial (pub root : Bytes) (hp : pub.length = 2037) (hr : root.length = 32) :
    swapHeader (header ++ pub ++ root) = pin3Header ++ pub ++ root := by
  rw [← swapHeader_pin3Initial pub root hp hr, swapHeader_involutive]

private def swapByte6 (b : UInt8) : UInt8 :=
  if b = 70 then 66 else if b = 66 then 70 else b

private theorem swapByte6_involutive (b : UInt8) : swapByte6 (swapByte6 b) = b := by
  unfold swapByte6
  by_cases h70 : b = 70
  · subst h70; decide
  · by_cases h66 : b = 66
    · subst h66; decide
    · simp [h70, h66]

/-- Involution on 65,372-byte proof strings exchanging byte 6 between `'F'` (70) and `'B'` (66). -/
def swapMagic (x : Bytes) : Bytes :=
  if x.length = 65372 then
    x.take 6 ++ [swapByte6 (x[6]?.getD 0)] ++ x.drop 7
  else x

theorem swapMagic_length (x : Bytes) : (swapMagic x).length = x.length := by
  by_cases h : x.length = 65372
  · unfold swapMagic; rw [ite_eq_left h]; simp [List.length_take, List.length_drop, h]
  · unfold swapMagic; rw [ite_eq_right h]

theorem swapMagic_take6 (x : Bytes) : (swapMagic x).take 6 = x.take 6 := by
  by_cases h : x.length = 65372
  · unfold swapMagic; rw [ite_eq_left h]
    have h6 : (x.take 6).length = 6 := by rw [List.length_take]; omega
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_take]
    simp
  · unfold swapMagic; rw [ite_eq_right h]

theorem swapMagic_drop_ge7 (x : Bytes) (o : ℕ) (ho : 7 ≤ o) : (swapMagic x).drop o = x.drop o := by
  by_cases h : x.length = 65372
  · unfold swapMagic; rw [ite_eq_left h]
    have hlen : (x.take 6 ++ [swapByte6 (x[6]?.getD 0)]).length = 7 := by
      simp [List.length_take, h]
    rw [List.drop_append, hlen, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
    congr 1; omega
  · unfold swapMagic; rw [ite_eq_right h]

theorem swapMagic_slice_ge7 (x : Bytes) (o n : ℕ) (ho : 7 ≤ o) :
    slice (swapMagic x) o n = slice x o n := by
  unfold slice
  rw [swapMagic_drop_ge7 x o ho]

theorem swapMagic_get6 (x : Bytes) (hx : x.length = 65372) :
    (swapMagic x)[6]? = some (swapByte6 (x[6]?.getD 0)) := by
  unfold swapMagic
  rw [ite_eq_left hx]
  have h6 : (x.take 6).length = 6 := by rw [List.length_take]; omega
  rw [List.append_assoc, List.getElem?_append_right (by rw [h6])]
  simp [h6]

theorem swapMagic_involutive (x : Bytes) : swapMagic (swapMagic x) = x := by
  by_cases hx : x.length = 65372
  · have hlen : (swapMagic x).length = 65372 := by rw [swapMagic_length, hx]
    have h6 := swapMagic_get6 x hx
    have hlt6 : 6 < x.length := by omega
    have hget : x[6]? = some x[6] := List.getElem?_eq_getElem hlt6
    have step1 : swapMagic (swapMagic x) =
        (swapMagic x).take 6 ++ [swapByte6 ((swapMagic x)[6]?.getD 0)] ++ (swapMagic x).drop 7 := by
      conv_lhs => unfold swapMagic
      exact ite_eq_left hlen
    rw [step1, swapMagic_take6, swapMagic_drop_ge7 x 7 (by omega),
      h6, Option.getD_some, hget, Option.getD_some, swapByte6_involutive]
    have h7 : x.take 7 = x.take 6 ++ [x[6]] := List.take_succ_eq_append_getElem hlt6
    rw [← h7, List.take_append_drop]
  · have hs : swapMagic x = x := by unfold swapMagic; rw [ite_eq_right hx]
    rw [hs, hs]

private theorem split16 (y : Bytes) (hy : y.length = 65372) :
    y.take 16 = y.take 6 ++ [y[6]'(by omega)] ++ (y.drop 7).take 9 := by
  have h1 : y.take 16 = y.take 7 ++ (y.drop 7).take 9 := by
    have h := (List.take_append_drop 7 (y.take 16)).symm
    rw [List.take_take, List.drop_take] at h
    simpa using h
  rw [h1, List.take_succ_eq_append_getElem (by omega)]

theorem pin3Format_iff_format_swapMagic (x : Bytes) :
    pin3Format x ↔ format (swapMagic x) := by
  have hopen : ∀ o n, 7 ≤ o → wordsOK (slice (swapMagic x) o n) n = wordsOK (slice x o n) n := by
    intro o n ho; rw [swapMagic_slice_ge7 x o n ho]
  have hhead : x.length = 65372 →
      (x.take 16 = pin3MagicBytes ++ [2] ++ List.replicate 7 0 ↔
       (swapMagic x).take 16 = "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) := by
    intro hx
    have hlen : (swapMagic x).length = 65372 := by rw [swapMagic_length, hx]
    have hfg : pin3MagicBytes ++ [2] ++ List.replicate 7 0 =
        ([65, 83, 80, 73, 83, 53] : Bytes) ++ [70] ++ ([71, 2, 0, 0, 0, 0, 0, 0, 0] : Bytes) := by decide
    have hbg : "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 =
        ([65, 83, 80, 73, 83, 53] : Bytes) ++ [66] ++ ([71, 2, 0, 0, 0, 0, 0, 0, 0] : Bytes) := by decide
    have h1 := split16 x hx
    have h2 := split16 (swapMagic x) hlen
    rw [swapMagic_take6, swapMagic_drop_ge7 x 7 (by omega)] at h2
    have hg6 : (swapMagic x)[6]'(by omega) = swapByte6 (x[6]'(by omega)) := by
      have hget := swapMagic_get6 x hx
      rw [List.getElem?_eq_getElem (by omega)] at hget
      have hx6 : x[6]? = some (x[6]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [hx6, Option.getD_some] at hget
      exact Option.some.inj hget
    have hlen6 : (x.take 6).length = 6 := by rw [List.length_take]; omega
    constructor
    · intro h
      rw [h1, hfg] at h
      have ht6 : x.take 6 = [65, 83, 80, 73, 83, 53] := by
        have h' := congrArg (List.take 6) h
        simp only [List.append_assoc, List.take_append_of_le_length (by rw [hlen6]),
          List.take_take, min_self] at h'
        simpa [hlen6] using h'
      have hb6 : x[6]'(by omega) = 70 := by
        have h' := congrArg (fun l => l[6]?) h
        simp only [List.append_assoc, List.getElem?_append_right (by rw [hlen6]), hlen6, Nat.sub_self] at h'
        exact Option.some.inj (by simpa using h')
      have hd7 : (x.drop 7).take 9 = [71, 2, 0, 0, 0, 0, 0, 0, 0] := by
        have h' := congrArg (List.drop 7) h
        have h7len : (x.take 6 ++ [x[6]'(by omega)]).length = 7 := by rw [List.length_append, hlen6]; rfl
        rw [List.drop_append, List.drop_of_length_le (by rw [h7len]), h7len, List.nil_append,
          Nat.sub_self, List.drop_zero] at h'
        simpa using h'
      rw [h2, hbg, ht6, hd7, hg6, hb6]
      rfl
    · intro h
      rw [h2, hbg] at h
      have ht6 : x.take 6 = [65, 83, 80, 73, 83, 53] := by
        have h' := congrArg (List.take 6) h
        simp only [List.append_assoc, List.take_append_of_le_length (by rw [hlen6]),
          List.take_take, min_self] at h'
        simpa [hlen6] using h'
      have hb6' : (swapMagic x)[6]'(by omega) = 66 := by
        have h' := congrArg (fun l => l[6]?) h
        simp only [List.append_assoc, List.getElem?_append_right (by rw [hlen6]), hlen6, Nat.sub_self] at h'
        exact Option.some.inj (by simpa using h')
      have hb6 : x[6]'(by omega) = 70 := by
        have := congrArg swapByte6 (hg6.symm.trans hb6')
        rw [swapByte6_involutive] at this
        exact this
      have hd7 : (x.drop 7).take 9 = [71, 2, 0, 0, 0, 0, 0, 0, 0] := by
        have h' := congrArg (List.drop 7) h
        have h7len : (x.take 6 ++ [(swapMagic x)[6]'(by omega)]).length = 7 := by rw [List.length_append, hlen6]; rfl
        rw [List.drop_append, List.drop_of_length_le (by rw [h7len]), h7len, List.nil_append,
          Nat.sub_self, List.drop_zero] at h'
        simpa using h'
      rw [h1, hfg, ht6, hd7, hb6]
  unfold pin3Format format
  rw [swapMagic_length]
  constructor
  · rintro ⟨hx, hh, ho⟩
    refine ⟨hx, (hhead hx).mp hh, fun i hi => ?_⟩
    change wordsOK (slice (swapMagic x) (12952 + 928 * i) 672) 672 ∧
      wordsOK (slice (swapMagic x) (12952 + 928 * i + 736) 160) 160
    rw [hopen (12952 + 928 * i) 672 (by omega), hopen (12952 + 928 * i + 736) 160 (by omega)]
    exact ho i hi
  · rintro ⟨hx, hh, ho⟩
    refine ⟨hx, (hhead hx).mpr hh, fun i hi => ?_⟩
    change wordsOK (slice x (12952 + 928 * i) 672) 672 ∧
      wordsOK (slice x (12952 + 928 * i + 736) 160) 160
    rw [← hopen (12952 + 928 * i) 672 (by omega), ← hopen (12952 + 928 * i + 736) 160 (by omega)]
    exact ho i hi

/-- Trace relabelling applying `swapHeader` to every query key. -/
def mapTrace (t : Exchange.Trace) : Exchange.Trace :=
  t.map fun p => (swapHeader p.1, p.2)

theorem mapTrace_involutive (t : Exchange.Trace) : mapTrace (mapTrace t) = t := by
  induction t with
  | nil => rfl
  | cons p tl ih =>
    simp only [mapTrace, List.map_cons, swapHeader_involutive, Prod.mk.eta]
    exact congrArg (p :: ·) ih

theorem mapTrace_length (t : Exchange.Trace) : (mapTrace t).length = t.length :=
  List.length_map _

theorem mapTrace_lookup (t : Exchange.Trace) (k : Bytes) :
    (mapTrace t).lookup (swapHeader k) = t.lookup k := by
  induction t with
  | nil => rfl
  | cons p tl ih =>
    simp only [mapTrace, List.map_cons, List.lookup]
    have hbeq : (swapHeader k == swapHeader p.1) = (k == p.1) := by
      by_cases h : k = p.1
      · simp [h]
      · have hne : swapHeader k ≠ swapHeader p.1 := fun heq => h (swapHeader_injective heq)
        simp [h, hne]
    rw [hbeq]
    cases (k == p.1)
    · exact ih
    · rfl

theorem mapTrace_lookup_fixed (t : Exchange.Trace) {k : Bytes} (hk : swapHeader k = k) :
    (mapTrace t).lookup k = t.lookup k := by
  simpa [hk] using mapTrace_lookup t k

theorem mapTrace_entry {Q : ℕ} (t : Exchange.Trace) (i : Fin Q) :
    entry (mapTrace t) i = (entry t i).map (fun p => (swapHeader p.1, p.2)) := by
  unfold entry mapTrace
  rw [← List.map_drop, List.head?_map]

theorem mapTrace_input {Q : ℕ} (t : Exchange.Trace) (i : Fin Q) :
    input (mapTrace t) i = swapHeader (input t i) := by
  unfold input
  rw [mapTrace_entry]
  cases entry t i with
  | none =>
    change ([] : Bytes) = swapHeader []
    exact (swapHeader_of_len_ne (by decide) (by decide)).symm
  | some p => rfl

theorem mapTrace_output {Q : ℕ} (t : Exchange.Trace) (i : Fin Q) :
    output (mapTrace t) i = output t i := by
  unfold output
  rw [mapTrace_entry]
  cases entry t i <;> rfl

theorem pieces_swapMagic (x claims : Bytes) (r size : ℕ) :
    Sequential.pieces (swapMagic x) claims r size = Sequential.pieces x claims r size := by
  unfold Sequential.pieces
  by_cases h1 : r ≤ 27
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact swapMagic_slice_ge7 x _ _ (by unfold recordOffset; omega)
  · rw [ite_eq_right h1, ite_eq_right h1]
    split
    · exact swapMagic_slice_ge7 x _ _ (by omega)
    · exact swapMagic_slice_ge7 x _ _ (by omega)
    · exact swapMagic_slice_ge7 x _ _ (by omega)
    · exact swapMagic_slice_ge7 x _ _ (by omega)
    · exact swapMagic_slice_ge7 x _ _ (by omega)
    · rfl
    · split_ifs
      · exact swapMagic_slice_ge7 x _ _ (by omega)
      · rfl

theorem frameBytes_swapMagic (x claims : Bytes) (r : ℕ) :
    frameBytes (swapMagic x) claims r = frameBytes x claims r := by
  unfold frameBytes
  cases shape r with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some, pieces_swapMagic,
      swapMagic_slice_ge7 x (recordOffset r) 5 (by unfold recordOffset; omega)]

private theorem shape_len_ne {r : ℕ} {tag : Bytes} {n : ℕ} (hs : shape r = some (tag, n)) :
    32 + (2 + tag.length + 4 + n) ≠ 2142 ∧ 32 + (2 + tag.length + 4 + n) ≠ 2139 := by
  unfold shape at hs
  split_ifs at hs
  · injection hs with hp; injection hp with ht hn; subst ht hn; decide
  · injection hs with hp; injection hp with ht hn; subst ht hn; decide
  · injection hs with hp; injection hp with ht hn; subst ht hn; decide
  · injection hs with hp; injection hp with ht hn; subst ht hn; decide
  · injection hs with hp; injection hp with ht hn; subst ht hn; decide
  · injection hs with hp; injection hp with ht hn; subst ht hn; decide
  · split at hs
    · injection hs with hp; injection hp with ht hn; subst ht hn; decide
    · injection hs with hp; injection hp with ht hn; subst ht hn; decide
    · injection hs with hp; injection hp with ht hn; subst ht hn; decide
    · injection hs with hp; injection hp with ht hn; subst ht hn; decide
    · injection hs with hp; injection hp with ht hn; subst ht hn; decide
    · injection hs with hp; injection hp with ht hn; subst ht hn; decide
    · injection hs with hp; injection hp with ht hn; subst ht hn; decide
    · simp at hs

private theorem frameBytes_len_ne {x claims : Bytes} {r : ℕ} {f : Bytes}
    (hf : frameBytes x claims r = some f) :
    (32 + f.length) ≠ 2142 ∧ (32 + f.length) ≠ 2139 := by
  unfold frameBytes at hf
  cases hs : shape r with
  | none => simp [hs] at hf
  | some p =>
    obtain ⟨tag, n⟩ := p
    simp only [hs, Option.bind_eq_bind, Option.bind_some] at hf
    by_cases hcond : (r ≤ 27 → slice x (recordOffset r) 5 = tag ++ le32 n) ∧
        (Sequential.pieces x claims r n).length = n ∧
        (r ≠ 4 → if r = 33 then wordsOK ((Sequential.pieces x claims r n).drop 32) 240
                  else wordsOK (Sequential.pieces x claims r n) n)
    · rw [ite_eq_left hcond] at hf
      injection hf with hfeq
      have hlen : f.length = 2 + tag.length + 4 + n := by
        rw [← hfeq]; simp [le32, hcond.2.1]; omega
      rw [hlen]
      exact shape_len_ne hs
    · rw [ite_eq_right hcond] at hf
      simp at hf

private theorem octets_len (d : Digest) : (octets d).length = 32 := List.length_ofFn

private theorem presentHash_mapTrace (t : Exchange.Trace) (d : Digest) (suf : Bytes)
    (hs : suf.length ≤ 4) :
    presentHash (mapTrace t) d suf = presentHash t d suf := by
  unfold presentHash
  rw [mapTrace_lookup_fixed t (swapHeader_of_len_ne (by rw [List.length_append, octets_len]; omega)
    (by rw [List.length_append, octets_len]; omega))]

private theorem advance_mapTrace (t : Exchange.Trace) (d : Digest) (suf : Bytes)
    (hs : suf.length ≤ 4) :
    advance (mapTrace t) d suf = advance t d suf := by
  unfold advance
  rw [mapTrace_lookup_fixed t (swapHeader_of_len_ne (by rw [List.length_append, octets_len]; omega)
    (by rw [List.length_append, octets_len]; omega))]

private theorem scanBlocks_mapTrace (t : Exchange.Trace) (n : ℕ) (d : Digest) :
    scanBlocks (mapTrace t) n d = scanBlocks t n d := by
  induction n generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [scanBlocks, presentHash_mapTrace t d [1] (by decide),
      advance_mapTrace t d [2] (by decide)]
    cases presentHash t d [1] <;> simp
    cases advance t d [2] <;> simp [ih]

private theorem guard_bind_congr {P Q : Prop} [Decidable P] [Decidable Q]
    {α : Type} {f g : Option α} (hpq : P ↔ Q) (hfg : f = g) :
    (do guard P; f) = (do guard Q; g) := by
  unfold guard
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hpq.mp h)]; simp [hfg]
  · rw [ite_eq_right h, ite_eq_right (mt hpq.mpr h)]; rfl

private theorem squeezeRow_mapTrace (t : Exchange.Trace) (stops : Stops) (r : ℕ) (d : Digest) :
    squeezeRow (mapTrace t) stops r d = squeezeRow t stops r d := by
  unfold squeezeRow
  split_ifs with h1 h2 h3 h4
  · exact scanBlocks_mapTrace t _ d
  · have hp : (∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
        presentHash (mapTrace t) d [1, i.val.toUInt8, n.toUInt8] = true) ↔
        (∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
        presentHash t d [1, i.val.toUInt8, n.toUInt8] = true) := by
      constructor <;> intro h i n hn
      · rw [← presentHash_mapTrace t d _ (by simp)]; exact h i n hn
      · rw [presentHash_mapTrace t d _ (by simp)]; exact h i n hn
    have ha : advance (mapTrace t) d (2 :: List.ofFn (fun i : Fin 3 => (stops.outside i).val.toUInt8)) =
        advance t d (2 :: List.ofFn (fun i : Fin 3 => (stops.outside i).val.toUInt8)) :=
      advance_mapTrace t d _ (by simp)
    have hr : ∀ nxt, (mapTrace t).lookup (reseed ++ octets nxt) = t.lookup (reseed ++ octets nxt) := fun nxt =>
      mapTrace_lookup_fixed t (swapHeader_of_len_ne
        (by rw [List.length_append, octets_len, show reseed.length = 34 by decide]; omega)
        (by rw [List.length_append, octets_len, show reseed.length = 34 by decide]; omega))
    exact guard_bind_congr hp (by simp only [Bind.bind, Option.bind_eq_bind, ha, hr])
  · have h30 : (∀ i : Fin 29, ∀ j : Fin 2,
        presentHash (mapTrace t) d [1, (i.val + 1).toUInt8, j.val.toUInt8] = true) ↔
        (∀ i : Fin 29, ∀ j : Fin 2,
        presentHash t d [1, (i.val + 1).toUInt8, j.val.toUInt8] = true) := by
      constructor <;> intro h i j
      · rw [← presentHash_mapTrace t d _ (by simp)]; exact h i j
      · rw [presentHash_mapTrace t d _ (by simp)]; exact h i j
    exact guard_bind_congr h30 (advance_mapTrace t d _ (by simp))
  · have h32 : (∀ j : Fin 2,
        presentHash (mapTrace t) d [1, j.val.toUInt8] = true) ↔
        (∀ j : Fin 2,
        presentHash t d [1, j.val.toUInt8] = true) := by
      constructor <;> intro h j
      · rw [← presentHash_mapTrace t d _ (by simp)]; exact h j
      · rw [presentHash_mapTrace t d _ (by simp)]; exact h j
    exact guard_bind_congr h32 (advance_mapTrace t d _ (by simp))
  · have h1s : (presentHash (mapTrace t) d [1] = true) ↔ (presentHash t d [1] = true) := by
      rw [presentHash_mapTrace t d _ (by simp)]
    exact guard_bind_congr h1s (advance_mapTrace t d _ (by simp))

theorem step_mapTrace {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes)
    (stops : Stops) (state : Digest) (r : ℕ) :
    Sequential.step (mapTrace t) b (swapMagic x) claims stops state r =
      Sequential.step t b x claims stops state r := by
  unfold Sequential.step
  rw [frameBytes_swapMagic]
  cases hf : frameBytes x claims r with
  | none => rfl
  | some f =>
    obtain ⟨hne1, hne2⟩ := frameBytes_len_ne hf
    have hfix : swapHeader (octets state ++ f) = octets state ++ f :=
      swapHeader_of_len_ne (by rw [List.length_append, octets_len]; exact hne1)
        (by rw [List.length_append, octets_len]; exact hne2)
    have hinp : (input (mapTrace t) (b (stageOf r).1 (stageOf r).2).pos = octets state ++ f) ↔
        (input t (b (stageOf r).1 (stageOf r).2).pos = octets state ++ f) := by
      rw [mapTrace_input]
      constructor
      · intro h; exact swapHeader_injective (h.trans hfix.symm)
      · intro h; exact (congrArg swapHeader h).trans hfix
    have hlk : (mapTrace t).lookup (octets state ++ f) = t.lookup (octets state ++ f) :=
      mapTrace_lookup_fixed t hfix
    simp only [Bind.bind, Option.bind_eq_bind, Option.bind_some, guard, hinp, hlk]
    split_ifs
    · cases t.lookup (octets state ++ f) with
      | none => rfl
      | some v => exact squeezeRow_mapTrace t stops r v
    · rfl

private theorem fold_step_mapTrace {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes)
    (stops : Stops) (rs : List ℕ) (st : Digest) :
    rs.foldlM (Sequential.step t b x claims stops) st =
    rs.foldlM (Sequential.step (mapTrace t) b (swapMagic x) claims stops) st := by
  induction rs generalizing st with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.foldlM_cons, step_mapTrace]
    cases Sequential.step t b x claims stops st r with
    | none => rfl
    | some nxt => exact ih nxt

theorem pin3ParseProof_eq_parseProof {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes)
    (stops : Stops) (pubBytes : Bytes) :
    pin3ParseProof t b x claims stops pubBytes =
      parseProof (mapTrace t) b (swapMagic x) claims stops pubBytes := by
  unfold pin3ParseProof parseProof
  simp only [Bind.bind, Option.bind_eq_bind, guard, pin3Format_iff_format_swapMagic]
  by_cases hfmt : pubBytes.length = 2037 ∧ format (swapMagic x)
  · rw [ite_eq_left hfmt]
    simp only [Pure.pure, Option.pure_def, Option.bind_some]
    have hroot : (slice x 16 32).length = 32 := by
      have hx := hfmt.2.1; rw [swapMagic_length] at hx
      simp [slice, hx]
    have hsw : swapHeader (pin3Header ++ pubBytes ++ slice x 16 32) =
        header ++ pubBytes ++ slice (swapMagic x) 16 32 := by
      rw [swapMagic_slice_ge7 x 16 32 (by decide)]
      exact swapHeader_pin3Initial pubBytes (slice x 16 32) hfmt.1 hroot
    have hinp : (input t (b .copy 0).pos = pin3Header ++ pubBytes ++ slice x 16 32) ↔
        (input (mapTrace t) (b .copy 0).pos = header ++ pubBytes ++ slice (swapMagic x) 16 32) := by
      rw [mapTrace_input, ← hsw]
      exact ⟨fun h => congrArg swapHeader h, fun h => swapHeader_injective h⟩
    have hlk : t.lookup (pin3Header ++ pubBytes ++ slice x 16 32) =
        (mapTrace t).lookup (header ++ pubBytes ++ slice (swapMagic x) 16 32) := by
      rw [← hsw, mapTrace_lookup]
    by_cases hi : input (mapTrace t) (b .copy 0).pos = header ++ pubBytes ++ slice (swapMagic x) 16 32
    · rw [ite_eq_left (hinp.mpr hi), ite_eq_left hi, hlk]
      simp only [Option.bind_some]
      cases (mapTrace t).lookup (header ++ pubBytes ++ slice (swapMagic x) 16 32) with
      | none => simp only [Option.bind_none]
      | some init =>
        simp only [Option.bind_some]
        exact fold_step_mapTrace t b x claims stops rows init
    · rw [ite_eq_right (fun h => hi (hinp.mp h)), ite_eq_right hi]
      simp only [Alternative.failure, Option.bind_none]
  · rw [ite_eq_right hfmt]
    simp only [Alternative.failure, Option.bind_none]

/-- Random-oracle user relabelling commuting with `mapTrace` on `byteRun`. -/
def swapUser (u : Exchange.User) : Exchange.User :=
  fun n t => swapHeader (u n (mapTrace t))

theorem mapTrace_byteRun (u : Exchange.User) : ∀ (n : ℕ) (t : Exchange.Trace) (y : Exchange.Words n),
    mapTrace (Exchange.byteRun u n t y) = Exchange.byteRun (swapUser u) n (mapTrace t) y
  | 0, _, _ => rfl
  | n + 1, t, y => by
    simp only [Exchange.byteRun, swapUser, mapTrace_involutive, mapTrace_lookup]
    exact mapTrace_byteRun u n ((u n t, (t.lookup (u n t)).getD (y 0)) :: t) (Fin.tail y)

#print axioms swapHeader_involutive
#print axioms swapMagic_involutive
#print axioms pin3Format_iff_format_swapMagic
#print axioms pin3ParseProof_eq_parseProof
#print axioms mapTrace_byteRun
end V2.Refine.Pin3Wire
