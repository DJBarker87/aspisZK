import Cost3.ByteTrace
import Cost3.Decode
import P9.Binding

/-!
# Functional metered transcript replay and digest extraction inside `CostM` (`Cost3/ByteReplay.lean`)

Closes the replay and digest-extraction half of Scope Limit 3 of `REFEREE-XCOST2.md`: instead of
running placeholder checks in `replayTranscriptM` and reading `roots`, `affineDigs`, `fold0Digs`,
and `fold1Digs` outside `CostM`, this module executes the transcript replay of
`Exchange.Strict.Sequential.parseProof` functionally inside `CostM` against the forward
byte-keyed trie `idx.fwd` built by `indexByteTraceM z`.

Every format check (`pubBytes.length = 2037`, `x.length = 65,372`, 16-byte magic header, all
`4,368` opening M31 canonicality checks, all `41` frame headers and M31 payloads) and every
`ByteTrie.lookupM` call feeds the return value (`none` on any failure).
-/

namespace V2.Cost3

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Part 1: Lightweight Boolean fold (avoids `Fin.decidableForallFin` kernel blowup) -/

/-- Recursive Boolean conjunction over `Fin n`. -/
def allTrue : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, f => f 0 && allTrue (fun i => f i.succ)

theorem allTrue_eq_true {n : ℕ} (f : Fin n → Bool) :
    allTrue f = true ↔ ∀ i : Fin n, f i = true := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    simp only [allTrue, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-! ### Part 2: Metered format and frame verification -/

/-- Metered 4-byte little-endian unsigned 32-bit word decode matching `Exchange.Payload.word`. -/
def readU32LeM (x : Exchange.Bytes) (off : ℕ) : CostM ℕ := do
  let b0 ← readByteM x off
  let b1 ← readByteM x (off + 1)
  let b2 ← readByteM x (off + 2)
  let b3 ← readByteM x (off + 3)
  tickMul 3
  tickAdd 3
  CostM.pure (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))

def readU32LeCost : OpCost := ⟨3, 3, 0, 0, 4, 0⟩

theorem readU32LeM_cost (x : Exchange.Bytes) (off : ℕ) :
    (readU32LeM x off).cost = readU32LeCost := by
  simp only [readU32LeM, readByteM, bind_cost, mk_pure_cost, tickRead, tickMul, tickAdd]
  rfl

theorem readU32LeM_val (x : Exchange.Bytes) (off : ℕ) :
    (readU32LeM x off).val = Exchange.Payload.word x off := by
  simp only [readU32LeM, readByteM, bind_val, mk_pure_val, tickMul, tickAdd, Exchange.Payload.word]
  ring

/-- Metered canonicality check for `count` consecutive 4-byte M31 words starting at byte `0`
of `buf`. Returns `true` iff every word is `< p`. -/
def checkWordsM (buf : Exchange.Bytes) (count : ℕ) : CostM Bool := do
  let flags ← tabM fun i : Fin count => do
    let w ← readU32LeM buf (4 * i.val)
    tickCmp 1
    CostM.pure (decide (w < p))
  tickCmp count
  CostM.pure (allTrue flags)

def wordCheckCost : OpCost := ⟨3, 3, 0, 2, 4, 0⟩

theorem checkWordsM_cost (buf : Exchange.Bytes) (count : ℕ) :
    (checkWordsM buf count).cost = count • wordCheckCost := by
  simp only [checkWordsM, bind_cost, mk_pure_cost, tabM_cost, readU32LeM_cost, tickCmp,
    sumFin_const, OpCost.add_zero]
  ext <;> simp [wordCheckCost, readU32LeCost, OpCost.ofCmp]
  ring

theorem checkWordsM_val_eq_true (buf : Exchange.Bytes) (count : ℕ) :
    (checkWordsM buf count).val = true ↔ ∀ i < count, Exchange.Payload.word buf (4 * i) < p := by
  simp only [checkWordsM, bind_val, mk_pure_val, tabM_val, readU32LeM_val, tickCmp,
    allTrue_eq_true, decide_eq_true_eq]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

/-- Metered `wordsOK buf n`: checks `buf.length = n` and all `n / 4` words `< p`. -/
def checkWordsOKM (buf : Exchange.Bytes) (n : ℕ) : CostM Bool := do
  tickRead 1
  tickCmp 1
  let ok ← checkWordsM buf (n / 4)
  tickCmp 1
  CostM.pure (decide (buf.length = n) && ok)

theorem checkWordsOKM_cost (buf : Exchange.Bytes) (n : ℕ) :
    (checkWordsOKM buf n).cost = ⟨0, 0, 0, 2, 1, 0⟩ + (n / 4) • wordCheckCost := by
  simp only [checkWordsOKM, bind_cost, mk_pure_cost, tickRead, tickCmp, checkWordsM_cost,
    OpCost.add_zero]
  ext <;> simp [OpCost.ofRead, OpCost.ofCmp]
  omega

theorem checkWordsOKM_val_eq_true (buf : Exchange.Bytes) (n : ℕ) :
    (checkWordsOKM buf n).val = true ↔ Exchange.Strict.Sequential.wordsOK buf n := by
  simp only [checkWordsOKM, bind_val, mk_pure_val, tickRead, tickCmp, Bool.and_eq_true,
    decide_eq_true_eq, checkWordsM_val_eq_true, Exchange.Strict.Sequential.wordsOK]

/-- Expected 16-byte proof magic prefix. -/
def magicPrefix : Exchange.Bytes :=
  [0x41, 0x53, 0x50, 0x49, 0x53, 0x35, 0x42, 0x47, 2, 0, 0, 0, 0, 0, 0, 0]

private theorem magicPrefix_eq_utf8 :
    magicPrefix = "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by decide

/-- Metered 16-byte proof magic check. -/
def checkMagicM (x : Exchange.Bytes) : CostM Bool := do
  let hdrOk ← tabM fun k : Fin 16 => do
    let b ← readByteM x k.val
    tickCmp 1
    CostM.pure (b == magicPrefix[k.val]?.getD 0)
  tickCmp 16
  CostM.pure (allTrue hdrOk)

theorem checkMagicM_cost (x : Exchange.Bytes) :
    (checkMagicM x).cost = ⟨0, 0, 0, 32, 16, 0⟩ := by
  simp only [checkMagicM, readByteM, bind_cost, mk_pure_cost, tickRead, tickCmp, tabM_cost,
    sumFin_const, OpCost.add_zero]
  rfl

theorem checkMagicM_val_eq_true (x : Exchange.Bytes) :
    (checkMagicM x).val = true ↔ ∀ k : Fin 16, x[k.val]?.getD 0 = magicPrefix[k.val]?.getD 0 := by
  rw [checkMagicM, bind_val, bind_val, mk_pure_val, tabM_val, allTrue_eq_true]
  simp only [readByteM, bind_val, mk_pure_val, tickCmp, beq_iff_eq]

/-- Metered canonicality check for one opening (`672` + `160` bytes = `208` M31 words). -/
def checkOneOpeningM (x : Exchange.Bytes) (i : Fin 21) : CostM Bool := do
  let o := 12952 + 928 * i.val
  let ok1 ← checkWordsOKM (Exchange.Strict.Sequential.slice x o 672) 672
  let ok2 ← checkWordsOKM (Exchange.Strict.Sequential.slice x (o + 736) 160) 160
  tickCmp 1
  CostM.pure (ok1 && ok2)

theorem checkOneOpeningM_cost (x : Exchange.Bytes) (i : Fin 21) :
    (checkOneOpeningM x i).cost = ⟨0, 0, 0, 5, 2, 0⟩ + 208 • wordCheckCost := by
  simp only [checkOneOpeningM, bind_cost, mk_pure_cost, tickCmp, checkWordsOKM_cost, OpCost.add_zero]
  rfl

theorem checkOneOpeningM_val_eq_true (x : Exchange.Bytes) (i : Fin 21) :
    (checkOneOpeningM x i).val = true ↔
      let o := 12952 + 928 * i.val
      Exchange.Strict.Sequential.wordsOK (Exchange.Strict.Sequential.slice x o 672) 672 ∧
      Exchange.Strict.Sequential.wordsOK (Exchange.Strict.Sequential.slice x (o + 736) 160) 160 := by
  rw [checkOneOpeningM, bind_val, bind_val, bind_val, mk_pure_val, Bool.and_eq_true,
    checkWordsOKM_val_eq_true, checkWordsOKM_val_eq_true]

/-- Metered canonicality check for all 21 openings. -/
def checkAllOpeningsM (x : Exchange.Bytes) : CostM Bool := do
  let opensOk ← tabM (checkOneOpeningM x)
  tickCmp 21
  CostM.pure (allTrue opensOk)

theorem checkAllOpeningsM_cost (x : Exchange.Bytes) :
    (checkAllOpeningsM x).cost = OpCost.ofCmp 21 + 21 • (⟨0, 0, 0, 5, 2, 0⟩ + 208 • wordCheckCost) := by
  simp only [checkAllOpeningsM, bind_cost, mk_pure_cost, tickCmp, tabM_cost,
    checkOneOpeningM_cost, sumFin_const, OpCost.add_zero]
  ext <;> simp [OpCost.ofCmp, wordCheckCost]

theorem checkAllOpeningsM_val_eq_true (x : Exchange.Bytes) :
    (checkAllOpeningsM x).val = true ↔
      ∀ i < 21, let o := 12952 + 928 * i
        Exchange.Strict.Sequential.wordsOK (Exchange.Strict.Sequential.slice x o 672) 672 ∧
        Exchange.Strict.Sequential.wordsOK (Exchange.Strict.Sequential.slice x (o + 736) 160) 160 := by
  rw [checkAllOpeningsM, bind_val, bind_val, mk_pure_val, tabM_val, allTrue_eq_true]
  constructor
  · intro h i hi; exact (checkOneOpeningM_val_eq_true x ⟨i, hi⟩).mp (h ⟨i, hi⟩)
  · intro h i; exact (checkOneOpeningM_val_eq_true x i).mpr (h i.val i.isLt)

/-- Metered proof format check matching `pubBytes.length = 2037 ∧ format x`. -/
def checkFormatM (pubBytes x : Exchange.Bytes) : CostM Bool := do
  tickRead 2
  tickCmp 2
  let mOk ← checkMagicM x
  let oOk ← checkAllOpeningsM x
  CostM.pure ((pubBytes.length == 2037) && (x.length == 65372) && mOk && oOk)

def checkFormatCost : OpCost :=
  ⟨0, 0, 0, 39, 18, 0⟩ + 16 • OpCost.ofCmp 1 +
  21 • (⟨0, 0, 0, 5, 2, 0⟩ + 208 • wordCheckCost)

theorem checkFormatCost_exact :
    checkFormatCost = ⟨13104, 13104, 0, 8896, 17532, 0⟩ ∧
    checkFormatCost.total = 52636 :=
  ⟨rfl, rfl⟩

theorem checkFormatM_cost (pubBytes x : Exchange.Bytes) :
    (checkFormatM pubBytes x).cost = checkFormatCost := by
  simp only [checkFormatM, bind_cost, mk_pure_cost, tickRead, tickCmp, checkMagicM_cost,
    checkAllOpeningsM_cost, OpCost.add_zero]
  rfl

private theorem magicPrefix_length : magicPrefix.length = 16 := rfl

private theorem take16_eq_magicPrefix_iff (x : Exchange.Bytes) (hlen : x.length = 65372) :
    x.take 16 = magicPrefix ↔ ∀ k : Fin 16, x[k.val]?.getD 0 = magicPrefix[k.val]?.getD 0 := by
  have hmlen := magicPrefix_length
  constructor
  · intro h k
    have hk1 : k.val < (x.take 16).length := by simp [hlen]
    have hk2 : k.val < magicPrefix.length := by rw [hmlen]; exact k.isLt
    have hget : (x.take 16)[k.val] = magicPrefix[k.val] := by
      have := congrArg (fun l => l[k.val]?) h
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at this
      exact Option.some.inj this
    rw [List.getElem_take] at hget
    rw [List.getElem?_eq_getElem (by omega : k.val < x.length),
      List.getElem?_eq_getElem hk2, Option.getD_some, Option.getD_some, hget]
  · intro h
    apply List.ext_getElem
    · simp [hlen, hmlen]
    · intro n hn1 hn2
      have hn16 : n < 16 := by simp [hlen] at hn1; exact hn1
      have hspec := h ⟨n, hn16⟩
      dsimp only at hspec
      rw [List.getElem?_eq_getElem (by omega : n < x.length),
        List.getElem?_eq_getElem hn2, Option.getD_some, Option.getD_some] at hspec
      rw [List.getElem_take, hspec]

theorem checkFormatM_val_eq_true (pubBytes x : Exchange.Bytes) :
    (checkFormatM pubBytes x).val = true ↔
      pubBytes.length = 2037 ∧ Exchange.Strict.Sequential.format x := by
  rw [checkFormatM, bind_val, bind_val, bind_val, bind_val, mk_pure_val,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    checkMagicM_val_eq_true, checkAllOpeningsM_val_eq_true]
  unfold Exchange.Strict.Sequential.format
  rw [← magicPrefix_eq_utf8]
  constructor
  · rintro ⟨⟨⟨hpub, hxlen⟩, hhdr⟩, hopens⟩
    exact ⟨hpub, hxlen, (take16_eq_magicPrefix_iff x hxlen).mpr hhdr, hopens⟩
  · rintro ⟨hpub, hxlen, htake, hopens⟩
    exact ⟨⟨⟨hpub, hxlen⟩, (take16_eq_magicPrefix_iff x hxlen).mp htake⟩, hopens⟩

/-- Metered 5-byte record header check. -/
def checkHdr5M (s hdr : Exchange.Bytes) : CostM Bool := do
  let fs ← tabM fun k : Fin 5 => do
    let b ← readByteM s k.val
    tickCmp 1
    CostM.pure (b == hdr[k.val]?.getD 0)
  tickCmp 5
  CostM.pure ((s.length == 5) && (hdr.length == 5) && allTrue fs)

theorem checkHdr5M_cost (s hdr : Exchange.Bytes) :
    (checkHdr5M s hdr).cost = ⟨0, 0, 0, 10, 5, 0⟩ := by
  simp only [checkHdr5M, readByteM, bind_cost, mk_pure_cost, tickRead, tickCmp, tabM_cost,
    sumFin_const, OpCost.add_zero]
  rfl

private theorem list_eq_iff_len5 (a b : Exchange.Bytes) (hb : b.length = 5) :
    a = b ↔ a.length = 5 ∧ b.length = 5 ∧ ∀ k : Fin 5, a[k.val]?.getD 0 = b[k.val]?.getD 0 := by
  constructor
  · intro h; subst h; exact ⟨hb, hb, fun _ => rfl⟩
  · rintro ⟨ha, _, hall⟩
    apply List.ext_getElem (by omega)
    intro n hn1 hn2
    have hs := hall ⟨n, by omega⟩
    dsimp only at hs
    rw [List.getElem?_eq_getElem hn1, List.getElem?_eq_getElem hn2,
      Option.getD_some, Option.getD_some] at hs
    exact hs

theorem checkHdr5M_val_eq_true (s hdr : Exchange.Bytes) (h5 : hdr.length = 5) :
    (checkHdr5M s hdr).val = true ↔ s = hdr := by
  simp only [checkHdr5M, readByteM, bind_val, mk_pure_val, tickCmp, tabM_val,
    Bool.and_eq_true, allTrue_eq_true, beq_iff_eq]
  rw [list_eq_iff_len5 s hdr h5]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Metered record-header guard for row `r`. -/
def frameHdrOkM (x : Exchange.Bytes) (r : ℕ) (hdr : Exchange.Bytes) : CostM Bool :=
  if r ≤ 27 then
    checkHdr5M (Exchange.Strict.Sequential.slice x (Exchange.Strict.Sequential.recordOffset r) 5) hdr
  else CostM.pure true

/-- Metered M31-canonicality guard for row `r`. -/
def frameWordsOkM (r n : ℕ) (data : Exchange.Bytes) : CostM Bool :=
  if r = 4 then CostM.pure true
  else if r = 33 then checkWordsOKM (data.drop 32) 240
  else checkWordsOKM data n

/-- Metered frame construction and canonicality check matching `Exchange.Strict.Sequential.frameBytes`. -/
noncomputable def frameBytesM (x claims : Exchange.Bytes) (r : ℕ) : CostM (Option Exchange.Bytes) := do
  tickCmp 1
  match Exchange.shape r with
  | none => CostM.pure none
  | some (tag, n) => do
    let data := Exchange.Strict.Sequential.pieces x claims r n
    let hdr := tag ++ Exchange.le32 n
    let hdrOk ← frameHdrOkM x r hdr
    tickRead 1
    tickCmp 1
    let lenOk := data.length == n
    let wordsOk ← frameWordsOkM r n data
    tickRead n
    tickCmp 2
    if hdrOk && lenOk && wordsOk then
      CostM.pure (some ([0, (160 + r).toUInt8] ++ hdr ++ data))
    else
      CostM.pure none

def frameRowMaxCost : OpCost :=
  ⟨0, 0, 0, 16, 7, 0⟩ + 640 • wordCheckCost + OpCost.ofRead 2560

theorem frameRowMaxCost_exact :
    frameRowMaxCost = ⟨1920, 1920, 0, 1296, 5127, 0⟩ ∧
    frameRowMaxCost.total = 10263 :=
  ⟨rfl, rfl⟩

private theorem shape_bounds (r : ℕ) (tag : Exchange.Bytes) (n : ℕ)
    (h : Exchange.shape r = some (tag, n)) :
    n ≤ 2560 ∧ tag.length + n ≤ 2560 ∧ (r ≤ 27 → (tag ++ Exchange.le32 n).length = 5) := by
  unfold Exchange.shape at h
  split_ifs at h
  all_goals try (cases h; exact ⟨by decide, by decide, fun hr => by first | rfl | omega⟩)
  split at h <;> cases h <;> exact ⟨by decide, by decide, fun hr => by omega⟩

theorem frameBytes_len_le (x claims : Exchange.Bytes) (r : ℕ) (f : Exchange.Bytes)
    (hf : Exchange.Strict.Sequential.frameBytes x claims r = some f) :
    f.length ≤ 2566 := by
  unfold Exchange.Strict.Sequential.frameBytes at hf
  cases hs : Exchange.shape r with
  | none => simp [hs] at hf
  | some p0 =>
    rcases p0 with ⟨tag, n⟩
    simp only [hs, Option.bind_eq_bind, Option.bind_some] at hf
    by_cases hc :
        (r ≤ 27 → Exchange.Strict.Sequential.slice x (Exchange.Strict.Sequential.recordOffset r) 5 =
          tag ++ Exchange.le32 n) ∧
        (Exchange.Strict.Sequential.pieces x claims r n).length = n ∧
        (r ≠ 4 → if r = 33 then
          Exchange.Strict.Sequential.wordsOK ((Exchange.Strict.Sequential.pieces x claims r n).drop 32) 240
         else Exchange.Strict.Sequential.wordsOK (Exchange.Strict.Sequential.pieces x claims r n) n)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hf
      obtain rfl := Option.some.inj hf
      have ⟨_, htn, _⟩ := shape_bounds r tag n hs
      have hdata : (Exchange.Strict.Sequential.pieces x claims r n).length = n := hc.2.1
      have hle : (Exchange.le32 n).length = 4 := rfl
      simp only [List.length_append, List.length_cons, List.length_nil, hdata, hle]
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hf
      cases hf

theorem frameBytesM_cost_le (x claims : Exchange.Bytes) (r : ℕ) :
    (frameBytesM x claims r).cost ≤ frameRowMaxCost := by
  unfold frameBytesM
  rw [bind_cost]
  cases hs : Exchange.shape r with
  | none =>
    simp only [tickCmp, mk_pure_cost, OpCost.add_zero]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  | some p0 =>
    rcases p0 with ⟨tag, n⟩
    have ⟨hn, _, _⟩ := shape_bounds r tag n hs
    have hn4 : n / 4 ≤ 640 := by omega
    simp only [bind_cost, tickRead, tickCmp]
    have hhdr : (frameHdrOkM x r (tag ++ Exchange.le32 n)).cost ≤ ⟨0, 0, 0, 10, 5, 0⟩ := by
      unfold frameHdrOkM; split_ifs
      · rw [checkHdr5M_cost]; exact OpCost.le_refl _
      · exact OpCost.zero_le _
    have hw : (frameWordsOkM r n (Exchange.Strict.Sequential.pieces x claims r n)).cost ≤
        ⟨0, 0, 0, 2, 1, 0⟩ + 640 • wordCheckCost := by
      unfold frameWordsOkM; split_ifs
      · exact OpCost.zero_le _
      · rw [checkWordsOKM_cost]
        exact OpCost.add_le_add (OpCost.le_refl _) (OpCost.smul_le_smul_right (by decide : 240 / 4 ≤ 640) _)
      · rw [checkWordsOKM_cost]
        exact OpCost.add_le_add (OpCost.le_refl _) (OpCost.smul_le_smul_right hn4 _)
    have htail :
        (if ((frameHdrOkM x r (tag ++ Exchange.le32 n)).val &&
             ((Exchange.Strict.Sequential.pieces x claims r n).length == n) &&
             (frameWordsOkM r n (Exchange.Strict.Sequential.pieces x claims r n)).val) = true then
          CostM.pure (some ([0, (160 + r).toUInt8] ++ (tag ++ Exchange.le32 n) ++
            Exchange.Strict.Sequential.pieces x claims r n))
         else CostM.pure none).cost = 0 := by
      split_ifs <;> rfl
    rw [htail, OpCost.add_zero]
    have hread : OpCost.ofRead n ≤ OpCost.ofRead 2560 :=
      ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hn, Nat.le_refl _⟩
    have h1 := OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 1))
      (OpCost.add_le_add hhdr
        (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
          (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 1))
            (OpCost.add_le_add hw
              (OpCost.add_le_add hread (OpCost.le_refl (OpCost.ofCmp 2)))))))
    refine OpCost.le_trans h1 (OpCost.le_refl _ |>.trans_eq ?_)
    ext <;> simp [frameRowMaxCost, wordCheckCost, OpCost.ofRead, OpCost.ofCmp]

theorem frameBytesM_val (x claims : Exchange.Bytes) (r : ℕ) :
    (frameBytesM x claims r).val = Exchange.Strict.Sequential.frameBytes x claims r := by
  unfold frameBytesM Exchange.Strict.Sequential.frameBytes
  rw [bind_val]
  cases hs : Exchange.shape r with
  | none => rfl
  | some p0 =>
    rcases p0 with ⟨tag, n⟩
    have ⟨_, _, h5⟩ := shape_bounds r tag n hs
    simp only [Option.bind_eq_bind, Option.bind_some, bind_val, tickRead, tickCmp]
    have hhdr_iff :
        (frameHdrOkM x r (tag ++ Exchange.le32 n)).val = true ↔
        (r ≤ 27 → Exchange.Strict.Sequential.slice x (Exchange.Strict.Sequential.recordOffset r) 5 =
          tag ++ Exchange.le32 n) := by
      unfold frameHdrOkM
      by_cases hr : r ≤ 27
      · simp only [hr, ↓reduceIte, checkHdr5M_val_eq_true _ _ (h5 hr), true_implies]
      · simp only [hr, ↓reduceIte, mk_pure_val, false_implies]
    have hw_iff :
        (frameWordsOkM r n (Exchange.Strict.Sequential.pieces x claims r n)).val = true ↔
        (r ≠ 4 → if r = 33 then
          Exchange.Strict.Sequential.wordsOK ((Exchange.Strict.Sequential.pieces x claims r n).drop 32) 240
         else Exchange.Strict.Sequential.wordsOK (Exchange.Strict.Sequential.pieces x claims r n) n) := by
      unfold frameWordsOkM
      by_cases h4 : r = 4
      · simp only [h4, ↓reduceIte, mk_pure_val, ne_eq, not_true_eq_false, false_implies]
      · simp only [h4, ↓reduceIte, ne_eq, not_false_eq_true, true_implies]
        by_cases h33 : r = 33
        · simp only [h33, ↓reduceIte, checkWordsOKM_val_eq_true]
        · simp only [h33, ↓reduceIte, checkWordsOKM_val_eq_true]
    have hcond :
        ((frameHdrOkM x r (tag ++ Exchange.le32 n)).val &&
         ((Exchange.Strict.Sequential.pieces x claims r n).length == n) &&
         (frameWordsOkM r n (Exchange.Strict.Sequential.pieces x claims r n)).val) = true ↔
        ((r ≤ 27 → Exchange.Strict.Sequential.slice x (Exchange.Strict.Sequential.recordOffset r) 5 =
            tag ++ Exchange.le32 n) ∧
          (Exchange.Strict.Sequential.pieces x claims r n).length = n ∧
          (r ≠ 4 → if r = 33 then
            Exchange.Strict.Sequential.wordsOK ((Exchange.Strict.Sequential.pieces x claims r n).drop 32) 240
           else Exchange.Strict.Sequential.wordsOK (Exchange.Strict.Sequential.pieces x claims r n) n)) := by
      simp only [Bool.and_eq_true, beq_iff_eq, hhdr_iff, hw_iff, and_assoc]
    by_cases hL :
        ((frameHdrOkM x r (tag ++ Exchange.le32 n)).val &&
         ((Exchange.Strict.Sequential.pieces x claims r n).length == n) &&
         (frameWordsOkM r n (Exchange.Strict.Sequential.pieces x claims r n)).val) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hL), ite_eq_left_of_eq_true _ _ (eq_true (hcond.mp hL))]; rfl
    · have hR : ¬ ((r ≤ 27 → Exchange.Strict.Sequential.slice x (Exchange.Strict.Sequential.recordOffset r) 5 =
            tag ++ Exchange.le32 n) ∧
          (Exchange.Strict.Sequential.pieces x claims r n).length = n ∧
          (r ≠ 4 → if r = 33 then
            Exchange.Strict.Sequential.wordsOK ((Exchange.Strict.Sequential.pieces x claims r n).drop 32) 240
           else Exchange.Strict.Sequential.wordsOK (Exchange.Strict.Sequential.pieces x claims r n) n)) :=
        fun h => hL (hcond.mpr h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hL), ite_eq_right_of_eq_false _ _ (eq_false hR)]; rfl

/-! ### Part 3: Functional metered squeeze replay and digest extraction -/

/-- Metered `scanBlocks` against `fwd : ByteTrie Digest`. Returns `none` if any lookup fails. -/
noncomputable def scanBlocksM (fwd : ByteTrie Digest) : ℕ → Digest → CostM (Option Digest)
  | 0, d => CostM.pure (some d)
  | n + 1, d => do
    let st ← octetsM d
    let h1 ← ByteTrie.lookupM (st ++ [1]) fwd
    tickCmp 1
    match h1 with
    | none => CostM.pure none
    | some _ =>
      let h2 ← ByteTrie.lookupM (st ++ [2]) fwd
      match h2 with
      | none => CostM.pure none
      | some next => scanBlocksM fwd n next

def scanStepCost : OpCost :=
  octetsCost + OpCost.ofCmp 1 + 2 • (33 • ByteTrie.stepCost + OpCost.ofRead 1)

theorem scanBlocksM_cost_le (fwd : ByteTrie Digest) (n : ℕ) (d : Digest) :
    (scanBlocksM fwd n d).cost ≤ n • scanStepCost := by
  induction n generalizing d with
  | zero =>
    simp only [scanBlocksM, mk_pure_cost, OpCost.zero_smul]
    exact OpCost.le_refl _
  | succ n ih =>
    simp only [scanBlocksM, bind_cost, octetsM_cost, tickCmp, OpCost.succ_smul]
    have hlen1 : ((octetsM d).val ++ [1]).length = 33 := by
      rw [octetsM_val]; simp [Exchange.octets]
    have hlen2 : ((octetsM d).val ++ [2]).length = 33 := by
      rw [octetsM_val]; simp [Exchange.octets]
    have h1 : (ByteTrie.lookupM ((octetsM d).val ++ [1]) fwd).cost ≤
        33 • ByteTrie.stepCost + OpCost.ofRead 1 := by
      have h := ByteTrie.lookupM_cost_le ((octetsM d).val ++ [1]) fwd
      rwa [hlen1] at h
    have htail :
        (match (ByteTrie.lookupM ((octetsM d).val ++ [1]) fwd).val with
         | none => CostM.pure none
         | some _ => do
             let h2 ← ByteTrie.lookupM ((octetsM d).val ++ [2]) fwd
             match h2 with
             | none => CostM.pure none
             | some next => scanBlocksM fwd n next).cost ≤
        (33 • ByteTrie.stepCost + OpCost.ofRead 1) + n • scanStepCost := by
      cases (ByteTrie.lookupM ((octetsM d).val ++ [1]) fwd).val with
      | none => exact OpCost.zero_le _
      | some _ =>
        rw [bind_cost]
        have h2 : (ByteTrie.lookupM ((octetsM d).val ++ [2]) fwd).cost ≤
            33 • ByteTrie.stepCost + OpCost.ofRead 1 := by
          have h := ByteTrie.lookupM_cost_le ((octetsM d).val ++ [2]) fwd
          rwa [hlen2] at h
        have h3 :
            (match (ByteTrie.lookupM ((octetsM d).val ++ [2]) fwd).val with
             | none => CostM.pure none
             | some next => scanBlocksM fwd n next).cost ≤ n • scanStepCost := by
          cases (ByteTrie.lookupM ((octetsM d).val ++ [2]) fwd).val with
          | none => exact OpCost.zero_le _
          | some next => exact ih next
        exact OpCost.add_le_add h2 h3
    have htot := OpCost.add_le_add (OpCost.le_refl octetsCost)
      (OpCost.add_le_add h1 (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 1)) htail))
    refine OpCost.le_trans htot (OpCost.le_refl _ |>.trans_eq ?_)
    ext <;> simp [scanStepCost, octetsCost, ByteTrie.stepCost, OpCost.ofCmp, OpCost.ofRead] <;> omega

theorem scanBlocksM_val (z : Exchange.Trace) (n : ℕ) (d : Digest) :
    (scanBlocksM (indexByteTraceM z).val.fwd n d).val =
      Exchange.Strict.Sequential.scanBlocks z n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [scanBlocksM, bind_val, octetsM_val, tickCmp,
      Exchange.Strict.Sequential.scanBlocks, Exchange.Strict.Sequential.presentHash,
      Exchange.Strict.Sequential.advance]
    have h1 : (ByteTrie.lookupM (Exchange.octets d ++ [1]) (indexByteTraceM z).val.fwd).val =
        z.lookup (Exchange.octets d ++ [1]) :=
      indexByteTraceM_fwd_eq_lookup z (Exchange.octets d ++ [1])
        (by simp [Exchange.octets, maxTranscriptQueryBytes])
    have h2 : (ByteTrie.lookupM (Exchange.octets d ++ [2]) (indexByteTraceM z).val.fwd).val =
        z.lookup (Exchange.octets d ++ [2]) :=
      indexByteTraceM_fwd_eq_lookup z (Exchange.octets d ++ [2])
        (by simp [Exchange.octets, maxTranscriptQueryBytes])
    rw [h1]
    by_cases hp : (z.lookup (Exchange.octets d ++ [1])).isSome
    · obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.mp hp
      simp only [hy1, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, bind_val, h2]
      cases z.lookup (Exchange.octets d ++ [2]) with
      | none => rfl
      | some next => exact ih next
    · have hy1 : z.lookup (Exchange.octets d ++ [1]) = none := Option.not_isSome_iff_eq_none.mp hp
      simp only [hy1, Option.isSome_none, Bool.false_eq_true, guard, ↓reduceIte,
        Option.bind_eq_bind, mk_pure_val]
      rfl

/-- Result of squeezing row `r` from `fwd`. -/
structure SqueezeOut where
  next       : Digest
  affineDigs : Option (Fin 58 → Digest)
  foldDigs   : Option (Fin 2 → Digest)

/-- Row 27 squeeze + reseed (OOD draws). -/
noncomputable def squeezeRow27M (fwd : ByteTrie Digest) (stops : Exchange.Strict.Sequential.Stops)
    (d : Digest) : CostM (Option SqueezeOut) := do
  let st ← octetsM d
  let oks ← tabM fun i : Fin 3 =>
    tabM fun n : Fin 16 =>
      if n.val ≤ (stops.outside i).val then do
        let h ← ByteTrie.lookupM (st ++ [1, i.val.toUInt8, n.val.toUInt8]) fwd
        tickCmp 1
        CostM.pure h.isSome
      else CostM.pure true
  tickCmp 48
  if allTrue (fun i : Fin 3 => allTrue (oks i)) then do
    let adv ← ByteTrie.lookupM
      (st ++ (2 :: List.ofFn fun i : Fin 3 => (stops.outside i).val.toUInt8)) fwd
    match adv with
    | none => CostM.pure none
    | some next => do
      let nst ← octetsM next
      let res ← ByteTrie.lookupM (Exchange.reseed ++ nst) fwd
      CostM.pure (res.map fun nd => SqueezeOut.mk nd none none)
  else CostM.pure none

/-- Row 30 squeeze (`58` affine batch digests). -/
noncomputable def squeezeRow30M (fwd : ByteTrie Digest) (d : Digest) : CostM (Option SqueezeOut) := do
  let st ← octetsM d
  let raw ← tabM fun k : Fin 58 =>
    ByteTrie.lookupM (st ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) fwd
  tickCmp 58
  if h : allTrue (fun k : Fin 58 => (raw k).isSome) = true then do
    have hall : ∀ k : Fin 58, (raw k).isSome := (allTrue_eq_true _).mp h
    let aff : Fin 58 → Digest := fun k => (raw k).get (hall k)
    let adv ← ByteTrie.lookupM (st ++ [2]) fwd
    CostM.pure (adv.map fun nd => SqueezeOut.mk nd (some aff) none)
  else CostM.pure none

/-- Rows 32 and 33 squeeze (`2` fold digests). -/
noncomputable def squeezeRow3233M (fwd : ByteTrie Digest) (d : Digest) : CostM (Option SqueezeOut) := do
  let st ← octetsM d
  let raw ← tabM fun j : Fin 2 =>
    ByteTrie.lookupM (st ++ [1, j.val.toUInt8]) fwd
  tickCmp 2
  if h : allTrue (fun j : Fin 2 => (raw j).isSome) = true then do
    have hall : ∀ j : Fin 2, (raw j).isSome := (allTrue_eq_true _).mp h
    let fd : Fin 2 → Digest := fun j => (raw j).get (hall j)
    let adv ← ByteTrie.lookupM (st ++ [2]) fwd
    CostM.pure (adv.map fun nd => SqueezeOut.mk nd none (some fd))
  else CostM.pure none

/-- Generic single-squeeze row. -/
noncomputable def squeezeRowOtherM (fwd : ByteTrie Digest) (d : Digest) : CostM (Option SqueezeOut) := do
  let st ← octetsM d
  let h1 ← ByteTrie.lookupM (st ++ [1]) fwd
  tickCmp 1
  match h1 with
  | none => CostM.pure none
  | some _ => do
    let adv ← ByteTrie.lookupM (st ++ [2]) fwd
    CostM.pure (adv.map fun nd => SqueezeOut.mk nd none none)

/-- Functional metered squeeze for row `r` against `fwd : ByteTrie Digest`. -/
noncomputable def squeezeRowExtractM (fwd : ByteTrie Digest)
    (stops : Exchange.Strict.Sequential.Stops) (r : ℕ) (d : Digest) : CostM (Option SqueezeOut) :=
  if r = 34 then do
    let nxt ← scanBlocksM fwd (stops.scan.val + 1) d
    CostM.pure (nxt.map fun nd => SqueezeOut.mk nd none none)
  else if r = 27 then squeezeRow27M fwd stops d
  else if r = 30 then squeezeRow30M fwd d
  else if r = 32 ∨ r = 33 then squeezeRow3233M fwd d
  else squeezeRowOtherM fwd d

/-- Uniform upper bound covering all five branches of `squeezeRowExtractM`. -/
def squeezeRowMaxCost : OpCost := ⟨0, 256, 0, 100, 2400, 2200⟩

theorem squeezeRowMaxCost_exact : squeezeRowMaxCost.total = 4956 := rfl

private theorem squeezeRow27M_cost_le (fwd : ByteTrie Digest)
    (stops : Exchange.Strict.Sequential.Stops) (d : Digest) :
    (squeezeRow27M fwd stops d).cost ≤ squeezeRowMaxCost := by
  unfold squeezeRow27M
  rw [bind_cost, octetsM_cost, bind_cost, bind_cost]
  have hoks :
      (tabM fun i : Fin 3 =>
        tabM fun n : Fin 16 =>
          if n.val ≤ (stops.outside i).val then do
            let h ← ByteTrie.lookupM ((octetsM d).val ++ [1, i.val.toUInt8, n.val.toUInt8]) fwd
            tickCmp 1
            CostM.pure h.isSome
          else CostM.pure true).cost ≤
      48 • (35 • ByteTrie.stepCost + OpCost.ofRead 1 + OpCost.ofCmp 1) := by
    rw [tabM_cost]
    have hinner : ∀ i : Fin 3,
        (tabM fun n : Fin 16 =>
          if n.val ≤ (stops.outside i).val then do
            let h ← ByteTrie.lookupM ((octetsM d).val ++ [1, i.val.toUInt8, n.val.toUInt8]) fwd
            tickCmp 1
            CostM.pure h.isSome
          else CostM.pure true).cost ≤
        16 • (35 • ByteTrie.stepCost + OpCost.ofRead 1 + OpCost.ofCmp 1) := by
      intro i; rw [tabM_cost]; refine sumFin_le_const fun n => ?_
      split_ifs
      · simp only [bind_cost, mk_pure_cost, tickCmp, OpCost.add_zero]
        have hlen : ((octetsM d).val ++ [1, i.val.toUInt8, n.val.toUInt8]).length = 35 := by
          rw [octetsM_val]; simp [Exchange.octets]
        have hl := ByteTrie.lookupM_cost_le ((octetsM d).val ++ [1, i.val.toUInt8, n.val.toUInt8]) fwd
        rw [hlen] at hl
        exact OpCost.add_le_add hl (OpCost.le_refl _)
      · exact OpCost.zero_le _
    exact OpCost.le_trans (sumFin_le_const hinner) (OpCost.le_refl _ |>.trans_eq (by
      ext <;> simp [ByteTrie.stepCost, OpCost.ofRead, OpCost.ofCmp]))
  have htail :
      (if allTrue (fun i : Fin 3 => allTrue ((tabM fun i : Fin 3 =>
        tabM fun n : Fin 16 =>
          if n.val ≤ (stops.outside i).val then do
            let h ← ByteTrie.lookupM ((octetsM d).val ++ [1, i.val.toUInt8, n.val.toUInt8]) fwd
            tickCmp 1
            CostM.pure h.isSome
          else CostM.pure true).val i)) then do
        let adv ← ByteTrie.lookupM
          ((octetsM d).val ++ (2 :: List.ofFn fun i : Fin 3 => (stops.outside i).val.toUInt8)) fwd
        match adv with
        | none => CostM.pure none
        | some next => do
          let nst ← octetsM next
          let res ← ByteTrie.lookupM (Exchange.reseed ++ nst) fwd
          CostM.pure (res.map fun nd => SqueezeOut.mk nd none none)
      else CostM.pure none).cost ≤
      (36 • ByteTrie.stepCost + OpCost.ofRead 1) + octetsCost +
        (66 • ByteTrie.stepCost + OpCost.ofRead 1) := by
    split_ifs
    · rw [bind_cost]
      have hlen1 : ((octetsM d).val ++
          (2 :: List.ofFn fun i : Fin 3 => (stops.outside i).val.toUInt8)).length = 36 := by
        rw [octetsM_val]; simp [Exchange.octets]
      have ha1 := ByteTrie.lookupM_cost_le
        ((octetsM d).val ++ (2 :: List.ofFn fun i : Fin 3 => (stops.outside i).val.toUInt8)) fwd
      rw [hlen1] at ha1
      have ha2 :
          (match (ByteTrie.lookupM
              ((octetsM d).val ++ (2 :: List.ofFn fun i : Fin 3 => (stops.outside i).val.toUInt8)) fwd).val with
           | none => CostM.pure none
           | some next => do
             let nst ← octetsM next
             let res ← ByteTrie.lookupM (Exchange.reseed ++ nst) fwd
             CostM.pure (res.map fun nd => SqueezeOut.mk nd none none)).cost ≤
          octetsCost + (66 • ByteTrie.stepCost + OpCost.ofRead 1) := by
        cases (ByteTrie.lookupM _ fwd).val with
        | none => exact OpCost.zero_le _
        | some next =>
          simp only [bind_cost, mk_pure_cost, octetsM_cost, OpCost.add_zero]
          have hlen2 : (Exchange.reseed ++ (octetsM next).val).length = 66 := by
            rw [octetsM_val]; simp [Exchange.reseed, Exchange.octets]; decide
          have hr := ByteTrie.lookupM_cost_le (Exchange.reseed ++ (octetsM next).val) fwd
          rw [hlen2] at hr
          exact OpCost.add_le_add (OpCost.le_refl _) hr
      exact OpCost.le_trans (OpCost.add_le_add ha1 ha2) (OpCost.le_refl _ |>.trans_eq (by
        ext <;> simp [ByteTrie.stepCost, octetsCost, OpCost.ofRead]))
    · exact OpCost.zero_le _
  simp only [tickCmp]
  have hsum := OpCost.add_le_add (OpCost.le_refl octetsCost)
    (OpCost.add_le_add hoks (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 48)) htail))
  exact OpCost.le_trans hsum ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem squeezeRow30M_cost_le (fwd : ByteTrie Digest) (d : Digest) :
    (squeezeRow30M fwd d).cost ≤ squeezeRowMaxCost := by
  unfold squeezeRow30M
  rw [bind_cost, octetsM_cost, bind_cost, bind_cost]
  have hraw :
      (tabM fun k : Fin 58 =>
        ByteTrie.lookupM ((octetsM d).val ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) fwd).cost ≤
      58 • (35 • ByteTrie.stepCost + OpCost.ofRead 1) := by
    rw [tabM_cost]; refine sumFin_le_const fun k => ?_
    have hlen : ((octetsM d).val ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]).length = 35 := by
      rw [octetsM_val]; simp [Exchange.octets]
    have hl := ByteTrie.lookupM_cost_le
      ((octetsM d).val ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) fwd
    rwa [hlen] at hl
  simp only [tickCmp]
  split_ifs with h
  · simp only [bind_cost, mk_pure_cost, OpCost.add_zero]
    have hlen : ((octetsM d).val ++ [2]).length = 33 := by rw [octetsM_val]; simp [Exchange.octets]
    have hl := ByteTrie.lookupM_cost_le ((octetsM d).val ++ [2]) fwd
    rw [hlen] at hl
    have hsum := OpCost.add_le_add (OpCost.le_refl octetsCost)
      (OpCost.add_le_add hraw (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 58)) hl))
    exact OpCost.le_trans hsum ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · simp only [mk_pure_cost, OpCost.add_zero]
    have hsum := OpCost.add_le_add (OpCost.le_refl octetsCost)
      (OpCost.add_le_add hraw (OpCost.le_refl (OpCost.ofCmp 58)))
    exact OpCost.le_trans hsum ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem squeezeRow3233M_cost_le (fwd : ByteTrie Digest) (d : Digest) :
    (squeezeRow3233M fwd d).cost ≤ squeezeRowMaxCost := by
  unfold squeezeRow3233M
  rw [bind_cost, octetsM_cost, bind_cost, bind_cost]
  have hraw :
      (tabM fun j : Fin 2 =>
        ByteTrie.lookupM ((octetsM d).val ++ [1, j.val.toUInt8]) fwd).cost ≤
      2 • (34 • ByteTrie.stepCost + OpCost.ofRead 1) := by
    rw [tabM_cost]; refine sumFin_le_const fun j => ?_
    have hlen : ((octetsM d).val ++ [1, j.val.toUInt8]).length = 34 := by
      rw [octetsM_val]; simp [Exchange.octets]
    have hl := ByteTrie.lookupM_cost_le ((octetsM d).val ++ [1, j.val.toUInt8]) fwd
    rwa [hlen] at hl
  simp only [tickCmp]
  split_ifs with h
  · simp only [bind_cost, mk_pure_cost, OpCost.add_zero]
    have hlen : ((octetsM d).val ++ [2]).length = 33 := by rw [octetsM_val]; simp [Exchange.octets]
    have hl := ByteTrie.lookupM_cost_le ((octetsM d).val ++ [2]) fwd
    rw [hlen] at hl
    have hsum := OpCost.add_le_add (OpCost.le_refl octetsCost)
      (OpCost.add_le_add hraw (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 2)) hl))
    exact OpCost.le_trans hsum ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · simp only [mk_pure_cost, OpCost.add_zero]
    have hsum := OpCost.add_le_add (OpCost.le_refl octetsCost)
      (OpCost.add_le_add hraw (OpCost.le_refl (OpCost.ofCmp 2)))
    exact OpCost.le_trans hsum ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem squeezeRowOtherM_cost_le (fwd : ByteTrie Digest) (d : Digest) :
    (squeezeRowOtherM fwd d).cost ≤ squeezeRowMaxCost := by
  unfold squeezeRowOtherM
  rw [bind_cost, octetsM_cost, bind_cost, bind_cost]
  have hlen1 : ((octetsM d).val ++ [1]).length = 33 := by rw [octetsM_val]; simp [Exchange.octets]
  have hl1 := ByteTrie.lookupM_cost_le ((octetsM d).val ++ [1]) fwd
  rw [hlen1] at hl1
  have htail :
      (match (ByteTrie.lookupM ((octetsM d).val ++ [1]) fwd).val with
       | none => CostM.pure none
       | some _ => do
         let adv ← ByteTrie.lookupM ((octetsM d).val ++ [2]) fwd
         CostM.pure (adv.map fun nd => SqueezeOut.mk nd none none)).cost ≤
      33 • ByteTrie.stepCost + OpCost.ofRead 1 := by
    cases (ByteTrie.lookupM ((octetsM d).val ++ [1]) fwd).val with
    | none => exact OpCost.zero_le _
    | some _ =>
      simp only [bind_cost, mk_pure_cost, OpCost.add_zero]
      have hlen2 : ((octetsM d).val ++ [2]).length = 33 := by rw [octetsM_val]; simp [Exchange.octets]
      have hl2 := ByteTrie.lookupM_cost_le ((octetsM d).val ++ [2]) fwd
      rwa [hlen2] at hl2
  simp only [tickCmp]
  have hsum := OpCost.add_le_add (OpCost.le_refl octetsCost)
    (OpCost.add_le_add hl1 (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 1)) htail))
  exact OpCost.le_trans hsum ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem squeezeRowExtractM_cost_le (fwd : ByteTrie Digest)
    (stops : Exchange.Strict.Sequential.Stops) (r : ℕ) (d : Digest) :
    (squeezeRowExtractM fwd stops r d).cost ≤ squeezeRowMaxCost := by
  unfold squeezeRowExtractM
  split_ifs
  · simp only [bind_cost, mk_pure_cost, OpCost.add_zero]
    have h1 := OpCost.le_trans (scanBlocksM_cost_le fwd (stops.scan.val + 1) d)
      (OpCost.smul_le_smul_right stops.scan.isLt scanStepCost)
    exact OpCost.le_trans h1 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact squeezeRow27M_cost_le fwd stops d
  · exact squeezeRow30M_cost_le fwd d
  · exact squeezeRow3233M_cost_le fwd d
  · exact squeezeRowOtherM_cost_le fwd d

theorem squeezeRowExtractM_of_squeezeRow (z : Exchange.Trace)
    (stops : Exchange.Strict.Sequential.Stops) (r : ℕ) (d next : Digest)
    (hs : Exchange.Strict.Sequential.squeezeRow z stops r d = some next) :
    ∃ out : SqueezeOut,
      (squeezeRowExtractM (indexByteTraceM z).val.fwd stops r d).val = some out ∧
      out.next = next ∧
      (r = 30 → ∃ aff, out.affineDigs = some aff ∧
        ∀ k : Fin 58, z.lookup (Exchange.octets d ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) =
          some (aff k)) ∧
      (r ≠ 30 → out.affineDigs = none) ∧
      ((r = 32 ∨ r = 33) → ∃ fd, out.foldDigs = some fd ∧
        ∀ j : Fin 2, z.lookup (Exchange.octets d ++ [1, j.val.toUInt8]) = some (fd j)) := by
  unfold Exchange.Strict.Sequential.squeezeRow at hs
  unfold squeezeRowExtractM
  by_cases h34 : r = 34
  · simp only [h34, ↓reduceIte] at hs ⊢
    simp only [bind_val, mk_pure_val, scanBlocksM_val, hs]
    exact ⟨⟨next, none, none⟩, rfl, rfl, fun h => by omega, fun _ => rfl, fun h => by omega⟩
  · simp only [h34, ↓reduceIte] at hs ⊢
    by_cases h27 : r = 27
    · simp only [h27, ↓reduceIte] at hs ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨_, hguard, adv, hadv, hres⟩ := hs
      have hpres : ∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
          Exchange.Strict.Sequential.presentHash z d [1, i.val.toUInt8, n.toUInt8] = true := by
        simp only [guard] at hguard; split_ifs at hguard with hp; exact hp
      unfold squeezeRow27M
      simp only [bind_val, octetsM_val, tabM_val, tickCmp]
      have hall : allTrue (fun i : Fin 3 => allTrue (fun n : Fin 16 =>
          (if n.val ≤ (stops.outside i).val then do
            let h ← ByteTrie.lookupM (Exchange.octets d ++ [1, i.val.toUInt8, n.val.toUInt8])
              (indexByteTraceM z).val.fwd
            tickCmp 1
            CostM.pure h.isSome
          else CostM.pure true).val)) = true := by
        rw [allTrue_eq_true]; intro i; rw [allTrue_eq_true]; intro n
        split_ifs with hle
        · simp only [bind_val, mk_pure_val, tickCmp]
          rw [indexByteTraceM_fwd_eq_lookup z (Exchange.octets d ++ [1, i.val.toUInt8, n.val.toUInt8])
            (by simp [Exchange.octets, maxTranscriptQueryBytes])]
          exact hpres i n.val hle
        · rfl
      split_ifs with h_all
      · simp only [bind_val]
        have hadv_eq : (ByteTrie.lookupM
            (Exchange.octets d ++ (2 :: List.ofFn fun i : Fin 3 => (stops.outside i).val.toUInt8))
            (indexByteTraceM z).val.fwd).val = some adv := by
          rw [indexByteTraceM_fwd_eq_lookup z
            (Exchange.octets d ++ (2 :: List.ofFn fun i : Fin 3 => (stops.outside i).val.toUInt8))
            (by simp [Exchange.octets, maxTranscriptQueryBytes])]
          exact hadv
        rw [hadv_eq]
        simp only [bind_val, mk_pure_val, octetsM_val]
        have hres_eq : (ByteTrie.lookupM (Exchange.reseed ++ Exchange.octets adv)
            (indexByteTraceM z).val.fwd).val = some next := by
          rw [indexByteTraceM_fwd_eq_lookup z (Exchange.reseed ++ Exchange.octets adv)
            (by simp [Exchange.reseed, Exchange.octets, maxTranscriptQueryBytes]; decide)]
          exact hres
        rw [hres_eq]
        exact ⟨⟨next, none, none⟩, rfl, rfl, fun h => by omega, fun _ => rfl, fun h => by omega⟩
      · exact absurd hall h_all
    · simp only [h27, ↓reduceIte] at hs ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨_, hguard, hadv⟩ := hs
      by_cases h30 : r = 30
      · simp only [h30, ↓reduceIte] at hguard ⊢
        have hpres : ∀ i : Fin 29, ∀ j : Fin 2,
            Exchange.Strict.Sequential.presentHash z d [1, (i.val + 1).toUInt8, j.val.toUInt8] = true := by
          simp only [guard] at hguard; split_ifs at hguard with hp; exact hp
        unfold squeezeRow30M
        simp only [bind_val, octetsM_val, tabM_val, tickCmp]
        have hok : allTrue (fun k : Fin 58 =>
            ((ByteTrie.lookupM (Exchange.octets d ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8])
              (indexByteTraceM z).val.fwd).val).isSome) = true := by
          rw [allTrue_eq_true]; intro k
          rw [indexByteTraceM_fwd_eq_lookup z
            (Exchange.octets d ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8])
            (by simp [Exchange.octets, maxTranscriptQueryBytes])]
          exact hpres ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
        rw [dite_eq_left_of_eq_true (eq_true hok)]
        simp only [bind_val, mk_pure_val]
        have hadv_eq : (ByteTrie.lookupM (Exchange.octets d ++ [2])
            (indexByteTraceM z).val.fwd).val = some next := by
          rw [indexByteTraceM_fwd_eq_lookup z (Exchange.octets d ++ [2])
            (by simp [Exchange.octets, maxTranscriptQueryBytes])]
          exact hadv
        rw [hadv_eq]
        refine ⟨⟨next, some fun k => (ByteTrie.lookupM _ _).val.get ((allTrue_eq_true _).mp hok k), none⟩,
          rfl, rfl, fun _ => ⟨_, rfl, fun k => ?_⟩, fun h => absurd rfl h, fun h => by omega⟩
        have hlk := indexByteTraceM_fwd_eq_lookup z
          (Exchange.octets d ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8])
          (by simp [Exchange.octets, maxTranscriptQueryBytes])
        rw [← hlk]
        exact (Option.some_get ((allTrue_eq_true _).mp hok k)).symm
      · simp only [h30, ↓reduceIte] at hguard ⊢
        by_cases h3233 : r = 32 ∨ r = 33
        · simp only [h3233, ↓reduceIte] at hguard ⊢
          have hpres : ∀ j : Fin 2,
              Exchange.Strict.Sequential.presentHash z d [1, j.val.toUInt8] = true := by
            simp only [guard] at hguard; split_ifs at hguard with hp; exact hp
          unfold squeezeRow3233M
          simp only [bind_val, octetsM_val, tabM_val, tickCmp]
          have hok : allTrue (fun j : Fin 2 =>
              ((ByteTrie.lookupM (Exchange.octets d ++ [1, j.val.toUInt8])
                (indexByteTraceM z).val.fwd).val).isSome) = true := by
            rw [allTrue_eq_true]; intro j
            rw [indexByteTraceM_fwd_eq_lookup z (Exchange.octets d ++ [1, j.val.toUInt8])
              (by simp [Exchange.octets, maxTranscriptQueryBytes])]
            exact hpres j
          rw [dite_eq_left_of_eq_true (eq_true hok)]
          simp only [bind_val, mk_pure_val]
          have hadv_eq : (ByteTrie.lookupM (Exchange.octets d ++ [2])
              (indexByteTraceM z).val.fwd).val = some next := by
            rw [indexByteTraceM_fwd_eq_lookup z (Exchange.octets d ++ [2])
              (by simp [Exchange.octets, maxTranscriptQueryBytes])]
            exact hadv
          rw [hadv_eq]
          refine ⟨⟨next, none, some fun j => (ByteTrie.lookupM _ _).val.get ((allTrue_eq_true _).mp hok j)⟩,
            rfl, rfl, fun h => False.elim h, fun _ => rfl, fun _ => ⟨_, rfl, fun j => ?_⟩⟩
          have hlk := indexByteTraceM_fwd_eq_lookup z
            (Exchange.octets d ++ [1, j.val.toUInt8])
            (by simp [Exchange.octets, maxTranscriptQueryBytes])
          rw [← hlk]
          exact (Option.some_get ((allTrue_eq_true _).mp hok j)).symm
        · simp only [h3233, ↓reduceIte] at hguard ⊢
          have hpres : Exchange.Strict.Sequential.presentHash z d [1] = true := by
            simp only [guard] at hguard; split_ifs at hguard with hp; exact hp
          unfold squeezeRowOtherM
          simp only [bind_val, octetsM_val, tickCmp]
          have h1 : (ByteTrie.lookupM (Exchange.octets d ++ [1])
              (indexByteTraceM z).val.fwd).val = z.lookup (Exchange.octets d ++ [1]) :=
            indexByteTraceM_fwd_eq_lookup z (Exchange.octets d ++ [1])
              (by simp [Exchange.octets, maxTranscriptQueryBytes])
          rw [h1]
          obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.mp hpres
          rw [hy1]
          simp only [bind_val, mk_pure_val]
          have hadv_eq : (ByteTrie.lookupM (Exchange.octets d ++ [2])
              (indexByteTraceM z).val.fwd).val = some next := by
            rw [indexByteTraceM_fwd_eq_lookup z (Exchange.octets d ++ [2])
              (by simp [Exchange.octets, maxTranscriptQueryBytes])]
            exact hadv
          rw [hadv_eq]
          exact ⟨⟨next, none, none⟩, rfl, rfl, fun h => False.elim h, fun _ => rfl, fun h => False.elim h⟩

/-! ### Part 4: Full 41-row metered transcript replay `replayByteTranscriptM` -/

/-- State carried across the 41 transcript rows inside `CostM`. -/
structure ReplayAcc where
  state      : Digest
  secondAns  : Digest
  foldedAns  : Digest
  affineDigs : Fin 58 → Digest
  fold0Digs  : Fin 2 → Digest
  fold1Digs  : Fin 2 → Digest

/-- Extracted roots and opening challenges produced functionally inside `CostM`. -/
structure ExtractedTranscript where
  roots      : RootDigests
  finalCoeff : Fin 64 → G10
  gCoeff     : Fin 29 → G10
  alpha0     : G10
  alpha1     : G10

def updateReplayAcc (acc : ReplayAcc) (r : ℕ) (absorbed : Digest) (out : SqueezeOut) : ReplayAcc where
  state      := out.next
  secondAns  := if r = 4 then absorbed else acc.secondAns
  foldedAns  := if r = 33 then absorbed else acc.foldedAns
  affineDigs := match out.affineDigs with | some a => a | none => acc.affineDigs
  fold0Digs  := if r = 32 then (match out.foldDigs with | some fd => fd | none => acc.fold0Digs)
                else acc.fold0Digs
  fold1Digs  := if r = 33 then (match out.foldDigs with | some fd => fd | none => acc.fold1Digs)
                else acc.fold1Digs

/-- Metered execution of one transcript row `r` against `fwd : ByteTrie Digest`. -/
noncomputable def replayRowM (fwd : ByteTrie Digest) (x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) (acc : ReplayAcc) (r : ℕ) :
    CostM (Option ReplayAcc) := do
  match ← frameBytesM x claims r with
  | none => CostM.pure none
  | some f => do
    let st ← octetsM acc.state
    match ← ByteTrie.lookupM (st ++ f) fwd with
    | none => CostM.pure none
    | some absorbed => do
      let sq ← squeezeRowExtractM fwd stops r absorbed
      CostM.pure (sq.map fun out => updateReplayAcc acc r absorbed out)

def replayRowMaxCost : OpCost :=
  frameRowMaxCost + octetsCost + (maxTranscriptQueryBytes • ByteTrie.stepCost + OpCost.ofRead 1) +
  squeezeRowMaxCost

theorem replayRowMaxCost_exact :
    replayRowMaxCost = ⟨1920, 2208, 0, 1396, 10158, 4798⟩ ∧
    replayRowMaxCost.total = 20480 :=
  ⟨rfl, rfl⟩

theorem replayRowM_cost_le (fwd : ByteTrie Digest) (x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) (acc : ReplayAcc) (r : ℕ) :
    (replayRowM fwd x claims stops acc r).cost ≤ replayRowMaxCost := by
  unfold replayRowM
  rw [bind_cost]
  have hf := frameBytesM_cost_le x claims r
  have htail :
      (match (frameBytesM x claims r).val with
       | none => CostM.pure none
       | some f => do
         let st ← octetsM acc.state
         match ← ByteTrie.lookupM (st ++ f) fwd with
         | none => CostM.pure none
         | some absorbed => do
           let sq ← squeezeRowExtractM fwd stops r absorbed
           CostM.pure (sq.map fun out => updateReplayAcc acc r absorbed out)).cost ≤
      octetsCost + (maxTranscriptQueryBytes • ByteTrie.stepCost + OpCost.ofRead 1) +
        squeezeRowMaxCost := by
    cases hfv : (frameBytesM x claims r).val with
    | none => exact OpCost.zero_le _
    | some f =>
      have hflen : f.length ≤ 2566 :=
        frameBytes_len_le x claims r f ((frameBytesM_val x claims r).symm.trans hfv)
      rw [bind_cost, octetsM_cost, bind_cost]
      have hklen : ((octetsM acc.state).val ++ f).length ≤ maxTranscriptQueryBytes := by
        rw [octetsM_val]; simp only [List.length_append, Exchange.octets, List.length_ofFn,
          maxTranscriptQueryBytes]; omega
      have hlk := OpCost.le_trans (ByteTrie.lookupM_cost_le ((octetsM acc.state).val ++ f) fwd)
        (OpCost.add_le_add (OpCost.smul_le_smul_right hklen _) (OpCost.le_refl _))
      have hsq :
          (match (ByteTrie.lookupM ((octetsM acc.state).val ++ f) fwd).val with
           | none => CostM.pure none
           | some absorbed => do
             let sq ← squeezeRowExtractM fwd stops r absorbed
             CostM.pure (sq.map fun out => updateReplayAcc acc r absorbed out)).cost ≤
          squeezeRowMaxCost := by
        cases (ByteTrie.lookupM ((octetsM acc.state).val ++ f) fwd).val with
        | none => exact OpCost.zero_le _
        | some absorbed =>
          simp only [bind_cost, mk_pure_cost, OpCost.add_zero]
          exact squeezeRowExtractM_cost_le fwd stops r absorbed
      exact OpCost.le_trans (OpCost.add_le_add (OpCost.le_refl _) (OpCost.add_le_add hlk hsq))
        (OpCost.le_refl _ |>.trans_eq (by ext <;> simp [OpCost.add_assoc]))
  exact OpCost.le_trans (OpCost.add_le_add hf htail)
    (OpCost.le_refl _ |>.trans_eq (by ext <;> simp [replayRowMaxCost, OpCost.add_assoc]))

/-- Metered fold of `replayRowM` across a list of transcript rows. -/
noncomputable def replayRowsM (fwd : ByteTrie Digest) (x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) : List ℕ → ReplayAcc → CostM (Option ReplayAcc)
  | [], acc => CostM.pure (some acc)
  | r :: rs, acc => do
    match ← replayRowM fwd x claims stops acc r with
    | none => CostM.pure none
    | some acc' => replayRowsM fwd x claims stops rs acc'

theorem replayRowsM_cost_le (fwd : ByteTrie Digest) (x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) (rs : List ℕ) (acc : ReplayAcc) :
    (replayRowsM fwd x claims stops rs acc).cost ≤ rs.length • replayRowMaxCost := by
  induction rs generalizing acc with
  | nil =>
    simp only [replayRowsM, mk_pure_cost, List.length_nil, OpCost.zero_smul]
    exact OpCost.le_refl _
  | cons r rs ih =>
    simp only [replayRowsM, bind_cost, List.length_cons, OpCost.succ_smul]
    have h1 := replayRowM_cost_le fwd x claims stops acc r
    have h2 :
        (match (replayRowM fwd x claims stops acc r).val with
         | none => CostM.pure none
         | some acc' => replayRowsM fwd x claims stops rs acc').cost ≤ rs.length • replayRowMaxCost := by
      cases (replayRowM fwd x claims stops acc r).val with
      | none => exact OpCost.zero_le _
      | some acc' => exact ih acc'
    exact OpCost.le_trans (OpCost.add_le_add h1 h2)
      (OpCost.le_refl _ |>.trans_eq (by ext <;> simp <;> omega))

/-- Final decoding of the extracted roots, final polynomial, and opening challenges. -/
noncomputable def finalizeExtractedM (x : Exchange.Bytes) (firstDigest init : Digest)
    (acc : ReplayAcc) : CostM ExtractedTranscript := do
  let secondDigest ← digestM x 73
  let foldedDigest ← digestM x 10120
  let finalCoeff ← decodeFinalM (Exchange.Strict.Sequential.slice x 10392 2560)
  let gCoeff ← sampleAffineBatchM acc.affineDigs
  let alpha0 ← sampleG10M (acc.fold0Digs 0) (acc.fold0Digs 1)
  let alpha1 ← sampleG10M (acc.fold1Digs 0) (acc.fold1Digs 1)
  CostM.pure {
    roots      := ⟨firstDigest, init, secondDigest, acc.secondAns, foldedDigest, acc.foldedAns⟩
    finalCoeff := finalCoeff
    gCoeff     := gCoeff
    alpha0     := alpha0
    alpha1     := alpha1
  }

def finalizeExtractedCost : OpCost :=
  2 • digestCost + decodeFinalCost + 29 • sampleG10Cost + 2 • sampleG10Cost

theorem finalizeExtractedM_cost (x : Exchange.Bytes) (firstDigest init : Digest) (acc : ReplayAcc) :
    (finalizeExtractedM x firstDigest init acc).cost = finalizeExtractedCost := by
  simp only [finalizeExtractedM, bind_cost, mk_pure_cost, digestM_cost, decodeFinalM_cost,
    sampleAffineBatchM_cost, sampleG10M_cost, OpCost.add_zero]
  rfl

/-- **Functional metered transcript replay and digest extraction inside `CostM`.** -/
noncomputable def replayByteTranscriptM (fwd : ByteTrie Digest)
    (pubBytes x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops) :
    CostM (Option ExtractedTranscript) := do
  let fmt ← checkFormatM pubBytes x
  if !fmt then CostM.pure none
  else do
    let firstDigest ← digestM x 16
    tickRead 2037
    let key0 := Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32
    match ← ByteTrie.lookupM key0 fwd with
    | none => CostM.pure none
    | some init => do
      let initAcc : ReplayAcc := ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
      match ← replayRowsM fwd x claims stops Exchange.Strict.Sequential.rows initAcc with
      | none => CostM.pure none
      | some acc => do
        let res ← finalizeExtractedM x firstDigest init acc
        CostM.pure (some res)

/-- Exact per-submission upper bound for `replayByteTranscriptM` (`906,038` ops). -/
def replayByteTranscriptCost : OpCost :=
  checkFormatCost + digestCost + OpCost.ofRead 2037 +
  (2139 • ByteTrie.stepCost + OpCost.ofRead 1) +
  41 • replayRowMaxCost + finalizeExtractedCost

theorem replayByteTranscriptCost_exact :
    replayByteTranscriptCost = ⟨94147, 106017, 0, 66194, 440905, 198857⟩ ∧
    replayByteTranscriptCost.fieldOps = 200164 ∧
    replayByteTranscriptCost.total = 906120 :=
  ⟨rfl, rfl, rfl⟩

private theorem rows_length : Exchange.Strict.Sequential.rows.length = 41 := by decide

theorem replayByteTranscriptM_cost_le (fwd : ByteTrie Digest)
    (pubBytes x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops) :
    (replayByteTranscriptM fwd pubBytes x claims stops).cost ≤ replayByteTranscriptCost := by
  unfold replayByteTranscriptM
  rw [bind_cost, checkFormatM_cost]
  by_cases hf : (checkFormatM pubBytes x).val = true
  · have hnf : (!(checkFormatM pubBytes x).val) = false := by simp [hf]
    rw [hnf]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_cost, digestM_cost, tickRead]
    have ⟨hpub, hform⟩ := (checkFormatM_val_eq_true pubBytes x).mp hf
    have hkey0_len : (Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32).length = 2139 := by
      have hhd : Exchange.header.length = 70 := by decide
      have hsl : (Exchange.Strict.Sequential.slice x 16 32).length = 32 := by
        simp [Exchange.Strict.Sequential.slice, hform.1]
      simp only [List.length_append, hhd, hpub, hsl]
    have hlk := ByteTrie.lookupM_cost_le
      (Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32) fwd
    rw [hkey0_len] at hlk
    have hafter :
        (match (ByteTrie.lookupM (Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32) fwd).val with
         | none => CostM.pure none
         | some init => do
           let initAcc : ReplayAcc := ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
           match ← replayRowsM fwd x claims stops Exchange.Strict.Sequential.rows initAcc with
           | none => CostM.pure none
           | some acc => do
             let res ← finalizeExtractedM x (digestM x 16).val init acc
             CostM.pure (some res)).cost ≤
        41 • replayRowMaxCost + finalizeExtractedCost := by
      cases (ByteTrie.lookupM _ fwd).val with
      | none => exact OpCost.zero_le _
      | some init =>
        rw [bind_cost]
        have hrows := replayRowsM_cost_le fwd x claims stops Exchange.Strict.Sequential.rows
          ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
        rw [rows_length] at hrows
        have hfin :
            (match (replayRowsM fwd x claims stops Exchange.Strict.Sequential.rows
                ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩).val with
             | none => CostM.pure none
             | some acc => do
               let res ← finalizeExtractedM x (digestM x 16).val init acc
               CostM.pure (some res)).cost ≤ finalizeExtractedCost := by
          cases (replayRowsM fwd x claims stops Exchange.Strict.Sequential.rows
              ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩).val with
          | none => exact OpCost.zero_le _
          | some acc =>
            simp only [bind_cost, mk_pure_cost, finalizeExtractedM_cost, OpCost.add_zero]
            exact OpCost.le_refl _
        exact OpCost.add_le_add hrows hfin
    have htot := OpCost.add_le_add (OpCost.le_refl checkFormatCost)
      (OpCost.add_le_add (OpCost.le_refl digestCost)
        (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 2037))
          (OpCost.add_le_add hlk hafter)))
    exact OpCost.le_trans htot (OpCost.le_refl _ |>.trans_eq (by
      ext <;> simp [replayByteTranscriptCost, OpCost.add_assoc]))
  · have hnf : (!(checkFormatM pubBytes x).val) = true := by
      cases h : (checkFormatM pubBytes x).val <;> simp_all
    rw [hnf]
    simp only [↓reduceIte, mk_pure_cost, OpCost.add_zero]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Part 5: Fold tracking lemmas for `replayRowsM` -/

theorem replayRowsM_append (fwd : ByteTrie Digest) (x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) (rs₁ rs₂ : List ℕ) (acc : ReplayAcc) :
    (replayRowsM fwd x claims stops (rs₁ ++ rs₂) acc).val =
      (replayRowsM fwd x claims stops rs₁ acc).val.bind fun acc' =>
        (replayRowsM fwd x claims stops rs₂ acc').val := by
  induction rs₁ generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, replayRowsM, bind_val]
    cases (replayRowM fwd x claims stops acc r).val with
    | none => rfl
    | some acc' => exact ih acc'

theorem replayRowM_of_step {Q : ℕ} (z : Exchange.Trace) (b : Exchange.Strict.Script Q)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops)
    (acc : ReplayAcc) (r : ℕ) (next : Digest)
    (hstep : Exchange.Strict.Sequential.step z b x claims stops acc.state r = some next) :
    ∃ (f : Exchange.Bytes) (v : Digest) (_out : SqueezeOut) (acc' : ReplayAcc),
      Exchange.Strict.Sequential.frameBytes x claims r = some f ∧
      z.lookup (Exchange.octets acc.state ++ f) = some v ∧
      (replayRowM (indexByteTraceM z).val.fwd x claims stops acc r).val = some acc' ∧
      acc'.state = next ∧
      (r = 4 → acc'.secondAns = v) ∧
      (r ≠ 4 → acc'.secondAns = acc.secondAns) ∧
      (r = 33 → acc'.foldedAns = v) ∧
      (r ≠ 33 → acc'.foldedAns = acc.foldedAns) ∧
      (r = 30 → ∀ k : Fin 58,
        z.lookup (Exchange.octets v ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) =
          some (acc'.affineDigs k)) ∧
      (r ≠ 30 → acc'.affineDigs = acc.affineDigs) ∧
      (r = 32 → ∀ j : Fin 2,
        z.lookup (Exchange.octets v ++ [1, j.val.toUInt8]) = some (acc'.fold0Digs j)) ∧
      (r ≠ 32 → acc'.fold0Digs = acc.fold0Digs) ∧
      (r = 33 → ∀ j : Fin 2,
        z.lookup (Exchange.octets v ++ [1, j.val.toUInt8]) = some (acc'.fold1Digs j)) ∧
      (r ≠ 33 → acc'.fold1Digs = acc.fold1Digs) := by
  obtain ⟨f, v, hf, _, hv, hsq⟩ := Exchange.Strict.Sequential.absorbedBefore z b x claims stops hstep
  obtain ⟨out, hout, hnext, h30, h30n, h3233⟩ := squeezeRowExtractM_of_squeezeRow z stops r v next hsq
  have hflen := frameBytes_len_le x claims r f hf
  have hlk : (ByteTrie.lookupM (Exchange.octets acc.state ++ f)
      (indexByteTraceM z).val.fwd).val = some v := by
    rw [indexByteTraceM_fwd_eq_lookup z _ (by
      simp only [List.length_append, Exchange.octets, List.length_ofFn, maxTranscriptQueryBytes]
      omega)]
    exact hv
  have hrow : (replayRowM (indexByteTraceM z).val.fwd x claims stops acc r).val =
      some (updateReplayAcc acc r v out) := by
    unfold replayRowM
    rw [bind_val, frameBytesM_val, hf]
    simp only [bind_val, octetsM_val, hlk, hout, mk_pure_val, Option.map_some]
  refine ⟨f, v, out, updateReplayAcc acc r v out, hf, hv, hrow, hnext,
    fun h => by simp only [updateReplayAcc, h, ↓reduceIte],
    fun h => by simp only [updateReplayAcc, h, ↓reduceIte],
    fun h => by simp only [updateReplayAcc, h, ↓reduceIte],
    fun h => by simp only [updateReplayAcc, h, ↓reduceIte],
    fun h => by obtain ⟨aff, haff, hspec⟩ := h30 h; simp only [updateReplayAcc, haff]; exact hspec,
    fun h => by simp only [updateReplayAcc, h30n h],
    fun h => by obtain ⟨fd, hfd, hspec⟩ := h3233 (Or.inl h); simp only [updateReplayAcc, h, ↓reduceIte, hfd]; exact hspec,
    fun h => by simp only [updateReplayAcc, h, ↓reduceIte],
    fun h => by obtain ⟨fd, hfd, hspec⟩ := h3233 (Or.inr h); simp only [updateReplayAcc, h, ↓reduceIte, hfd]; exact hspec,
    fun h => by simp only [updateReplayAcc, h, ↓reduceIte]⟩

theorem replayRowsM_of_foldlM {Q : ℕ} (z : Exchange.Trace) (b : Exchange.Strict.Script Q)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops)
    (rs : List ℕ) (acc : ReplayAcc) (d_end : Digest)
    (hfold : rs.foldlM (Exchange.Strict.Sequential.step z b x claims stops) acc.state = some d_end) :
    ∃ acc' : ReplayAcc,
      (replayRowsM (indexByteTraceM z).val.fwd x claims stops rs acc).val = some acc' ∧
      acc'.state = d_end ∧
      (4 ∉ rs → acc'.secondAns = acc.secondAns) ∧
      (33 ∉ rs → acc'.foldedAns = acc.foldedAns) ∧
      (30 ∉ rs → acc'.affineDigs = acc.affineDigs) ∧
      (32 ∉ rs → acc'.fold0Digs = acc.fold0Digs) ∧
      (33 ∉ rs → acc'.fold1Digs = acc.fold1Digs) := by
  induction rs generalizing acc with
  | nil =>
    simp only [List.foldlM_nil] at hfold
    exact ⟨acc, rfl, Option.some.inj hfold, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons r rs ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
    obtain ⟨nxt, hstep, hrest⟩ := hfold
    obtain ⟨_, _, _, acc1, _, _, hrow, hst1, _, h4n, _, h33n, _, h30n, _, h32n, _, h33fn⟩ :=
      replayRowM_of_step z b x claims stops acc r nxt hstep
    rw [← hst1] at hrest
    obtain ⟨acc', hrows', hst', hp4, hp33, hp30, hp32, hp33f⟩ := ih acc1 hrest
    refine ⟨acc', ?_, hst',
      fun h => (hp4 (fun hm => h (List.mem_cons_of_mem r hm))).trans (h4n (fun he => h (he ▸ List.mem_cons_self))),
      fun h => (hp33 (fun hm => h (List.mem_cons_of_mem r hm))).trans (h33n (fun he => h (he ▸ List.mem_cons_self))),
      fun h => (hp30 (fun hm => h (List.mem_cons_of_mem r hm))).trans (h30n (fun he => h (he ▸ List.mem_cons_self))),
      fun h => (hp32 (fun hm => h (List.mem_cons_of_mem r hm))).trans (h32n (fun he => h (he ▸ List.mem_cons_self))),
      fun h => (hp33f (fun hm => h (List.mem_cons_of_mem r hm))).trans (h33fn (fun he => h (he ▸ List.mem_cons_self)))⟩
    simp only [replayRowsM, bind_val, hrow, hrows']

#print axioms checkFormatM_cost
#print axioms checkFormatM_val_eq_true
#print axioms frameBytesM_cost_le
#print axioms frameBytesM_val
#print axioms scanBlocksM_cost_le
#print axioms scanBlocksM_val
#print axioms squeezeRowExtractM_cost_le
#print axioms squeezeRowExtractM_of_squeezeRow
#print axioms replayRowM_cost_le
#print axioms replayRowsM_cost_le
#print axioms replayByteTranscriptCost_exact
#print axioms replayByteTranscriptM_cost_le
#print axioms replayRowsM_of_foldlM

end V2.Cost3
