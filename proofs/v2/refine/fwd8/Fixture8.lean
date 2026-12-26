import fwd8.RealOrder8

/-!
The last 420 bytes contain five inverse hints per queried fibre. The first
coordinate suffices to identify the fibre because the line nodes are distinct.
The frozen V2-PIN-5 withdrawal (`ae8c6915...`, `ASPIS5F5`, byte-identical to
`b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin`) is represented as
a structured concatenation of its 14 sized wire segments (storing each word
array and sibling table as a single little-endian `Nat` literal, with `octets`
for 32-byte digests/salts/siblings and `encoded` for canonical M31 words).
`proofBytes37_eq_fixture` proves inside Lean (via `leBytes`, `MatchesAt`, and packed
32-bit canonicality masks, with no `native_decide` and no large `rfl`) that `proofBytes37`
equals `leBytes 64952 withdrawalPrefixNat ++ withdrawalTail.map Nat.toUInt8` loaded directly
from `step3_withdrawal_C1_to_C2.proof.bin`. `withdrawalHead : String` is retained as a
single string literal for existing `.olean` inspection probes;
every slice, `wordsOK`, `openingsAt`, and `format` proof reduces symbolically
in constant time.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Refine.Fwd8

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof

open V2.ZK.Honest.Trial

/-- A first-coordinate inverse determines its line node. -/
theorem line_of_inverse (i j : Line₁) (a : M)
    (hi : a * divisor i 0 = 1) (hj : a * divisor j 0 = 1) : i = j := by
  have nz : a ≠ 0 := by intro h; rw [h,zero_mul] at hi; exact zero_ne_one hi
  have e := mul_left_cancel₀ nz (hi.trans hj.symm)
  apply yNode_inj
  rw [yNode_eq_domain_node, yNode_eq_domain_node]
  exact congrArg (fun x : M => 2*x^2 - 1) e

/-- Evaluate the fibre by repeated squaring, using the verified fast power. -/
def fastPoint (n : ℕ) := powNat (128 + 512 * revNat 21 n)

section
attribute [local irreducible] Domain.power Domain.rev powNat revNat

private theorem exponent_small (n : ℕ) (h : n < 2^21) : 128 + 512*n < 2^32 := by omega

theorem fastPoint_spec (n : ℕ) : toPoint (fastPoint n) = Domain.factored n := by
  unfold fastPoint
  refine (powNat_sound _ (exponent_small _ (revNat_lt 21 n))).trans ?_
  rw [revNat_eq, Domain.tables, Domain.direct]
attribute [local irreducible] fastPoint

private theorem projected {a : ℕ × ℕ} {b : Domain.Point} (h : toPoint a = b) :
    (a.1 : M) = b.1 := congrArg Prod.fst h

private theorem d_zero (i : Line₁) : divisor i 0 = (Domain.factored (Exchange.line i).val).1 := rfl

theorem firstCoord_spec (i : Line₁) :
    ((fastPoint (Exchange.line i).val).1 : M) = divisor i 0 := by
  exact (projected (fastPoint_spec (Exchange.line i).val)).trans (d_zero i).symm

private theorem inv_mod (a b : ℕ) (e : a * b % pNat = 1) : (a : M) * (b : M) = 1 := by
  have h := congrArg (fun n : ℕ => (n : M)) e
  change ((a * b % p : ℕ) : ZMod p) = _ at h
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
  exact h

theorem coord_inverse (i : Line₁) (a : ℕ)
    (e : a * (fastPoint (Exchange.line i).val).1 % pNat = 1) :
    (a : M) * divisor i 0 = 1 := by
  exact (congrArg (fun x : M => (a : M) * x) (firstCoord_spec i).symm).trans (inv_mod _ _ e)
end

#print axioms line_of_inverse
#print axioms firstCoord_spec
#print axioms coord_inverse

/-! ### Compact symbolic byte builders for the frozen V2-PIN-5 withdrawal (`ae8c6915`) -/

/-- Construct a `Digest` from a 256-bit little-endian integer. -/
def mkDigest (n : ℕ) : Digest := ⟨n % 2 ^ 256, Nat.mod_lt _ (by decide)⟩

/-- Extract the `k`-th little-endian 32-bit word from a packed integer `x`. -/
def wordAt (x k : ℕ) : ℕ := (x >>> (32 * k)) % 2 ^ 32

/-- Extract the `k`-th little-endian 256-bit digest from a packed integer `x`. -/
def digAt (x k : ℕ) : Digest := mkDigest (x >>> (256 * k))

/-- Serialize `n` bytes of canonical M31 words (`< p`) in little-endian 4-byte lanes. -/
def encoded (n : ℕ) (f : ℕ → ℕ) : Bytes :=
  List.ofFn fun i : Fin n => ((f (i.val / 4) % pNat) >>> (8 * (i.val % 4))).toUInt8

theorem encoded_length (n : ℕ) (f : ℕ → ℕ) : (encoded n f).length = n :=
  List.length_ofFn

private theorem toUInt8_toNat_eq (n : ℕ) : n.toUInt8.toNat = n % 256 := by
  simp [Nat.toUInt8]

theorem encoded_word {n : ℕ} (f : ℕ → ℕ) {k : ℕ} (hk : 4 * k + 3 < n) :
    Payload.word (encoded n f) (4 * k) = f k % pNat := by
  unfold Payload.word encoded
  have h0 : 4 * k < n := by omega
  have h1 : 4 * k + 1 < n := by omega
  have h2 : 4 * k + 2 < n := by omega
  simp only [List.getElem?_ofFn, h0, h1, h2, hk, ↓reduceDIte, Option.getD_some,
    Nat.mul_div_right _ (by decide : 0 < 4),
    show (4 * k + 1) / 4 = k by omega,
    show (4 * k + 2) / 4 = k by omega,
    show (4 * k + 3) / 4 = k by omega,
    show (4 * k) % 4 = 0 by omega,
    show (4 * k + 1) % 4 = 1 by omega,
    show (4 * k + 2) % 4 = 2 by omega,
    show (4 * k + 3) % 4 = 3 by omega,
    toUInt8_toNat_eq, Nat.shiftRight_eq_div_pow]
  have hlt : f k % pNat < 2 ^ 31 :=
    Nat.lt_trans (Nat.mod_lt _ (by unfold pNat; decide)) (by unfold pNat; decide)
  generalize f k % pNat = v at hlt ⊢
  omega

theorem encoded_wordsOK {n : ℕ} (h4 : n % 4 = 0) (f : ℕ → ℕ) :
    wordsOK (encoded n f) n := by
  refine ⟨encoded_length n f, fun i hi => ?_⟩
  rw [encoded_word f (by omega)]
  have hlt := Nat.mod_lt (f i) (by unfold pNat; decide : 0 < pNat)
  have hp : pNat = p := by unfold pNat p; decide
  omega

theorem octets_length' (d : Digest) : (octets d).length = 32 := List.length_ofFn

theorem slice_append_mid (a b c : Bytes) {off len : ℕ}
    (ha : a.length = off) (hb : b.length = len) :
    slice (a ++ b ++ c) off len = b := by
  unfold slice
  rw [List.append_assoc, List.drop_left' ha, List.take_left' hb]

/-- `octets (mkDigest n)` matches little-endian 32-byte unpacking of `n % 2^256`. -/
theorem octets_mkDigest_eq (n : ℕ) :
    octets (mkDigest n) = List.ofFn fun i : Fin 32 => ((n % 2 ^ 256) >>> (8 * i.val)).toUInt8 := by
  have hsum : (finFunctionFinEquiv (m := 256) (n := 32))
      (fun i : Fin 32 => ⟨((n % 2 ^ 256) / 256 ^ i.val) % 256, Nat.mod_lt _ (by decide)⟩) = mkDigest n := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply]
    change (∑ i : Fin 32, (((n % 2 ^ 256) / 256 ^ i.val) % 256) * 256 ^ i.val) = n % 2 ^ 256
    have hrec : ∀ k m, (∑ i : Fin k, ((m / 256 ^ i.val) % 256) * 256 ^ i.val) = m % 256 ^ k := by
      intro k; induction k with
      | zero => intro m; simp [Nat.mod_one]
      | succ k ih =>
        intro m
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih m]
        have hmod : m % 256 ^ (k + 1) = m % 256 ^ k + 256 ^ k * ((m / 256 ^ k) % 256) := by
          rw [pow_succ, Nat.mod_mul]
        rw [hmod, Nat.mul_comm]
    have h32 := hrec 32 (n % 2 ^ 256)
    have hpow : (256 : ℕ) ^ 32 = 2 ^ 256 := by decide
    rw [hpow, Nat.mod_mod] at h32
    exact h32
  have hsymm : (finFunctionFinEquiv (m := 256) (n := 32)).symm (mkDigest n) =
      fun i : Fin 32 => ⟨((n % 2 ^ 256) / 256 ^ i.val) % 256, Nat.mod_lt _ (by decide)⟩ := by
    rw [← hsum]; exact Equiv.symm_apply_apply (finFunctionFinEquiv (m := 256) (n := 32)) _
  unfold octets
  congr 1; funext i
  rw [hsymm]
  apply UInt8.toNat_inj.mp
  simp only [toUInt8_toNat_eq, Nat.shiftRight_eq_div_pow,
    show 2 ^ (8 * i.val) = 256 ^ i.val by rw [pow_mul]; rfl]
  rw [Nat.mod_mod]

theorem octets_mkDigest_zero : octets (mkDigest 0) = List.replicate 32 0 := by
  rw [octets_mkDigest_eq 0]
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_replicate]
  intro i hi _
  simp only [List.getElem_ofFn, List.getElem_replicate, Nat.zero_mod, Nat.zero_shiftRight]
  rfl

/- Read the exact frozen V2-PIN-5 withdrawal binary
   (`b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin`, SHA-256 `ae8c6915...`,
   `ASPIS5F5`) at elaboration. Emit `withdrawalHead` as the full 64,952-char literal and pack
   each of the 14 wire segments into a compact `Nat` literal (~135 `Expr.lit` nodes total). -/
open Lean Elab Command in
run_cmd do
  let file := ((System.FilePath.mk (← getFileName)).parent.getD ".") / ".." / ".." / "b3replay" / "chain-fixtures" / "step3_withdrawal_C1_to_C2.proof.bin"
  let bs ← IO.FS.readBinFile file
  unless bs.size == 65372 do throwError "Unexpected withdrawal length"
  let arr := bs.data
  let rdByte (off : Nat) : Nat := (arr.getD off 0).toNat
  let rdWord (off : Nat) : Nat :=
    rdByte off + 256 * rdByte (off + 1) + 65536 * rdByte (off + 2) + 16777216 * rdByte (off + 3)
  let rdNat (off len : Nat) : Nat :=
    (List.range len).foldl (fun acc i => (acc <<< 8) + rdByte (off + len - 1 - i)) 0
  let checkSlice (off : Nat) (expected : List Nat) : Bool :=
    (List.range expected.length).all fun i => rdByte (off + i) == expected.getD i 0
  let checkWordsCanon (off count : Nat) : Bool :=
    (List.range count).all fun i => rdWord (off + 4 * i) < 2147483647
  let checkZero (off len : Nat) : Bool :=
    (List.range len).all fun i => rdByte (off + i) == 0

  -- Verify fixed frame headers, canonical words, and zero padding in place
  let okChecks :=
    ((List.range 4).all fun r => checkSlice (48 + 5 * r) [0, 0, 0, 0, 0]) &&
    checkSlice 68 [1, 32, 0, 0, 0] &&
    ((List.range 11).all fun r => checkSlice (105 + 5 * r) [0, 0, 0, 0, 0]) &&
    checkSlice 160 [2, 20, 0, 0, 0] &&
    checkWordsCanon 165 5 &&
    ((List.range 10).all fun r => checkSlice (185 + 545 * r) [2, 28, 2, 0, 0] && checkWordsCanon (190 + 545 * r) 135) &&
    checkSlice 5635 [3, 96, 9, 0, 0] &&
    checkWordsCanon 5640 600 &&
    checkWordsCanon 8040 450 &&
    checkWordsCanon 9840 10 &&
    checkWordsCanon 9880 60 &&
    checkWordsCanon 10152 60 &&
    checkWordsCanon 10392 640 &&
    ((List.range 21).all fun k => checkWordsCanon (12952 + 928 * k) 168 && checkWordsCanon (12952 + 928 * k + 736) 40) &&
    checkZero (32440 + 32 * 330) (32 * 17) &&
    checkZero (43544 + 32 * 330) (32 * 17) &&
    checkZero (54648 + 32 * 290) (32 * 17) &&
    ((List.range 6).all fun r => checkWordsCanon (64472 + 80 * r) 20)
  unless okChecks do throwError "Structured format check failed on step3_withdrawal_C1_to_C2.proof.bin"

  let magic16 := (bs.extract 0 16).data.toList.map UInt8.toNat
  let text := String.ofList ((bs.extract 0 64952).data.toList.map fun x => Char.ofNat x.toNat)
  let prefixNat := rdNat 0 64952
  let root0 := rdNat 16 32
  let root1 := rdNat 73 32
  let semTotalNat := rdNat 165 20
  let semRoundsNat := (List.range 10).map fun r => rdNat (190 + 545 * r) 540
  let semAnswersNat := rdNat 5640 2400
  let oodAnswersNat := rdNat 8040 1800
  let g0Nat := rdNat 9840 40
  let fold1Nat := rdNat 9880 240
  let root2 := rdNat 10120 32
  let fold2Nat := rdNat 10152 240
  let finalTableNat := rdNat 10392 2560
  let openBaseNat := (List.range 21).map fun k => rdNat (12952 + 928 * k) 672
  let openSalt0 := (List.range 21).map fun k => rdNat (12952 + 928 * k + 672) 32
  let openSalt1 := (List.range 21).map fun k => rdNat (12952 + 928 * k + 704) 32
  let openFoldNat := (List.range 21).map fun k => rdNat (12952 + 928 * k + 736) 160
  let openSalt2 := (List.range 21).map fun k => rdNat (12952 + 928 * k + 896) 32
  let sib0_0 := (List.range 128).map fun k => rdNat (32440 + 32 * k) 32
  let sib0_1 := (List.range 128).map fun k => rdNat (32440 + 32 * (128 + k)) 32
  let sib0_2 := (List.range 74).map fun k => rdNat (32440 + 32 * (256 + k)) 32
  let sib1_0 := (List.range 128).map fun k => rdNat (43544 + 32 * k) 32
  let sib1_1 := (List.range 128).map fun k => rdNat (43544 + 32 * (128 + k)) 32
  let sib1_2 := (List.range 74).map fun k => rdNat (43544 + 32 * (256 + k)) 32
  let sib2_0 := (List.range 128).map fun k => rdNat (54648 + 32 * k) 32
  let sib2_1 := (List.range 128).map fun k => rdNat (54648 + 32 * (128 + k)) 32
  let sib2_2 := (List.range 34).map fun k => rdNat (54648 + 32 * (256 + k)) 32
  let finalRoundsNat := (List.range 6).map fun r => rdNat (64472 + 80 * r) 80
  let tail := (bs.extract 64952 65372).data.toList.map UInt8.toNat

  let add (n : Name) (ty v : Expr) := liftCoreM <| addDecl <| Declaration.defnDecl
    (.mk (.mk n [] ty) v .abbrev .safe [n])
  add `V2.Refine.Fwd8.withdrawalMagic16 (toTypeExpr (List Nat)) (toExpr magic16)
  add `V2.Refine.Fwd8.withdrawalHead (mkConst ``String) (mkStrLit text)
  add `V2.Refine.Fwd8.withdrawalPrefixNat (mkConst ``Nat) (mkNatLit prefixNat)
  add `V2.Refine.Fwd8.withdrawalRoot0 (mkConst ``Nat) (mkNatLit root0)
  add `V2.Refine.Fwd8.withdrawalRoot1 (mkConst ``Nat) (mkNatLit root1)
  add `V2.Refine.Fwd8.withdrawalSemTotalNat (mkConst ``Nat) (mkNatLit semTotalNat)
  add `V2.Refine.Fwd8.withdrawalSemRoundsNat (toTypeExpr (List Nat)) (toExpr semRoundsNat)
  add `V2.Refine.Fwd8.withdrawalSemAnswersNat (mkConst ``Nat) (mkNatLit semAnswersNat)
  add `V2.Refine.Fwd8.withdrawalOodAnswersNat (mkConst ``Nat) (mkNatLit oodAnswersNat)
  add `V2.Refine.Fwd8.withdrawalG0Nat (mkConst ``Nat) (mkNatLit g0Nat)
  add `V2.Refine.Fwd8.withdrawalFold1Nat (mkConst ``Nat) (mkNatLit fold1Nat)
  add `V2.Refine.Fwd8.withdrawalRoot2 (mkConst ``Nat) (mkNatLit root2)
  add `V2.Refine.Fwd8.withdrawalFold2Nat (mkConst ``Nat) (mkNatLit fold2Nat)
  add `V2.Refine.Fwd8.withdrawalFinalTableNat (mkConst ``Nat) (mkNatLit finalTableNat)
  add `V2.Refine.Fwd8.withdrawalOpenBaseNat (toTypeExpr (List Nat)) (toExpr openBaseNat)
  add `V2.Refine.Fwd8.withdrawalOpenSalt0 (toTypeExpr (List Nat)) (toExpr openSalt0)
  add `V2.Refine.Fwd8.withdrawalOpenSalt1 (toTypeExpr (List Nat)) (toExpr openSalt1)
  add `V2.Refine.Fwd8.withdrawalOpenFoldNat (toTypeExpr (List Nat)) (toExpr openFoldNat)
  add `V2.Refine.Fwd8.withdrawalOpenSalt2 (toTypeExpr (List Nat)) (toExpr openSalt2)
  add `V2.Refine.Fwd8.withdrawalSib0_0 (toTypeExpr (List Nat)) (toExpr sib0_0)
  add `V2.Refine.Fwd8.withdrawalSib0_1 (toTypeExpr (List Nat)) (toExpr sib0_1)
  add `V2.Refine.Fwd8.withdrawalSib0_2 (toTypeExpr (List Nat)) (toExpr sib0_2)
  add `V2.Refine.Fwd8.withdrawalSib1_0 (toTypeExpr (List Nat)) (toExpr sib1_0)
  add `V2.Refine.Fwd8.withdrawalSib1_1 (toTypeExpr (List Nat)) (toExpr sib1_1)
  add `V2.Refine.Fwd8.withdrawalSib1_2 (toTypeExpr (List Nat)) (toExpr sib1_2)
  add `V2.Refine.Fwd8.withdrawalSib2_0 (toTypeExpr (List Nat)) (toExpr sib2_0)
  add `V2.Refine.Fwd8.withdrawalSib2_1 (toTypeExpr (List Nat)) (toExpr sib2_1)
  add `V2.Refine.Fwd8.withdrawalSib2_2 (toTypeExpr (List Nat)) (toExpr sib2_2)
  add `V2.Refine.Fwd8.withdrawalFinalRoundsNat (toTypeExpr (List Nat)) (toExpr finalRoundsNat)
  add `V2.Refine.Fwd8.withdrawalTail (toTypeExpr (List Nat)) (toExpr tail)

/-! ### Structured wire segments of `ae8c6915` (`proofBytes37`) -/

def sibAt0 (k : ℕ) : ℕ :=
  match k / 128 with
  | 0 => withdrawalSib0_0.getD (k % 128) 0
  | 1 => withdrawalSib0_1.getD (k % 128) 0
  | 2 => withdrawalSib0_2.getD (k % 128) 0
  | _ => 0

def sibAt1 (k : ℕ) : ℕ :=
  match k / 128 with
  | 0 => withdrawalSib1_0.getD (k % 128) 0
  | 1 => withdrawalSib1_1.getD (k % 128) 0
  | 2 => withdrawalSib1_2.getD (k % 128) 0
  | _ => 0

def sibAt2 (k : ℕ) : ℕ :=
  match k / 128 with
  | 0 => withdrawalSib2_0.getD (k % 128) 0
  | 1 => withdrawalSib2_1.getD (k % 128) 0
  | 2 => withdrawalSib2_2.getD (k % 128) 0
  | _ => 0

def segEmpty5 : Bytes := [0, 0, 0, 0, 0]

def segSemRound (r : Fin 10) : Bytes :=
  [2, 28, 2, 0, 0] ++ encoded 540 (wordAt (withdrawalSemRoundsNat.getD r.val 0))

def segSemBlock : Bytes :=
  (List.ofFn fun _ : Fin 4 => segEmpty5).flatten ++
  ([1, 32, 0, 0, 0] ++ octets (mkDigest withdrawalRoot1)) ++
  (List.ofFn fun _ : Fin 11 => segEmpty5).flatten ++
  ([2, 20, 0, 0, 0] ++ encoded 20 (wordAt withdrawalSemTotalNat)) ++
  (List.ofFn segSemRound).flatten ++
  ([3, 96, 9, 0, 0] ++ encoded 2400 (wordAt withdrawalSemAnswersNat))

def segOpening (k : Fin 21) : Bytes :=
  encoded 672 (wordAt (withdrawalOpenBaseNat.getD k.val 0)) ++
  octets (mkDigest (withdrawalOpenSalt0.getD k.val 0)) ++
  octets (mkDigest (withdrawalOpenSalt1.getD k.val 0)) ++
  encoded 160 (wordAt (withdrawalOpenFoldNat.getD k.val 0)) ++
  octets (mkDigest (withdrawalOpenSalt2.getD k.val 0))

def segOpenings : Bytes := (List.ofFn segOpening).flatten

def segSibs (n : ℕ) (f : ℕ → ℕ) (pad : ℕ) : Bytes :=
  (List.ofFn fun i : Fin n => octets (mkDigest (f i.val))).flatten ++
  List.replicate (32 * pad) 0

def segFinalRound (r : Fin 6) : Bytes :=
  encoded 80 (wordAt (withdrawalFinalRoundsNat.getD r.val 0))

def segFinalRounds : Bytes := (List.ofFn segFinalRound).flatten

def proofMagic16 : Bytes := withdrawalMagic16.map Nat.toUInt8

def proofBody : Bytes :=
  octets (mkDigest withdrawalRoot0) ++
  segSemBlock ++
  encoded 1800 (wordAt withdrawalOodAnswersNat) ++
  encoded 40 (wordAt withdrawalG0Nat) ++
  encoded 240 (wordAt withdrawalFold1Nat) ++
  octets (mkDigest withdrawalRoot2) ++
  encoded 240 (wordAt withdrawalFold2Nat) ++
  encoded 2560 (wordAt withdrawalFinalTableNat) ++
  segOpenings ++
  segSibs 330 sibAt0 17 ++
  segSibs 330 sibAt1 17 ++
  segSibs 290 sibAt2 17 ++
  segFinalRounds

def proofPrefix : Bytes := proofMagic16 ++ proofBody
def proofHints : Bytes := withdrawalTail.map Nat.toUInt8
def proofBytes37 : Bytes := proofPrefix ++ proofHints

theorem flatten_ofFn_const_len {α : Type} {n c : ℕ} (f : Fin n → List α)
    (hf : ∀ i, (f i).length = c) :
    (List.ofFn f).flatten.length = c * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0,
      ih (fun i => f i.succ) (fun i => hf i.succ)]
    ring

theorem segSemRound_length (r : Fin 10) : (segSemRound r).length = 545 := by
  simp only [segSemRound, List.length_append, List.length_cons, List.length_nil, encoded_length]

theorem segSemBlock_length : segSemBlock.length = 7992 := by
  have h4 : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten.length = 20 :=
    flatten_ofFn_const_len (fun _ : Fin 4 => segEmpty5) (fun _ => rfl)
  have h11 : (List.ofFn fun _ : Fin 11 => segEmpty5).flatten.length = 55 :=
    flatten_ofFn_const_len (fun _ : Fin 11 => segEmpty5) (fun _ => rfl)
  have h10 : (List.ofFn segSemRound).flatten.length = 5450 :=
    flatten_ofFn_const_len segSemRound segSemRound_length
  unfold segSemBlock
  simp only [List.length_append, h4, h11, h10, List.length_cons, List.length_nil,
    octets_length', encoded_length]

theorem segOpening_length (k : Fin 21) : (segOpening k).length = 928 := by
  simp only [segOpening, List.length_append, encoded_length, octets_length']

theorem segOpenings_length : segOpenings.length = 19488 := by
  exact flatten_ofFn_const_len segOpening segOpening_length

theorem segSibs_length (n : ℕ) (f : ℕ → ℕ) (pad : ℕ) :
    (segSibs n f pad).length = 32 * (n + pad) := by
  unfold segSibs
  rw [List.length_append, flatten_ofFn_const_len _ (fun _ => octets_length' _), List.length_replicate]
  ring

theorem segFinalRound_length (r : Fin 6) : (segFinalRound r).length = 80 :=
  encoded_length 80 _

theorem segFinalRounds_length : segFinalRounds.length = 480 :=
  flatten_ofFn_const_len segFinalRound segFinalRound_length

theorem magic16_size : proofMagic16.length = 16 := by rw [proofMagic16, List.length_map]; rfl

theorem body_size : proofBody.length = 64936 := by
  unfold proofBody
  simp only [List.length_append, octets_length', segSemBlock_length, encoded_length,
    segOpenings_length, segSibs_length, segFinalRounds_length]

theorem prefix_size : proofPrefix.length = 64952 := by
  rw [proofPrefix, List.length_append, magic16_size, body_size]

theorem tail_size : proofHints.length = 420 := by rw [proofHints, List.length_map]; rfl

theorem withdrawal_size : proofBytes37.length = 65372 := by
  rw [proofBytes37, List.length_append, prefix_size, tail_size]

/-- Split a `List.ofFn f` flatten at index `k : Fin n` when every block has length `c`. -/
theorem flatten_ofFn_split {α : Type} {n c : ℕ} (f : Fin n → List α)
    (hf : ∀ i, (f i).length = c) (k : Fin n) :
    ∃ pre post, (List.ofFn f).flatten = pre ++ f k ++ post ∧ pre.length = c * k.val := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      refine ⟨[], (List.ofFn fun i : Fin n => f i.succ).flatten, ?_, by simp⟩
      rw [List.ofFn_succ, List.flatten_cons, List.nil_append]
    | succ j =>
      obtain ⟨pre, post, hflat, hlen⟩ := ih (fun i => f i.succ) (fun i => hf i.succ) j
      refine ⟨f 0 ++ pre, post, ?_, ?_⟩
      · rw [List.ofFn_succ, List.flatten_cons, hflat]; simp only [List.append_assoc]
      · rw [List.length_append, hf 0, hlen]; simp only [Fin.val_succ]; ring

/-- Under V2-PIN-5, `Pin3Wire.swapMagic` is the identity and the proof magic is natively
`"ASPIS5F5"`. -/
theorem swapMagic_proofBytes37_eq :
    Pin3Wire.swapMagic proofBytes37 =
      ("ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) ++ proofBody ++ proofHints := by
  have hm : proofMagic16 = "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
    unfold proofMagic16 withdrawalMagic16; decide
  change proofMagic16 ++ proofBody ++ proofHints = _
  rw [hm]

/-- Parametric `format` lemma for any structured proof `hdr ++ l ++ (List.ofFn os).flatten ++ r`:
keeps the kernel proof completely independent of the concrete bytes of `l` and `r`. -/
theorem format_structured (hdr l r : Bytes) (os : Fin 21 → Bytes)
    (hhdr : hdr = "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0)
    (hl : l.length = 12936) (hr : r.length = 32932)
    (hos : ∀ k, (os k).length = 928)
    (hwords : ∀ k : Fin 21, wordsOK (slice (os k) 0 672) 672 ∧ wordsOK (slice (os k) 736 160) 160) :
    format (hdr ++ l ++ (List.ofFn os).flatten ++ r) := by
  have hhd_len : hdr.length = 16 := by rw [hhdr]; decide
  have hos_len : (List.ofFn os).flatten.length = 19488 := flatten_ofFn_const_len os hos
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, hhd_len, hl, hos_len, hr]
  · rw [List.append_assoc, List.append_assoc, List.take_left' hhd_len, hhdr]
  · intro i hi
    obtain ⟨pre, post, hflat, hpre_len⟩ := flatten_ofFn_split os hos ⟨i, hi⟩
    have hfull : hdr ++ l ++ (List.ofFn os).flatten ++ r =
        (hdr ++ l ++ pre) ++ os ⟨i, hi⟩ ++ (post ++ r) := by
      rw [hflat]; simp only [List.append_assoc]
    have hP : (hdr ++ l ++ pre).length = 12952 + 928 * i := by
      simp only [List.length_append, hhd_len, hl, hpre_len]
    have hsub : ∀ off len, off + len ≤ 928 →
        slice ((hdr ++ l ++ pre) ++ os ⟨i, hi⟩ ++ (post ++ r)) (12952 + 928 * i + off) len =
          slice (os ⟨i, hi⟩) off len := by
      intro off len hle
      unfold slice
      rw [List.append_assoc, ← List.drop_drop, List.drop_left' hP,
        List.drop_append_of_le_length (by rw [hos]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hos]; omega)]
    rw [hfull]
    dsimp only
    have h1 := hsub 0 672 (by decide)
    rw [Nat.add_zero] at h1
    rw [h1, hsub 736 160 (by decide)]
    exact hwords ⟨i, hi⟩

private def proofLeft : Bytes :=
  octets (mkDigest withdrawalRoot0) ++
  segSemBlock ++
  encoded 1800 (wordAt withdrawalOodAnswersNat) ++
  encoded 40 (wordAt withdrawalG0Nat) ++
  encoded 240 (wordAt withdrawalFold1Nat) ++
  octets (mkDigest withdrawalRoot2) ++
  encoded 240 (wordAt withdrawalFold2Nat) ++
  encoded 2560 (wordAt withdrawalFinalTableNat)

private def proofRight : Bytes :=
  segSibs 330 sibAt0 17 ++
  segSibs 330 sibAt1 17 ++
  segSibs 290 sibAt2 17 ++
  segFinalRounds ++
  proofHints

private theorem proofLeft_length : proofLeft.length = 12936 := by
  unfold proofLeft
  simp only [List.length_append, octets_length', segSemBlock_length, encoded_length]

private theorem proofRight_length : proofRight.length = 32932 := by
  unfold proofRight
  simp only [List.length_append, segSibs_length, segFinalRounds_length, tail_size]

private theorem swapMagic_proofBytes37_parts :
    Pin3Wire.swapMagic proofBytes37 =
      ("ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) ++
        proofLeft ++ (List.ofFn segOpening).flatten ++ proofRight := by
  rw [swapMagic_proofBytes37_eq]
  unfold proofBody proofLeft proofRight segOpenings
  simp only [List.append_assoc]

private theorem segOpening_words (k : Fin 21) :
    wordsOK (slice (segOpening k) 0 672) 672 ∧ wordsOK (slice (segOpening k) 736 160) 160 := by
  unfold segOpening
  set b := encoded 672 (wordAt (withdrawalOpenBaseNat.getD k.val 0))
  set s0 := octets (mkDigest (withdrawalOpenSalt0.getD k.val 0))
  set s1 := octets (mkDigest (withdrawalOpenSalt1.getD k.val 0))
  set f := encoded 160 (wordAt (withdrawalOpenFoldNat.getD k.val 0))
  set s2 := octets (mkDigest (withdrawalOpenSalt2.getD k.val 0))
  have hb : b.length = 672 := encoded_length 672 _
  have hs0 : s0.length = 32 := octets_length' _
  have hs1 : s1.length = 32 := octets_length' _
  have hf : f.length = 160 := encoded_length 160 _
  constructor
  · have h1 : slice (b ++ s0 ++ s1 ++ f ++ s2) 0 672 = b := by
      have heq : b ++ s0 ++ s1 ++ f ++ s2 = [] ++ b ++ (s0 ++ s1 ++ f ++ s2) := by
        simp only [List.nil_append, List.append_assoc]
      rw [heq]; exact slice_append_mid [] b _ rfl hb
    rw [h1]; exact encoded_wordsOK (by decide) _
  · have h2 : slice (b ++ s0 ++ s1 ++ f ++ s2) 736 160 = f :=
      slice_append_mid (b ++ s0 ++ s1) f s2 (by simp only [List.length_append, hb, hs0, hs1]) hf
    rw [h2]; exact encoded_wordsOK (by decide) _

/-- Symbolic `format` proof for `Pin3Wire.swapMagic proofBytes37` (no kernel traversal of 65,372 bytes). -/
theorem format_swapMagic_proofBytes37 : format (Pin3Wire.swapMagic proofBytes37) := by
  rw [swapMagic_proofBytes37_parts]
  exact format_structured _ proofLeft proofRight segOpening rfl
    proofLeft_length proofRight_length segOpening_length segOpening_words

def withdrawal37 : Slice U8 :=
  Array.to_slice (Array.from (n := 65372#usize) (proofBytes37.map fun b =>
    U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega))
    (by rw [List.length_map, withdrawal_size]; rfl))

theorem withdrawal_bytes : bytes withdrawal37.val = proofBytes37 := by
  let f := fun b : UInt8 => U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega)
  unfold bytes withdrawal37
  rw [Array.val_to_slice, Array.from_val]
  change (proofBytes37.map f).map byte = proofBytes37
  have eq : byte ∘ f = id := by
    funext b
    apply UInt8.toNat_inj.mp
    rw [Function.comp_apply, byte_val]
    simp [f]
  rw [List.map_map, eq, List.map_id]

theorem withdrawal_take16 :
    (bytes withdrawal37.val).take 16 = Pin3Wire.pin3MagicBytes ++ [2] ++ List.replicate 7 0 := by
  rw [withdrawal_bytes, proofBytes37, proofPrefix, List.append_assoc,
    List.take_append_of_le_length (by rw [magic16_size]),
    List.take_of_length_le (by rw [magic16_size])]
  unfold proofMagic16 withdrawalMagic16 Pin3Wire.pin3MagicBytes
  decide

theorem withdrawal_magic_pin5 :
    (bytes withdrawal37.val).take 8 = Pin3Wire.pin3MagicBytes := by
  have h := congrArg (List.take 8) withdrawal_take16
  rw [List.take_take, show min 8 16 = 8 by decide] at h
  rw [h]; unfold Pin3Wire.pin3MagicBytes; decide

theorem withdrawal_byte6_eq_70 :
    (bytes withdrawal37.val)[6]? = some 70 := by
  have h := congrArg (fun xs : Bytes => xs[6]?) withdrawal_take16
  rw [List.getElem?_take_of_lt (by decide : 6 < 16)] at h
  rw [h]; unfold Pin3Wire.pin3MagicBytes; decide

theorem hint_first (j : Fin 21) :
    hint proofBytes37 j 0 = Payload.word proofHints (20*j.val) := by
  unfold hint Payload.word proofBytes37
  have get (k : ℕ) : (proofPrefix ++ proofHints)[64952+20*j.val+k]? =
      proofHints[20*j.val+k]? := by
    rw [List.getElem?_append_right (by rw [prefix_size]; omega),prefix_size,
      show 64952+20*j.val+k-64952 = 20*j.val+k by omega]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  have h0 := get 0
  simp only [Nat.add_zero] at h0
  rw [h0,get 1,get 2,get 3]

/-! ### Symbolic/chunked in-Lean equality proof against loaded fixture bytes -/

/-- Serialize `n` bytes of a little-endian natural number `x`. -/
def leBytes (n x : ℕ) : Bytes :=
  List.ofFn fun i : Fin n => (x >>> (8 * i.val)).toUInt8

theorem leBytes_length (n x : ℕ) : (leBytes n x).length = n := List.length_ofFn

private theorem mod_shift_byte_eq {n i x y : ℕ} (hi : i < n)
    (h : x % 2 ^ (8 * n) = y % 2 ^ (8 * n)) :
    (x >>> (8 * i)) % 256 = (y >>> (8 * i)) % 256 := by
  simp only [Nat.shiftRight_eq_div_pow]
  have hd : 2 ^ (8 * i) * 2 ^ 8 ∣ 2 ^ (8 * n) := by
    rw [← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have aux (z : ℕ) : (z / 2 ^ (8 * i)) % 256 = ((z % 2 ^ (8 * n)) / 2 ^ (8 * i)) % 256 := by
    have h1 : (z % (2 ^ (8 * i) * 2 ^ 8)) / 2 ^ (8 * i) = (z / 2 ^ (8 * i)) % 2 ^ 8 := by
      rw [Nat.mod_mul_right_div_self]
    have h2 : z % 2 ^ (8 * n) % (2 ^ (8 * i) * 2 ^ 8) = z % (2 ^ (8 * i) * 2 ^ 8) :=
      Nat.mod_mod_of_dvd z hd
    change (z / 2 ^ (8 * i)) % 2 ^ 8 = ((z % 2 ^ (8 * n)) / 2 ^ (8 * i)) % 2 ^ 8
    rw [← h1, ← h2, Nat.mod_mul_right_div_self]
  rw [aux x, aux y, h]

theorem leBytes_congr {n x y : ℕ} (h : x % 2 ^ (8 * n) = y % 2 ^ (8 * n)) :
    leBytes n x = leBytes n y := by
  unfold leBytes
  congr 1; funext i
  apply UInt8.toNat_inj.mp
  simp only [toUInt8_toNat_eq]
  exact mod_shift_byte_eq i.isLt h

theorem leBytes_zero (n : ℕ) : leBytes n 0 = List.replicate n 0 := by
  apply List.ext_getElem
  · rw [leBytes_length, List.length_replicate]
  intro i hi _
  simp [leBytes]

theorem octets_mkDigest_eq_leBytes (x : ℕ) : octets (mkDigest x) = leBytes 32 x := by
  rw [octets_mkDigest_eq x]
  unfold leBytes
  congr 1; funext i
  apply UInt8.toNat_inj.mp
  simp only [toUInt8_toNat_eq]
  have h := mod_shift_byte_eq (n := 32) (i := i.val) i.isLt (x := x % 2 ^ 256) (y := x)
    (by change (x % 2 ^ 256) % 2 ^ 256 = x % 2 ^ 256; exact Nat.mod_mod _ _)
  exact h

/-- `l` equals bytes `[off, off + l.length)` of `leBytes _ full`. -/
def MatchesAt (full off : ℕ) (l : Bytes) : Prop :=
  l = leBytes l.length (full >>> (8 * off))

theorem MatchesAt.of_leBytes {full off n x : ℕ}
    (h : x % 2 ^ (8 * n) = (full >>> (8 * off)) % 2 ^ (8 * n)) :
    MatchesAt full off (leBytes n x) := by
  unfold MatchesAt
  rw [leBytes_length]
  exact leBytes_congr h

theorem MatchesAt.append {full off : ℕ} {a b : Bytes}
    (ha : MatchesAt full off a) (hb : MatchesAt full (off + a.length) b) :
    MatchesAt full off (a ++ b) := by
  unfold MatchesAt at ha hb ⊢
  apply List.ext_getElem
  · rw [List.length_append, leBytes_length]
  intro i hi _
  rw [List.length_append] at hi
  by_cases hlt : i < a.length
  · rw [List.getElem_append_left hlt]
    have h1 := congrArg (fun xs : Bytes => xs[i]?) ha
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (by rw [leBytes_length]; exact hlt)] at h1
    simp only [Option.some.injEq] at h1
    rw [h1]
    simp [leBytes]
  · have hge : a.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge]
    have hjb : i - a.length < b.length := by omega
    have h1 := congrArg (fun xs : Bytes => xs[i - a.length]?) hb
    rw [List.getElem?_eq_getElem hjb, List.getElem?_eq_getElem (by rw [leBytes_length]; exact hjb)] at h1
    simp only [Option.some.injEq] at h1
    rw [h1]
    simp only [leBytes, List.getElem_ofFn, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_add]
    rw [show 8 * (off + a.length) + 8 * (i - a.length) = 8 * off + 8 * i by omega]

theorem MatchesAt.of_octets {full off x : ℕ}
    (h : x % 2 ^ 256 = (full >>> (8 * off)) % 2 ^ 256) :
    MatchesAt full off (octets (mkDigest x)) := by
  rw [octets_mkDigest_eq_leBytes]
  exact MatchesAt.of_leBytes h

theorem MatchesAt.of_replicate_zero {full off n : Nat}
    (h : ((full >>> (8 * off)) % (1 <<< (8 * n)) == 0) = true) :
    MatchesAt full off (List.replicate n 0) := by
  rw [← leBytes_zero n]
  exact MatchesAt.of_leBytes (by
    rw [Nat.zero_mod]
    have h' := Nat.eq_of_beq_eq_true h
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using h'.symm)

theorem MatchesAt.ofFn_const {full off n c : ℕ} {f : Fin n → Bytes}
    (hlen : ∀ i, (f i).length = c)
    (hf : ∀ i : Fin n, MatchesAt full (off + c * i.val) (f i)) :
    MatchesAt full off (List.ofFn f).flatten := by
  induction n generalizing off with
  | zero => simp [MatchesAt, leBytes]
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    have h0 : MatchesAt full off (f 0) := by simpa using hf 0
    have hrest : MatchesAt full (off + (f 0).length) (List.ofFn fun i : Fin n => f i.succ).flatten := by
      rw [hlen 0]
      exact ih (off := off + c) (f := fun i => f i.succ) (fun i => hlen i.succ) fun i => by
        have := hf i.succ
        rw [show off + c + c * i.val = off + c * (i.succ).val by simp [Fin.val_succ]; ring]
        exact this
    exact h0.append hrest

/-- Bitmask with bit 0 of each of the `m` 32-bit words set (`∑_{k<m} 2^(32*k)`). -/
def canonMask0 (m : Nat) : Nat := ((1 <<< (32 * m)) - 1) / ((1 <<< 32) - 1)

/-- Bitmask with bit 31 of each of the `m` 32-bit words set. -/
def canonMask31 (m : Nat) : Nat := canonMask0 m <<< 31

private theorem dvd_pow32_sub_one (m : Nat) : (2 ^ 32 - 1) ∣ (2 ^ (32 * m) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ (32 * m) := Nat.one_le_pow _ _ (by decide)
    have hsplit : 2 ^ (32 * (m + 1)) - 1 = (2 ^ 32 - 1) + 2 ^ 32 * (2 ^ (32 * m) - 1) := by
      rw [Nat.mul_succ, pow_add]; omega
    rw [hsplit]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

private theorem canonMask0_succ (m : Nat) : canonMask0 (m + 1) = 1 + (canonMask0 m <<< 32) := by
  unfold canonMask0
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have hpos : 1 ≤ 2 ^ (32 * m) := Nat.one_le_pow _ _ (by decide)
  have hdiv : (2 ^ 32 - 1) * ((2 ^ (32 * m) - 1) / (2 ^ 32 - 1)) = 2 ^ (32 * m) - 1 :=
    Nat.mul_div_cancel' (dvd_pow32_sub_one m)
  have hsplit : 2 ^ (32 * (m + 1)) - 1 = (2 ^ 32 - 1) + (2 ^ (32 * m) - 1) * 2 ^ 32 := by
    rw [Nat.mul_succ, pow_add]; omega
  rw [hsplit]
  conv_lhs => rw [← hdiv]
  have h1 : (2 ^ 32 - 1) + (2 ^ 32 - 1) * ((2 ^ (32 * m) - 1) / (2 ^ 32 - 1)) * 2 ^ 32 =
      (2 ^ 32 - 1) * (1 + (2 ^ (32 * m) - 1) / (2 ^ 32 - 1) * 2 ^ 32) := by ring
  rw [h1, Nat.mul_div_cancel_left _ (by decide)]

private theorem canonMask31_succ (m : Nat) :
    canonMask31 (m + 1) = (1 <<< 31) + (canonMask31 m <<< 32) := by
  unfold canonMask31
  rw [canonMask0_succ]
  simp only [Nat.shiftLeft_eq]
  ring

private theorem land_eq_zero_split {a b : Nat} (h : (a &&& b) = 0) :
    (a % 2 ^ 32) &&& (b % 2 ^ 32) = 0 ∧ (a >>> 32) &&& (b >>> 32) = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < 32
    · simp [hi, ← Nat.testBit_and, h]
    · simp [hi]
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
    rw [← Nat.testBit_and, h, Nat.zero_testBit]

private theorem testBit31_zero_of_land {w : Nat}
    (h : w &&& (1 <<< 31) = 0) : w.testBit 31 = false := by
  have ht := congrArg (fun n => n.testBit 31) h
  rw [Nat.testBit_and, Nat.zero_testBit] at ht
  have hb : (1 <<< 31).testBit 31 = true := by decide
  rw [hb, Bool.and_true] at ht
  exact ht

private theorem lt_pow31_of_testBit31_false {w : Nat} (hw : w < 2 ^ 32)
    (h : w.testBit 31 = false) : w < 2 ^ 31 := by
  by_contra hge
  have hdiv : w / 2 ^ 31 = 1 := by omega
  have : w.testBit 31 = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
  rw [h] at this; cases this

/-- Two GMP bitwise-AND checks prove every 32-bit word of `x` is `< pNat = 2^31 - 1`. -/
theorem canonMask_imp_wordAt_lt {m x : Nat}
    (h0 : x &&& canonMask31 m = 0)
    (h1 : (x + canonMask0 m) &&& canonMask31 m = 0) :
    ∀ k < m, wordAt x k < pNat := by
  induction m generalizing x with
  | zero => intro k hk; omega
  | succ m ih =>
    rw [canonMask31_succ] at h0 h1
    rw [canonMask0_succ] at h1
    have hlow31 : ((1 <<< 31) + (canonMask31 m <<< 32)) % 2 ^ 32 = 1 <<< 31 := by
      rw [Nat.shiftLeft_eq (canonMask31 m), Nat.add_mul_mod_self_right]; decide
    have hhigh31 : ((1 <<< 31) + (canonMask31 m <<< 32)) >>> 32 = canonMask31 m := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq (canonMask31 m),
        Nat.add_mul_div_right _ _ (by decide)]
      simp
    have ⟨hl0, hh0⟩ := land_eq_zero_split h0
    have ⟨hl1, hh1⟩ := land_eq_zero_split h1
    rw [hlow31] at hl0 hl1
    rw [hhigh31] at hh0 hh1
    have hw0_lt : x % 2 ^ 32 < 2 ^ 31 :=
      lt_pow31_of_testBit31_false (Nat.mod_lt x (by decide))
        (testBit31_zero_of_land hl0)
    have hno_carry : (x + (1 + (canonMask0 m <<< 32))) =
        (x % 2 ^ 32 + 1) + ((x >>> 32) + canonMask0 m) * 2 ^ 32 := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have hx := Nat.div_add_mod x (2 ^ 32)
      omega
    have hw1_lt : x % 2 ^ 32 + 1 < 2 ^ 31 := by
      have hmod : (x + (1 + (canonMask0 m <<< 32))) % 2 ^ 32 = x % 2 ^ 32 + 1 := by
        rw [hno_carry, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hl1
      exact lt_pow31_of_testBit31_false (by omega) (testBit31_zero_of_land hl1)
    have hhi_eq : (x + (1 + (canonMask0 m <<< 32))) >>> 32 = (x >>> 32) + canonMask0 m := by
      rw [hno_carry, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hhi_eq] at hh1
    intro k hk
    cases k with
    | zero =>
      simp only [wordAt, Nat.mul_zero, Nat.shiftRight_zero, pNat]
      omega
    | succ k' =>
      have := ih hh0 hh1 k' (by omega)
      unfold wordAt at this ⊢
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 32 + 32 * k' = 32 * (k' + 1) by omega] at this
      rwa [Nat.shiftRight_eq_div_pow]

theorem encoded_wordAt_eq_leBytes {m x : Nat}
    (hc : ∀ k < m, wordAt x k < pNat) :
    encoded (4 * m) (wordAt x) = leBytes (4 * m) x := by
  unfold encoded leBytes
  congr 1; funext i
  have hk : i.val / 4 < m := by omega
  rw [Nat.mod_eq_of_lt (hc _ hk)]
  apply UInt8.toNat_inj.mp
  simp only [toUInt8_toNat_eq]
  have hword : wordAt x (i.val / 4) = (x >>> (32 * (i.val / 4))) % 2 ^ 32 := rfl
  rw [hword]
  have hi_mod : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hd : 2 ^ (8 * (i.val % 4)) * 2 ^ 8 ∣ 2 ^ 32 := by
    rw [← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  simp only [Nat.shiftRight_eq_div_pow]
  change ((x / 2 ^ (32 * (i.val / 4)) % 2 ^ 32) / 2 ^ (8 * (i.val % 4))) % 2 ^ 8 =
    (x / 2 ^ (8 * i.val)) % 2 ^ 8
  have hdiv : (x / 2 ^ (32 * (i.val / 4))) / 2 ^ (8 * (i.val % 4)) = x / 2 ^ (8 * i.val) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 2; omega
  rw [← hdiv, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

theorem MatchesAt.of_encoded {full off m x : Nat}
    (h0 : (x &&& canonMask31 m == 0) = true)
    (h1 : ((x + canonMask0 m) &&& canonMask31 m == 0) = true)
    (heq : (x % (1 <<< (32 * m)) == (full >>> (8 * off)) % (1 <<< (32 * m))) = true) :
    MatchesAt full off (encoded (4 * m) (wordAt x)) := by
  rw [encoded_wordAt_eq_leBytes (canonMask_imp_wordAt_lt (Nat.eq_of_beq_eq_true h0) (Nat.eq_of_beq_eq_true h1))]
  exact MatchesAt.of_leBytes (by
    rw [show 8 * (4 * m) = 32 * m by omega]
    have h := Nat.eq_of_beq_eq_true heq
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using h)

/-- Pack a list of little-endian 256-bit digests into a single `Nat`. -/
def packDigests : List Nat → Nat
  | [] => 0
  | d :: ds => d % (1 <<< 256) + (packDigests ds <<< 256)

private theorem packDigests_cons (d : Nat) (ds : List Nat) :
    packDigests (d :: ds) = d % (1 <<< 256) + (packDigests ds <<< 256) := rfl

theorem matchesAt_digests {full off : Nat} (ds : List Nat)
    (h : (packDigests ds == (full >>> (8 * off)) % (1 <<< (256 * ds.length))) = true) :
    MatchesAt full off (ds.map fun d => octets (mkDigest d)).flatten := by
  induction ds generalizing off with
  | nil => simp [MatchesAt, leBytes]
  | cons d ds ih =>
    simp only [List.map_cons, List.flatten_cons]
    have heq := Nat.eq_of_beq_eq_true h
    rw [packDigests_cons, List.length_cons] at heq
    simp only [Nat.shiftLeft_eq, Nat.one_mul] at heq
    have hlow : d % 2 ^ 256 = (full >>> (8 * off)) % 2 ^ 256 := by
      have hm := congrArg (· % 2 ^ 256) heq
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))] at hm
      exact hm
    have hhigh : packDigests ds = (full >>> (8 * (off + 32))) % 2 ^ (256 * ds.length) := by
      have hd := congrArg (· / 2 ^ 256) heq
      rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),
        Nat.zero_add] at hd
      have hr : (full >>> (8 * off)) % 2 ^ (256 * (ds.length + 1)) / 2 ^ 256 =
          (full >>> (8 * (off + 32))) % 2 ^ (256 * ds.length) := by
        rw [Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (256 * ds.length)) (2 ^ 256),
          Nat.mod_mul_right_div_self,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          ← pow_add, show 8 * off + 256 = 8 * (off + 32) by omega]
      exact hd.trans hr
    have ha := MatchesAt.of_octets hlow
    have hb := ih (off := off + 32) (by
      have h' : packDigests ds = (full >>> (8 * (off + 32))) % (1 <<< (256 * ds.length)) := by
        simpa only [Nat.shiftLeft_eq, Nat.one_mul] using hhigh
      rw [h']; simp)
    simpa [octets_length'] using ha.append hb

private theorem ofFn_sib_split {f : Nat → Nat} {a b c : Nat} {l0 l1 l2 : List Nat}
    (hl0 : l0.length = a) (hl1 : l1.length = b) (hl2 : l2.length = c)
    (hf : ∀ k < a + b + c, f k =
      if k < a then l0.getD k 0
      else if k < a + b then l1.getD (k - a) 0
      else l2.getD (k - (a + b)) 0) :
    (List.ofFn fun i : Fin (a + b + c) => octets (mkDigest (f i.val))).flatten =
      (l0.map fun d => octets (mkDigest d)).flatten ++
      (l1.map fun d => octets (mkDigest d)).flatten ++
      (l2.map fun d => octets (mkDigest d)).flatten := by
  have hlist : (List.ofFn fun i : Fin (a + b + c) => octets (mkDigest (f i.val))) =
      l0.map (fun d => octets (mkDigest d)) ++
      l1.map (fun d => octets (mkDigest d)) ++
      l2.map (fun d => octets (mkDigest d)) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_map, hl0, hl1, hl2]
    intro i hi _
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, hf i hi]
    by_cases h1 : i < a
    · simp only [h1, ↓reduceIte]
      rw [List.getElem_append_left (by simp [hl0, hl1]; omega),
        List.getElem_append_left (by simp [hl0]; omega), List.getElem_map]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < l0.length)]
    · by_cases h2 : i < a + b
      · simp only [h1, h2, ↓reduceIte]
        rw [List.getElem_append_left (by simp [hl0, hl1]; omega),
          List.getElem_append_right (by simp [hl0]; omega), List.getElem_map]
        simp [hl0, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i - a < l1.length)]
      · simp only [h1, h2, ↓reduceIte]
        rw [List.getElem_append_right (by simp [hl0, hl1]; omega), List.getElem_map]
        simp [hl0, hl1, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i - (a + b) < l2.length)]
  rw [hlist, List.flatten_append, List.flatten_append]

private theorem sib_div_eq {l0 l1 l2 : List Nat} {k : Nat} (hk : k < 384) :
    (match k / 128 with
     | 0 => l0.getD (k % 128) 0
     | 1 => l1.getD (k % 128) 0
     | 2 => l2.getD (k % 128) 0
     | _ => 0) =
    if k < 128 then l0.getD k 0
    else if k < 128 + 128 then l1.getD (k - 128) 0
    else l2.getD (k - (128 + 128)) 0 := by
  by_cases h1 : k < 128
  · rw [show k / 128 = 0 by omega, show k % 128 = k by omega]
    simp [h1]
  · by_cases h2 : k < 128 + 128
    · rw [show k / 128 = 1 by omega, show k % 128 = k - 128 by omega]
      simp [h1, h2]
    · rw [show k / 128 = 2 by omega, show k % 128 = k - (128 + 128) by omega]
      simp [h1, h2]

private theorem matchesAt_lit5 {full off : Nat} {a b c d e : UInt8}
    (h : ((a.toNat + (b.toNat <<< 8) + (c.toNat <<< 16) + (d.toNat <<< 24) + (e.toNat <<< 32)) ==
      (full >>> (8 * off)) % (1 <<< 40)) = true) :
    MatchesAt full off [a, b, c, d, e] := by
  have heq := Nat.eq_of_beq_eq_true h
  have hmod : (a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16 + d.toNat * 2 ^ 24 + e.toNat * 2 ^ 32) =
      (full >>> (8 * off)) % 2 ^ 40 := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using heq
  unfold MatchesAt
  change [a, b, c, d, e] = leBytes 5 (full >>> (8 * off))
  rw [leBytes_congr (n := 5) (x := full >>> (8 * off))
    (y := a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16 + d.toNat * 2 ^ 24 + e.toNat * 2 ^ 32)
    (by
      have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
      have hd := d.toNat_lt; have he := e.toNat_lt
      rw [show 8 * 5 = 40 by decide, ← hmod, Nat.mod_eq_of_lt (by omega)])]
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  have hd := d.toNat_lt; have he := e.toNat_lt
  apply List.ext_getElem
  · simp [leBytes]
  intro i hi _
  have hi5 : i < 5 := by simpa using hi
  apply UInt8.toNat_inj.mp
  simp only [leBytes, List.getElem_ofFn, toUInt8_toNat_eq, Nat.shiftRight_eq_div_pow]
  interval_cases i <;> simp <;> omega

private theorem matchesAt_segEmpty5_4 :
    MatchesAt withdrawalPrefixNat 48 (List.ofFn fun _ : Fin 4 => segEmpty5).flatten :=
  MatchesAt.ofFn_const (fun _ => rfl) fun i => by
    fin_cases i <;> exact matchesAt_lit5 rfl

private theorem matchesAt_segEmpty5_11 :
    MatchesAt withdrawalPrefixNat 105 (List.ofFn fun _ : Fin 11 => segEmpty5).flatten :=
  MatchesAt.ofFn_const (fun _ => rfl) fun i => by
    fin_cases i <;> exact matchesAt_lit5 rfl

private theorem matchesAt_segSemRound (r : Fin 10) :
    MatchesAt withdrawalPrefixNat (185 + 545 * r.val) (segSemRound r) := by
  unfold segSemRound
  have hhdr : MatchesAt withdrawalPrefixNat (185 + 545 * r.val) [2, 28, 2, 0, 0] := by
    fin_cases r <;> exact matchesAt_lit5 rfl
  have hbody : MatchesAt withdrawalPrefixNat (185 + 545 * r.val + 5)
      (encoded 540 (wordAt (withdrawalSemRoundsNat.getD r.val 0))) := by
    fin_cases r <;> exact MatchesAt.of_encoded (m := 135) rfl rfl rfl
  exact hhdr.append hbody

private theorem matchesAt_segSemBlock : MatchesAt withdrawalPrefixNat 48 segSemBlock := by
  unfold segSemBlock
  have h0 := matchesAt_segEmpty5_4
  have h1 : MatchesAt withdrawalPrefixNat 68 [1, 32, 0, 0, 0] := matchesAt_lit5 rfl
  have h2 : MatchesAt withdrawalPrefixNat 73 (octets (mkDigest withdrawalRoot1)) :=
    MatchesAt.of_octets (Nat.eq_of_beq_eq_true rfl)
  have h3 := matchesAt_segEmpty5_11
  have h4 : MatchesAt withdrawalPrefixNat 160 [2, 20, 0, 0, 0] := matchesAt_lit5 rfl
  have h5 : MatchesAt withdrawalPrefixNat 165 (encoded 20 (wordAt withdrawalSemTotalNat)) :=
    MatchesAt.of_encoded (m := 5) rfl rfl rfl
  have h6 : MatchesAt withdrawalPrefixNat 185 (List.ofFn segSemRound).flatten :=
    MatchesAt.ofFn_const segSemRound_length matchesAt_segSemRound
  have h7 : MatchesAt withdrawalPrefixNat 5635 [3, 96, 9, 0, 0] := matchesAt_lit5 rfl
  have h8 : MatchesAt withdrawalPrefixNat 5640 (encoded 2400 (wordAt withdrawalSemAnswersNat)) :=
    MatchesAt.of_encoded (m := 600) rfl rfl rfl
  have hlen0 : (List.ofFn fun _ : Fin 4 => segEmpty5).flatten.length = 20 :=
    flatten_ofFn_const_len (fun _ : Fin 4 => segEmpty5) (fun _ => rfl)
  have hlen3 : (List.ofFn fun _ : Fin 11 => segEmpty5).flatten.length = 55 :=
    flatten_ofFn_const_len (fun _ : Fin 11 => segEmpty5) (fun _ => rfl)
  have hlen6 : (List.ofFn segSemRound).flatten.length = 5450 :=
    flatten_ofFn_const_len segSemRound segSemRound_length
  have h12 := h1.append (by simpa using h2)
  have h45 := h4.append (by simpa using h5)
  have h78 := h7.append (by simpa using h8)
  have h012 := h0.append (by rw [hlen0]; exact h12)
  have h0123 := h012.append (by
    rw [List.length_append, List.length_append, hlen0, octets_length']
    exact h3)
  have h012345 := h0123.append (by
    rw [List.length_append, List.length_append, List.length_append, hlen0, hlen3, octets_length']
    exact h45)
  have h0123456 := h012345.append (by
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, hlen0, hlen3, octets_length', encoded_length]
    exact h6)
  exact h0123456.append (by
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, hlen0, hlen3, hlen6, octets_length', encoded_length]
    exact h78)

private theorem matchesAt_segOpening (k : Fin 21) :
    MatchesAt withdrawalPrefixNat (12952 + 928 * k.val) (segOpening k) := by
  unfold segOpening
  have h0 : MatchesAt withdrawalPrefixNat (12952 + 928 * k.val)
      (encoded 672 (wordAt (withdrawalOpenBaseNat.getD k.val 0))) := by
    fin_cases k <;> exact MatchesAt.of_encoded (m := 168) rfl rfl rfl
  have h1 : MatchesAt withdrawalPrefixNat (12952 + 928 * k.val + 672)
      (octets (mkDigest (withdrawalOpenSalt0.getD k.val 0))) := by
    fin_cases k <;> exact MatchesAt.of_octets (Nat.eq_of_beq_eq_true rfl)
  have h2 : MatchesAt withdrawalPrefixNat (12952 + 928 * k.val + 704)
      (octets (mkDigest (withdrawalOpenSalt1.getD k.val 0))) := by
    fin_cases k <;> exact MatchesAt.of_octets (Nat.eq_of_beq_eq_true rfl)
  have h3 : MatchesAt withdrawalPrefixNat (12952 + 928 * k.val + 736)
      (encoded 160 (wordAt (withdrawalOpenFoldNat.getD k.val 0))) := by
    fin_cases k <;> exact MatchesAt.of_encoded (m := 40) rfl rfl rfl
  have h4 : MatchesAt withdrawalPrefixNat (12952 + 928 * k.val + 896)
      (octets (mkDigest (withdrawalOpenSalt2.getD k.val 0))) := by
    fin_cases k <;> exact MatchesAt.of_octets (Nat.eq_of_beq_eq_true rfl)
  have h01 := h0.append (by rw [encoded_length]; exact h1)
  have h012 := h01.append (by simp [encoded_length, octets_length']; exact h2)
  have h0123 := h012.append (by simp [encoded_length, octets_length']; exact h3)
  exact h0123.append (by simp [encoded_length, octets_length']; exact h4)

private theorem matchesAt_segOpenings : MatchesAt withdrawalPrefixNat 12952 segOpenings :=
  MatchesAt.ofFn_const segOpening_length matchesAt_segOpening

private theorem map_octets_flatten_len (l : List Nat) :
    (l.map fun d => octets (mkDigest d)).flatten.length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, octets_length',
      List.length_cons, ih]
    ring

private theorem matchesAt_sibs0 : MatchesAt withdrawalPrefixNat 32440 (segSibs 330 sibAt0 17) := by
  unfold segSibs
  have hsp := ofFn_sib_split (f := sibAt0) (a := 128) (b := 128) (c := 74)
    (l0 := withdrawalSib0_0) (l1 := withdrawalSib0_1) (l2 := withdrawalSib0_2)
    rfl rfl rfl fun k hk => sib_div_eq (by omega)
  rw [hsp]
  have h0 := matchesAt_digests (full := withdrawalPrefixNat) (off := 32440) withdrawalSib0_0 rfl
  have h1 := matchesAt_digests (full := withdrawalPrefixNat) (off := 36536) withdrawalSib0_1 rfl
  have h2 := matchesAt_digests (full := withdrawalPrefixNat) (off := 40632) withdrawalSib0_2 rfl
  have hp := MatchesAt.of_replicate_zero (full := withdrawalPrefixNat) (off := 43000) (n := 544) rfl
  have hl0 : (withdrawalSib0_0.map fun d => octets (mkDigest d)).flatten.length = 4096 :=
    (map_octets_flatten_len _).trans rfl
  have hl1 : (withdrawalSib0_1.map fun d => octets (mkDigest d)).flatten.length = 4096 :=
    (map_octets_flatten_len _).trans rfl
  have hl2 : (withdrawalSib0_2.map fun d => octets (mkDigest d)).flatten.length = 2368 :=
    (map_octets_flatten_len _).trans rfl
  have h01 := h0.append (by rw [hl0]; exact h1)
  have h012 := h01.append (by simp [hl0, hl1]; exact h2)
  exact h012.append (by simp [hl0, hl1, hl2]; exact hp)

private theorem matchesAt_sibs1 : MatchesAt withdrawalPrefixNat 43544 (segSibs 330 sibAt1 17) := by
  unfold segSibs
  have hsp := ofFn_sib_split (f := sibAt1) (a := 128) (b := 128) (c := 74)
    (l0 := withdrawalSib1_0) (l1 := withdrawalSib1_1) (l2 := withdrawalSib1_2)
    rfl rfl rfl fun k hk => sib_div_eq (by omega)
  rw [hsp]
  have h0 := matchesAt_digests (full := withdrawalPrefixNat) (off := 43544) withdrawalSib1_0 rfl
  have h1 := matchesAt_digests (full := withdrawalPrefixNat) (off := 47640) withdrawalSib1_1 rfl
  have h2 := matchesAt_digests (full := withdrawalPrefixNat) (off := 51736) withdrawalSib1_2 rfl
  have hp := MatchesAt.of_replicate_zero (full := withdrawalPrefixNat) (off := 54104) (n := 544) rfl
  have hl0 : (withdrawalSib1_0.map fun d => octets (mkDigest d)).flatten.length = 4096 :=
    (map_octets_flatten_len _).trans rfl
  have hl1 : (withdrawalSib1_1.map fun d => octets (mkDigest d)).flatten.length = 4096 :=
    (map_octets_flatten_len _).trans rfl
  have hl2 : (withdrawalSib1_2.map fun d => octets (mkDigest d)).flatten.length = 2368 :=
    (map_octets_flatten_len _).trans rfl
  have h01 := h0.append (by rw [hl0]; exact h1)
  have h012 := h01.append (by simp [hl0, hl1]; exact h2)
  exact h012.append (by simp [hl0, hl1, hl2]; exact hp)

private theorem matchesAt_sibs2 : MatchesAt withdrawalPrefixNat 54648 (segSibs 290 sibAt2 17) := by
  unfold segSibs
  have hsp := ofFn_sib_split (f := sibAt2) (a := 128) (b := 128) (c := 34)
    (l0 := withdrawalSib2_0) (l1 := withdrawalSib2_1) (l2 := withdrawalSib2_2)
    rfl rfl rfl fun k hk => sib_div_eq (by omega)
  rw [hsp]
  have h0 := matchesAt_digests (full := withdrawalPrefixNat) (off := 54648) withdrawalSib2_0 rfl
  have h1 := matchesAt_digests (full := withdrawalPrefixNat) (off := 58744) withdrawalSib2_1 rfl
  have h2 := matchesAt_digests (full := withdrawalPrefixNat) (off := 62840) withdrawalSib2_2 rfl
  have hp := MatchesAt.of_replicate_zero (full := withdrawalPrefixNat) (off := 63928) (n := 544) rfl
  have hl0 : (withdrawalSib2_0.map fun d => octets (mkDigest d)).flatten.length = 4096 :=
    (map_octets_flatten_len _).trans rfl
  have hl1 : (withdrawalSib2_1.map fun d => octets (mkDigest d)).flatten.length = 4096 :=
    (map_octets_flatten_len _).trans rfl
  have hl2 : (withdrawalSib2_2.map fun d => octets (mkDigest d)).flatten.length = 1088 :=
    (map_octets_flatten_len _).trans rfl
  have h01 := h0.append (by rw [hl0]; exact h1)
  have h012 := h01.append (by simp [hl0, hl1]; exact h2)
  exact h012.append (by simp [hl0, hl1, hl2]; exact hp)

private theorem matchesAt_segFinalRound (r : Fin 6) :
    MatchesAt withdrawalPrefixNat (64472 + 80 * r.val) (segFinalRound r) := by
  unfold segFinalRound
  fin_cases r <;> exact MatchesAt.of_encoded (m := 20) rfl rfl rfl

private theorem matchesAt_segFinalRounds : MatchesAt withdrawalPrefixNat 64472 segFinalRounds :=
  MatchesAt.ofFn_const segFinalRound_length matchesAt_segFinalRound

/-- Symbolic/chunked in-Lean proof that `proofPrefix` equals all 64,952 bytes loaded into
`withdrawalPrefixNat` directly from `step3_withdrawal_C1_to_C2.proof.bin`. -/
theorem proofPrefix_eq_leBytes : proofPrefix = leBytes 64952 withdrawalPrefixNat := by
  have hm : MatchesAt withdrawalPrefixNat 0 proofMagic16 := by
    have heq : (withdrawalPrefixNat % (1 <<< 128) ==
        65 + (83 <<< 8) + (80 <<< 16) + (73 <<< 24) + (83 <<< 32) + (53 <<< 40) +
        (70 <<< 48) + (53 <<< 56) + (2 <<< 64)) = true := rfl
    have h := MatchesAt.of_leBytes (full := withdrawalPrefixNat) (off := 0) (n := 16)
      (x := 65 + 83 * 2 ^ 8 + 80 * 2 ^ 16 + 73 * 2 ^ 24 + 83 * 2 ^ 32 + 53 * 2 ^ 40 +
        70 * 2 ^ 48 + 53 * 2 ^ 56 + 2 * 2 ^ 64)
      (by
        have h' := Nat.eq_of_beq_eq_true heq
        rw [Nat.mod_eq_of_lt (by decide)]
        simpa only [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_zero, Nat.mul_zero] using h'.symm)
    have hmag : proofMagic16 = leBytes 16
        (65 + 83 * 2 ^ 8 + 80 * 2 ^ 16 + 73 * 2 ^ 24 + 83 * 2 ^ 32 + 53 * 2 ^ 40 +
        70 * 2 ^ 48 + 53 * 2 ^ 56 + 2 * 2 ^ 64) := by
      unfold proofMagic16 withdrawalMagic16 leBytes; decide
    rwa [hmag]
  have hr0 : MatchesAt withdrawalPrefixNat 16 (octets (mkDigest withdrawalRoot0)) :=
    MatchesAt.of_octets (Nat.eq_of_beq_eq_true rfl)
  have hs := matchesAt_segSemBlock
  have ho : MatchesAt withdrawalPrefixNat 8040 (encoded 1800 (wordAt withdrawalOodAnswersNat)) :=
    MatchesAt.of_encoded (m := 450) rfl rfl rfl
  have hg : MatchesAt withdrawalPrefixNat 9840 (encoded 40 (wordAt withdrawalG0Nat)) :=
    MatchesAt.of_encoded (m := 10) rfl rfl rfl
  have hf1 : MatchesAt withdrawalPrefixNat 9880 (encoded 240 (wordAt withdrawalFold1Nat)) :=
    MatchesAt.of_encoded (m := 60) rfl rfl rfl
  have hr2 : MatchesAt withdrawalPrefixNat 10120 (octets (mkDigest withdrawalRoot2)) :=
    MatchesAt.of_octets (Nat.eq_of_beq_eq_true rfl)
  have hf2 : MatchesAt withdrawalPrefixNat 10152 (encoded 240 (wordAt withdrawalFold2Nat)) :=
    MatchesAt.of_encoded (m := 60) rfl rfl rfl
  have hft : MatchesAt withdrawalPrefixNat 10392 (encoded 2560 (wordAt withdrawalFinalTableNat)) :=
    MatchesAt.of_encoded (m := 640) rfl rfl rfl
  have hopen := matchesAt_segOpenings
  have hs0 := matchesAt_sibs0
  have hs1 := matchesAt_sibs1
  have hs2 := matchesAt_sibs2
  have hfr := matchesAt_segFinalRounds
  have hbody : MatchesAt withdrawalPrefixNat 16 proofBody := by
    unfold proofBody
    have a1 := hr0.append (by rw [octets_length']; exact hs)
    have a2 := a1.append (by simp [octets_length', segSemBlock_length]; exact ho)
    have a3 := a2.append (by simp [octets_length', segSemBlock_length, encoded_length]; exact hg)
    have a4 := a3.append (by simp [octets_length', segSemBlock_length, encoded_length]; exact hf1)
    have a5 := a4.append (by simp [octets_length', segSemBlock_length, encoded_length]; exact hr2)
    have a6 := a5.append (by simp [octets_length', segSemBlock_length, encoded_length]; exact hf2)
    have a7 := a6.append (by simp [octets_length', segSemBlock_length, encoded_length]; exact hft)
    have a8 := a7.append (by simp [octets_length', segSemBlock_length, encoded_length]; exact hopen)
    have a9 := a8.append (by simp [octets_length', segSemBlock_length, encoded_length, segOpenings_length]; exact hs0)
    have a10 := a9.append (by simp [octets_length', segSemBlock_length, encoded_length, segOpenings_length, segSibs_length]; exact hs1)
    have a11 := a10.append (by simp [octets_length', segSemBlock_length, encoded_length, segOpenings_length, segSibs_length]; exact hs2)
    exact a11.append (by simp [octets_length', segSemBlock_length, encoded_length, segOpenings_length, segSibs_length]; exact hfr)
  have hall : MatchesAt withdrawalPrefixNat 0 proofPrefix := by
    unfold proofPrefix
    exact hm.append (by rw [magic16_size]; exact hbody)
  simpa [MatchesAt, prefix_size] using hall

/-- In-Lean equality between `proofBytes37` and the 65,372 bytes loaded from
`step3_withdrawal_C1_to_C2.proof.bin` (`leBytes 64952 withdrawalPrefixNat ++ withdrawalTail.map Nat.toUInt8`). -/
theorem proofBytes37_eq_fixture :
    proofBytes37 = leBytes 64952 withdrawalPrefixNat ++ withdrawalTail.map Nat.toUInt8 := by
  unfold proofBytes37 proofHints
  rw [proofPrefix_eq_leBytes]

#print axioms proofPrefix_eq_leBytes
#print axioms proofBytes37_eq_fixture
#print axioms withdrawal_bytes
#print axioms withdrawal_take16
#print axioms withdrawal_magic_pin5
#print axioms withdrawal_byte6_eq_70
#print axioms format_swapMagic_proofBytes37
#print axioms hint_first
end V2.Refine.Fwd8
