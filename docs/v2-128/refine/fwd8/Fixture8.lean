import fwd8.RealOrder8

/-!
The last 420 bytes contain five inverse hints per queried fibre. The first
coordinate suffices to identify the fibre because the line nodes are distinct.
The frozen V2-PIN-3 withdrawal (`5406a314...`, `ASPIS5FG`, byte-identical to
`model4/withdrawal.bin`) is represented as a structured concatenation of its 14
sized wire segments (storing each word array and sibling table as a single
little-endian `Nat` literal, with `octets` for 32-byte digests/salts/siblings
and `encoded` for canonical M31 words), verified in-place against
`SPL-withdrawal-fee37.bin` at elaboration so every slice, `wordsOK`,
`openingsAt`, and `format` proof reduces symbolically in constant time.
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

/-! ### Compact symbolic byte builders for the frozen V2-PIN-3 withdrawal (`5406a314`) -/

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

/- Read the exact frozen V2-PIN-3 withdrawal binary (`5406a314...`, `ASPIS5FG`,
   byte-identical to `model4/withdrawal.bin`) at elaboration. Emit `withdrawalHead`
   as the full 64,952-char literal (for `RefinePin3Probe`) and pack each of the 14
   wire segments into a compact `Nat` literal (~135 `Expr.lit` nodes total). -/
open Lean Elab Command in
run_cmd do
  let file := ((System.FilePath.mk (← getFileName)).parent.getD ".") / "SPL-withdrawal-fee37.bin"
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
    checkZero (32440 + 32 * 338) (32 * 9) &&
    checkZero (43544 + 32 * 338) (32 * 9) &&
    checkZero (54648 + 32 * 298) (32 * 9) &&
    ((List.range 6).all fun r => checkWordsCanon (64472 + 80 * r) 20)
  unless okChecks do throwError "Structured format check failed on SPL-withdrawal-fee37.bin"

  let magic16 := (bs.extract 0 16).data.toList.map UInt8.toNat
  let text := String.ofList ((bs.extract 0 64952).data.toList.map fun x => Char.ofNat x.toNat)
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
  let sib0_2 := (List.range 82).map fun k => rdNat (32440 + 32 * (256 + k)) 32
  let sib1_0 := (List.range 128).map fun k => rdNat (43544 + 32 * k) 32
  let sib1_1 := (List.range 128).map fun k => rdNat (43544 + 32 * (128 + k)) 32
  let sib1_2 := (List.range 82).map fun k => rdNat (43544 + 32 * (256 + k)) 32
  let sib2_0 := (List.range 128).map fun k => rdNat (54648 + 32 * k) 32
  let sib2_1 := (List.range 128).map fun k => rdNat (54648 + 32 * (128 + k)) 32
  let sib2_2 := (List.range 42).map fun k => rdNat (54648 + 32 * (256 + k)) 32
  let finalRoundsNat := (List.range 6).map fun r => rdNat (64472 + 80 * r) 80
  let tail := (bs.extract 64952 65372).data.toList.map UInt8.toNat

  let add (n : Name) (ty v : Expr) := liftCoreM <| addDecl <| Declaration.defnDecl
    (.mk (.mk n [] ty) v .abbrev .safe [n])
  add `V2.Refine.Fwd8.withdrawalMagic16 (toTypeExpr (List Nat)) (toExpr magic16)
  add `V2.Refine.Fwd8.withdrawalHead (mkConst ``String) (mkStrLit text)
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

/-! ### Structured wire segments of `5406a314` (`proofBytes37`) -/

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
  segSibs 338 sibAt0 9 ++
  segSibs 338 sibAt1 9 ++
  segSibs 298 sibAt2 9 ++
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

/-- Rewriting `Pin3Wire.swapMagic proofBytes37` swaps byte 6 of `proofMagic16` from `'F'` to `'B'`
while leaving `proofBody ++ proofHints` untouched. -/
theorem swapMagic_proofBytes37_eq :
    Pin3Wire.swapMagic proofBytes37 =
      ("ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) ++ proofBody ++ proofHints := by
  have hlen : proofBytes37.length = 65372 := withdrawal_size
  have h6 : proofBytes37[6]? = some 70 := by
    rw [proofBytes37, proofPrefix, List.append_assoc,
      List.getElem?_append_left (by rw [magic16_size]; decide)]
    unfold proofMagic16 withdrawalMagic16; decide
  have ht6 : proofBytes37.take 6 = proofMagic16.take 6 := by
    rw [proofBytes37, proofPrefix, List.append_assoc,
      List.take_append_of_le_length (by rw [magic16_size]; decide)]
  have hd7 : proofBytes37.drop 7 = proofMagic16.drop 7 ++ proofBody ++ proofHints := by
    rw [proofBytes37, proofPrefix, List.append_assoc,
      List.drop_append_of_le_length (by rw [magic16_size]; decide), List.append_assoc]
  unfold Pin3Wire.swapMagic
  rw [ite_eq_left hlen, ht6, h6, hd7]
  simp only [Option.getD_some]
  have hm : proofMagic16.take 6 ++ [66] ++ proofMagic16.drop 7 =
      "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
    unfold proofMagic16 withdrawalMagic16; decide
  change proofMagic16.take 6 ++ [66] ++ (proofMagic16.drop 7 ++ proofBody ++ proofHints) = _
  rw [← List.append_assoc, ← List.append_assoc, hm]

/-- Parametric `format` lemma for any structured proof `hdr ++ l ++ (List.ofFn os).flatten ++ r`:
keeps the kernel proof completely independent of the concrete bytes of `l` and `r`. -/
theorem format_structured (hdr l r : Bytes) (os : Fin 21 → Bytes)
    (hhdr : hdr = "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0)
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
  segSibs 338 sibAt0 9 ++
  segSibs 338 sibAt1 9 ++
  segSibs 298 sibAt2 9 ++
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
      ("ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) ++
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

theorem withdrawal_magic_pin3 :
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

#print axioms withdrawal_bytes
#print axioms withdrawal_take16
#print axioms withdrawal_magic_pin3
#print axioms withdrawal_byte6_eq_70
#print axioms format_swapMagic_proofBytes37
#print axioms hint_first
end V2.Refine.Fwd8
