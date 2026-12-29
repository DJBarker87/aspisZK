import nkmodel.Primitives
import b3model.Base
import Rank5.P5.Matrices

/-!
# Split-Key Payment AIR Relation (`V2-PIN-8` / `NKSPLIT`)

Defines the 139-link copy schedule (`edgesNK`), the 215-active / 809-inactive row
mask (`inactiveNK`), and the split-key payment AIR (`fixedNK`, `chunkNK`,
`initialNK`, `paymentNK`, `lanesNK`, `baseNK`, `AirNK`).

Changes from `b3model.Base` (`V2-PIN-5`/`6`/`7`, 138 links, 213 active rows),
matching `docs/v2-128/nksplit/overlay.py` line by line:
1. Block 3 is removed from `fixedNK` and becomes the authentication sponge
   (`AUTH_DOMAIN = 0x41530009`, length `10`, absorption chunk `10`).
2. Block 0 becomes the split-owner compression (`OWNER_TWEAK = 0x41531007` in lane 23,
   initial lanes `0..9` and `20..22` zero, lanes `10..19` unconstrained at row 0 and
   bound by copy link 138 to row 59 lanes `0..9`, absorption chunk `10` for `nk`).
3. Link 138 (`tag = 0x4400008a`, unconditional `kind = 0`) copies Block 3 output
   `row 59[0..9]` (`ak`) to Block 0 initial `row 0[10..19]`. Rows `0` and `59`
   (coefficient-order indices `0` and `752`) become active, giving `215` active rows
   and `809` inactive rows.
-/

noncomputable section
namespace V2.Sound.IOP.Payment

open Polynomial Finset V2Model.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev LinkNK := Fin 139

/-- The 139 copy links: the 138 B3 links plus link 138 copying Block 3 output
`row 59[0..9]` (`ak`) to Block 0 initial `row 0[10..19]`. -/
def edgesNK : List Edge :=
  edgesB3 ++ [⟨0, 0, ⟨59, 0, 0, 10⟩, ⟨0, 0, 10, 10⟩⟩]

theorem countNK : edgesNK.length = 139 := by
  rw [edgesNK, List.length_append, countB3]
  rfl

def edgeNK (i : LinkNK) : Edge :=
  edgesNK[i.val]'(by rw [countNK]; exact i.isLt)

theorem edgeNK_lt (i : Fin 138) : edgeNK ⟨i.val, by omega⟩ = edgeB3 i := by
  unfold edgeNK edgeB3 edgesNK
  exact List.getElem_append_left (by rw [countB3]; exact i.isLt)

theorem edgeNK_138 : edgeNK ⟨138, by decide⟩ = ⟨0, 0, ⟨59, 0, 0, 10⟩, ⟨0, 0, 10, 10⟩⟩ := by
  unfold edgeNK
  simp only [edgesNK, List.getElem_append_right (by rw [countB3] : edgesB3.length ≤ 138),
    countB3, Nat.sub_self, List.getElem_singleton]

/-- Inactive row indicator in coefficient order (`j ∈ 0..1023`): `809` inactive rows
(`215` active rows, adding logical rows `0` and `59` at coefficient indices `0` and `752`). -/
def inactiveNK (j : ℕ) : Bool :=
  let r := V2.ZK.Concrete.row j
  V2.ZK5.Concrete.inactive j && !(r == 0 || r == 59)

theorem inactiveNK_changed :
    (List.range 1024).filter (fun j => inactiveNK j != V2.ZK5.Concrete.inactive j) = [0, 752] := by
  decide +kernel

theorem inactiveNK_count :
    ((List.range 1024).filter (fun j => inactiveNK j)).length = 809 := by
  decide +kernel

theorem activeNK_count :
    ((List.range 1024).filter (fun j => !inactiveNK j)).length = 215 := by
  decide +kernel

theorem row_0_eq : V2.ZK.Concrete.row 0 = 0 := by decide
theorem row_752_eq : V2.ZK.Concrete.row 752 = 59 := by decide

section StatementDefs
variable (s : Statement)

def enabledNK (i : LinkNK) : Bool :=
  let a := edgeNK i
  match a.kind with
  | 0 => true
  | 1 => s.transfer
  | 2 => !s.transfer
  | 3 => !(s.appendIndex.testBit a.level)
  | _ => s.appendIndex.testBit a.level

theorem enabledNK_lt (i : Fin 138) :
    enabledNK s ⟨i.val, by omega⟩ = enabledB3 s i := by
  unfold enabledNK enabledB3
  rw [edgeNK_lt]
  rfl

theorem enabledNK_138 : enabledNK s ⟨138, by decide⟩ = true := by
  unfold enabledNK
  rw [edgeNK_138]
  rfl

def tagNK (i : LinkNK) : F := algebraMap M F ((0x44000000 + i.val : ℕ) : M)

theorem distinctNK : Function.Injective tagNK := by
  intro i j eq
  have h := congrArg ZMod.val ((algebraMap M F).injective eq)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold p; omega),
    Nat.mod_eq_of_lt (by unfold p; omega)] at h
  exact Fin.ext (by omega)

def patternNK (a : BaseTrace) (i : LinkNK) (e : Endpoint) : F[X] :=
  C (tagNK i) + X * ∑ k ∈ Finset.range e.width, C (cell a e.r (e.start + k)) * X ^ k

theorem constantNK (a : BaseTrace) (i : LinkNK) (e : Endpoint) :
    (patternNK a i e).coeff 0 = tagNK i := by
  simp [patternNK]

theorem coefficientNK (a : BaseTrace) (i : LinkNK) (e : Endpoint) (k : ℕ) (hk : k < e.width) :
    (patternNK a i e).coeff (k + 1) = cell a e.r (e.start + k) := by
  rw [patternNK, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, finsetSum_coeff, sum_eq_single k]
  · rw [coeff_C_mul_X_pow]; simp
  · intro j _ ne
    rw [coeff_C_mul_X_pow]; simp [Ne.symm ne]
  · exact fun hn => (hn (mem_range.mpr hk)).elim

def differenceNK (a : BaseTrace) (_ : Link) : F[X] :=
  if ∀ i : LinkNK, enabledNK s i = true →
      patternNK a i (edgeNK i).src = patternNK a i (edgeNK i).dst
  then 0 else 1

theorem connectedNK (a : BaseTrace) (i : LinkNK) (h : differenceNK s a 0 = 0)
    (on : enabledNK s i = true) (k : ℕ)
    (hs : k < (edgeNK i).src.width) (hd : k < (edgeNK i).dst.width) :
    cell a (edgeNK i).src.r ((edgeNK i).src.start + k) =
    cell a (edgeNK i).dst.r ((edgeNK i).dst.start + k) := by
  unfold differenceNK at h
  split at h
  · rename_i ok
    rw [← coefficientNK a i _ k hs, ← coefficientNK a i _ k hd, ok i on]
  · exact (one_ne_zero h).elim

/-- Zero-initialised blocks in the split-key circuit: Block 3 is removed from `fixedNK`
because it computes `ak = H(0x41530009, sk)`. -/
def fixedNK (b : ℕ) : Prop :=
  s.transfer = false ∧ (b = 27 ∨ b = 28 ∨ b = 32)

/-- Absorption chunk size per block in the split-key circuit (`nksplit/overlay.py`):
Block 3 absorbs 10 words (`sk`), Block 0 absorbs 10 words (`nk`), squeeze blocks 29
and 32 have threshold 0 (with D1 domain words added at lane 0). -/
def chunkNK (b : ℕ) : ℕ :=
  if fixedNK s b ∨ b = 29 ∨ b = 32 then 0
  else if b = 26 then 6
  else if b = 2 ∨ b = 31 ∨ b = 28 then 8
  else if b = 0 ∨ b = 3 ∨ node b then 10
  else 14

/-- Initial-row constraints per block in the split-key circuit (`nksplit/overlay.py`):
- Block 0: lanes `10..19` unconstrained (bound by link 138 to `ak`), lane `23 = OWNER_TWEAK`,
  all other initial lanes zero;
- Node blocks (`4..24, 33..56`): identical to B3 (`0x41531006` + occupancy bit at blocks 4 and 33,
  `0x41531005` at other nodes);
- Block 3: `AUTH_DOMAIN = 0x41530009` at lane 14, length `10` at lane 15;
- Block 25 (`0x41530002`, length 20), note blocks (`0x41530003`, length 22), and `fixedNK`
  blocks (all zero). -/
def initialNK (b : ℕ) (z : State) (i : ℕ) : F :=
  if b = 0 then
    if 10 ≤ i ∧ i < 20 then 0
    else z i - algebraMap M F (if i = 23 then ownerTweak else 0)
  else if node b then
    if (10 ≤ i ∧ i < 20 ∧ ¬(b = 33 ∧ s.transfer = false)) ∨ (b = 4 ∧ i = 22)
    then 0 else z i - algebraMap M F (suffixB3 b (outputBit s b) i)
  else if fixedNK s b ∨ note s b ∨ b = 3 ∨ b = 25 then
    let dom : F :=
      if b = 3 then algebraMap M F authDomain
      else if b = 25 then 0x41530002
      else if note s b then 0x41530003
      else 0
    let len : F :=
      if b = 3 then 10
      else if b = 25 then 20
      else if note s b then 22
      else 0
    z i - (if i = 14 then dom else if i = 15 then len else 0)
  else 0

/-- All 96 payment constraint lanes at logical row `r` for the split-key circuit. -/
def paymentNK (r : ℕ) (z y x : State) (i : ℕ) : F :=
  if i < 24 then
    if r = 1017 then occB3 z i
    else if r % 16 = 0 then initialNK s (r / 16) z i else 0
  else if i < 48 then
    if r / 16 < 57 ∧ r % 16 = 12 ∧ chunkNK s (r / 16) ≤ i - 24 then
      z (i - 24) - algebraMap M F (domainWordB3 s (r / 16) (i - 24))
    else if 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1 then path z y (i - 24) else 0
  else if i < 84 then
    if r = 1008 ∨ r = 1010 ∨ r = 1012 then amount z y x (i - 48)
    else if r = 1014 then conservation s z y (i - 48) else 0
  else if h : i < 94 then digests s r z ⟨i - 84, by omega⟩
  else scalar s r z i

def lanesNK (a : BaseTrace) (i : Row) (j : Fin 31) : F :=
  let r := (number i).val
  let z := cell a r
  let y := cell a (r + 1)
  let x := cell a (r ^^^ 12)
  if j.val < 7 then poseidon r z y x j.val else pack (paymentNK s r z y x) (j.val - 7)

def baseNK (D : Geometry M F G) : Relation M F where
  lanes a := lanesNK s (ordered D a)
  copies a := differenceNK s (ordered D a)

open V2.SimSound in
theorem normPaymentNK (r : ℕ) (z y x : State) (i : ℕ) :
    paymentNK (normStmt s) r z y x i = paymentNK s r z y x i := by
  unfold paymentNK
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · exact digests_normStmt s r z _
  · exact scalar_normStmt s r z i

open V2.SimSound in
theorem normBaseNK (D : Geometry M F G) : baseNK (normStmt s) D = baseNK s D := by
  have e : lanesNK (normStmt s) = lanesNK s := by
    funext a i j
    simp only [lanesNK, show paymentNK (normStmt s) = paymentNK s from
      funext fun r => funext fun z => funext fun y => funext fun x => funext (normPaymentNK s r z y x)]
  unfold baseNK
  have ec : differenceNK (normStmt s) = differenceNK s := by
    funext a l
    unfold differenceNK
    have he : enabledNK (normStmt s) = enabledNK s := by
      funext i
      unfold enabledNK
      cases (edgeNK i).kind <;> rfl
    simp only [he]
  rw [e, ec]

/-- Indexed 139-link AIR validity predicate: every Poseidon2 and payment lane vanishes,
and every enabled link among the 139 copy edges has matching source and destination patterns. -/
def AirNK (D : Geometry M F G) (a : Witness M) : Prop :=
  let v := ordered D a
  (∀ i j, lanesNK s v i j = 0) ∧
  ∀ i : LinkNK, enabledNK s i = true →
    patternNK v i (edgeNK i).src = patternNK v i (edgeNK i).dst

theorem exactAirNK (D : Geometry M F G) (a : Witness M) :
    AirNK s D a ↔ Valid (baseNK s D) a := by
  unfold AirNK Valid baseNK differenceNK
  dsimp only
  constructor
  · rintro ⟨h, c⟩
    exact ⟨h, fun _ => ite_eq_left c⟩
  · rintro ⟨h, c⟩
    have e := c 0
    split at e
    · exact ⟨h, by assumption⟩
    · exact (one_ne_zero e).elim

attribute [irreducible] differenceNK

end StatementDefs

#print axioms countNK
#print axioms inactiveNK_changed
#print axioms inactiveNK_count
#print axioms activeNK_count
#print axioms distinctNK
#print axioms connectedNK
#print axioms normBaseNK
#print axioms exactAirNK
end V2.Sound.IOP.Payment
