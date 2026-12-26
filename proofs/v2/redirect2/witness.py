"""Generate a key-parametric withdrawal witness from pinned P15/NonVacuity.lean."""
from hashlib import sha256
from pathlib import Path
import re

path = Path(__file__).resolve().parents[1] / "lean436/Priv/P15/NonVacuity.lean"
source = path.read_bytes()
if sha256(source).hexdigest() != "5d19e157f922ed366cb6f291730ed58183150d29a6d425211d35ae6676f31382":
    raise ValueError("P15 source mismatch")
lines = source.decode().splitlines()


def section(start, end):
    return "\n".join(lines[start - 1:end])


assert lines[436].strip() == "def wSk : StateM := fun c => if c < 10 then ((7 + c : ℕ) : M) else 0"
assert lines[568].strip() == "theorem wData_validPublic : Payment.validPublic wData := by"
assert lines[587].strip() == "def wPublic : PublicPayment where"
assert lines[683].strip() == "have hcarry : Payment.carry wStmt = 0 := by unfold Payment.carry wStmt wData; decide"
assert lines[1507].strip() == "rw [hrest, neg_add_cancel]"

preamble = section(251, 263) + "\n\n" + section(272, 431)
body = section(438, 1508)

old_valid = section(569, 586)
new_valid = """theorem wData_validPublic : Payment.validPublic wData := by
  have hcarry : Payment.carry wData.toStatement = 0 := by
    dsimp [Payment.carry, Payment.Public.toStatement, wData]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨wAddrOne_ne_zero, wAddrOne_ne_zero, by dsimp [wData]; decide, ?_, ?_⟩
    · constructor
      · intro h; exact absurd h (by dsimp [wData]; decide)
      · intro h; exact absurd h wAddrOne_ne_zero
    · intro _; exact ⟨by dsimp [wData]; decide, by dsimp [wData]; decide, wAddrOne_ne_zero⟩
  · refine ⟨rfl, rfl, rfl, by dsimp [wData]; decide, rfl, fun j hj hne => ?_⟩
    rw [hcarry] at hne ⊢
    simp [wData, hne]
  · refine ⟨by dsimp [wData]; decide, fun _ => rfl, fun j _ _ => rfl⟩
  · refine ⟨by dsimp [wData]; decide, ?_, fun j hj hbit => ?_⟩
    · intro h; exact absurd h (by dsimp [wData]; decide)
    · have hj0 : j ≠ 0 := by
        intro h0; subst h0; exact absurd hbit (by dsimp [wData]; decide)
      simp [wData, hj0]"""
assert old_valid in body
body = body.replace(old_valid, new_valid, 1)

body = body.replace(
    "have hcarry : Payment.carry wStmt = 0 := by unfold Payment.carry wStmt wData; decide",
    "have hcarry : Payment.carry wStmt = 0 := by dsimp [Payment.carry, Payment.Public.toStatement, wStmt, wData]; decide",
    1,
)
body = body.replace(
    "exact absurd hen (by decide)",
    "exact absurd hen (by dsimp [Payment.enabled, Payment.Public.toStatement, wStmt, wData]; decide)",
)

for old, new in (
    (r"\bif_pos\b", "ite_eq_left"),
    (r"\bif_neg\b", "ite_eq_right"),
    (r"\bdif_pos\b", "dite_eq_left"),
    (r"\bdif_neg\b", "dite_eq_right"),
):
    preamble = re.sub(old, new, preamble)
    body = re.sub(old, new, body)

print("""import OwnerGame
import Priv.V2GeomLink

noncomputable section
namespace V2.Redirect2.Keyed
open V2.Sound V2.Sound.RO V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK V2.ZK.Honest
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK.P15 V2.ZK.GeomLink V2.Redirect V2.Redirect2 V2.Sound.Geom
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

""")
print(preamble)
print("""
/-- Arbitrary ten-word owner key parameter for the symbolic withdrawal trace. -/
class KeyParam where
  sk : Key

variable [KeyParam]

def wSk : StateM := fun c => if h : c < 10 then KeyParam.sk ⟨c, h⟩ else 0
""")
print(body)
print("""
end V2.Redirect2.Keyed

namespace V2.Redirect2
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15 V2.ZK.GeomLink V2.Redirect V2.Sound.Geom
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Fixed public salt shared across the symbolic withdrawal family. -/
def demoSalt : Key := fun i =>
  if i.val < 4 then ((110 + i.val : ℕ) : M) else ((200 + (i.val - 4) : ℕ) : M)

def keyInput (sk : Key) : Input20 :=
  fun i => if h : i.val < 10 then sk ⟨i.val, h⟩ else demoSalt ⟨i.val - 10, by omega⟩

/-- Public withdrawal derived purely from `(pk, serial)` without touching the secret key. -/
def pubAbs1 (pk : Key) : StateM :=
  fun c => if h : c < 10 then pk ⟨c, h⟩ else if c < 14 then ((100 + c : ℕ) : M) else 0
def pubOut1 (pk : Key) : StateM := blockState Keyed.wInit1 (pubAbs1 pk) 11
def pubOut2 (pk : Key) : StateM := blockState (pubOut1 pk) Keyed.wAbs2 11
def pubAbs30 (pk : Key) : StateM :=
  fun c => if h : c < 10 then pk ⟨c, h⟩ else if c < 14 then ((300 + c : ℕ) : M) else 0
def pubOut30 (pk : Key) : StateM := blockState Keyed.wInit1 (pubAbs30 pk) 11
def pubOut31 (pk : Key) : StateM := blockState (pubOut30 pk) Keyed.wAbs31 11
def pubMerkleHash (pk : Key) : ℕ → StateM
  | 0 => pubOut2 pk
  | m + 1 => blockState (Keyed.wNodeInit 0) (Keyed.wDigestAbs (pubMerkleHash pk m)) 11
def pubAfter0 (pk : Key) : StateM := blockState (Keyed.wNodeInit 0) (Keyed.wDigestAbs (pubOut31 pk)) 11
def pubAppHash (pk : Key) : ℕ → StateM
  | 0 => pubAfter0 pk
  | level + 1 => blockState (Keyed.wNodeInit (Keyed.wEmptyState level)) (Keyed.wDigestAbs (pubAppHash pk level)) 11

def pubData (pk serial : Key) : Payment.Public where
  transfer := false
  asset := 1
  fee := 37
  amount := 100
  anchor := fun k => pubMerkleHash pk 24 k.val
  nullifier := serial
  recipient := fun _ => 0
  change := fun k => pubOut31 pk k.val
  nextRoot := fun k => pubAppHash pk 20 k.val
  appendIndex := 0
  frontier := Payment.emptyAt
  after := fun j => if j = 0 then (fun k => pubAfter0 pk k.val) else Payment.emptyAt j
  pool := wAddrOne
  domain := wAddrOne
  payout := wAddrOne
  destination := wAddrOne
  livePool := wAddrOne
  liveDomain := wAddrOne
  sequenceNumber := 0
  next := 1
  current := Payment.emptyAt 20

theorem pubData_valid (pk serial : Key) : Payment.validPublic (pubData pk serial) := by
  have hcarry : Payment.carry (pubData pk serial).toStatement = 0 := by
    dsimp [Payment.carry, Payment.Public.toStatement, pubData]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨wAddrOne_ne_zero, wAddrOne_ne_zero, by dsimp [pubData]; decide, ?_, ?_⟩
    · constructor
      · intro h; exact absurd h (by dsimp [pubData]; decide)
      · intro h; exact absurd h wAddrOne_ne_zero
    · intro _; exact ⟨by dsimp [pubData]; decide, by dsimp [pubData]; decide, wAddrOne_ne_zero⟩
  · refine ⟨rfl, rfl, rfl, by dsimp [pubData]; decide, rfl, fun j hj hne => ?_⟩
    rw [hcarry] at hne ⊢
    simp [pubData, hne]
  · refine ⟨by dsimp [pubData]; decide, fun _ => rfl, fun j _ _ => rfl⟩
  · refine ⟨by dsimp [pubData]; decide, ?_, fun j hj hbit => ?_⟩
    · intro h; exact absurd h (by dsimp [pubData]; decide)
    · have hj0 : j ≠ 0 := by
        intro h0; subst h0; exact absurd hbit (by dsimp [pubData]; decide)
      simp [pubData, hj0]

def pubPayment (pk serial : Key) : PublicPayment where
  data := pubData pk serial
  valid := pubData_valid pk serial
  envelope := ⟨⟨0, by decide⟩, wAddrOne⟩
  fingerprints := fun _ => 0

def keyTrace (sk : Key) : IOP.Witness M := @Keyed.wTraceLog ⟨sk⟩

private theorem keyed_abs1_eq (sk : Key) :
    @Keyed.wAbs1 ⟨sk⟩ = pubAbs1 (owner sk) := by
  funext c
  unfold Keyed.wAbs1 pubAbs1 Keyed.wPk owner Keyed.wSk Keyed.wInit0
  by_cases h10 : c < 10
  · simp only [h10, ↓reduceIte, ↓reduceDIte]
  · simp only [h10, ↓reduceIte, ↓reduceDIte]

private theorem keyed_abs30_eq (sk : Key) :
    @Keyed.wAbs30 ⟨sk⟩ = pubAbs30 (owner sk) := by
  funext c
  unfold Keyed.wAbs30 pubAbs30 Keyed.wPk owner Keyed.wSk Keyed.wInit0
  by_cases h10 : c < 10
  · simp only [h10, ↓reduceIte, ↓reduceDIte]
  · simp only [h10, ↓reduceIte, ↓reduceDIte]

private theorem keyed_out2_eq (sk : Key) :
    @Keyed.wOut2 ⟨sk⟩ = pubOut2 (owner sk) := by
  unfold Keyed.wOut2 Keyed.wOut1 pubOut2 pubOut1
  rw [keyed_abs1_eq]

private theorem keyed_out31_eq (sk : Key) :
    @Keyed.wOut31 ⟨sk⟩ = pubOut31 (owner sk) := by
  unfold Keyed.wOut31 Keyed.wOut30 pubOut31 pubOut30
  rw [keyed_abs30_eq]

private theorem keyed_merkle_eq (sk : Key) : ∀ m,
    @Keyed.wMerkleHash ⟨sk⟩ m = pubMerkleHash (owner sk) m
  | 0 => keyed_out2_eq sk
  | m + 1 => by
    unfold Keyed.wMerkleHash pubMerkleHash
    rw [keyed_merkle_eq sk m]

private theorem keyed_after0_eq (sk : Key) :
    @Keyed.wAfter0 ⟨sk⟩ = pubAfter0 (owner sk) := by
  unfold Keyed.wAfter0 pubAfter0
  rw [keyed_out31_eq]

private theorem keyed_app_eq (sk : Key) : ∀ l,
    @Keyed.wAppHash ⟨sk⟩ l = pubAppHash (owner sk) l
  | 0 => keyed_after0_eq sk
  | l + 1 => by
    unfold Keyed.wAppHash pubAppHash
    rw [keyed_app_eq sk l]

private theorem keyed_out26_eq (sk : Key) :
    (fun k : Fin 10 => @Keyed.wOut26 ⟨sk⟩ k.val) = nf (keyInput sk) := by
  have h1 : @Keyed.wAbs25 ⟨sk⟩ = Redirect.first (keyInput sk) := by
    funext c
    unfold Keyed.wAbs25 Keyed.wSk Redirect.first keyInput demoSalt
    by_cases h10 : c < 10
    · simp [h10, show c < 14 by omega]
    · by_cases h14 : c < 14
      · simp only [h10, h14, ↓reduceIte, ↓reduceDIte, show c - 10 < 4 by omega]
        exact congrArg (Nat.cast : ℕ → M) (by omega)
      · simp [h10, h14]
  have h2 : Keyed.wAbs26 = Redirect.second (keyInput sk) := by
    funext c
    unfold Keyed.wAbs26 Redirect.second keyInput demoSalt
    by_cases h6 : c < 6
    · simp only [h6, ↓reduceIte, ↓reduceDIte, show ¬(14 + c < 10) by omega,
        show ¬(14 + c - 10 < 4) by omega]
      exact congrArg (Nat.cast : ℕ → M) (by omega)
    · simp [h6]
  funext k
  unfold Keyed.wOut26 Keyed.wOut25 nf
  rw [h1, h2]; rfl

theorem keyData_eq (sk : Key) :
    @Keyed.wData ⟨sk⟩ = pubData (owner sk) (nf (keyInput sk)) := by
  have ha : (fun k : Fin 10 => @Keyed.wMerkleHash ⟨sk⟩ 24 k.val) =
      (fun k : Fin 10 => pubMerkleHash (owner sk) 24 k.val) :=
    funext fun k => congrFun (keyed_merkle_eq sk 24) k.val
  have hnf := keyed_out26_eq sk
  have hc : (fun k : Fin 10 => @Keyed.wOut31 ⟨sk⟩ k.val) =
      (fun k : Fin 10 => pubOut31 (owner sk) k.val) :=
    funext fun k => congrFun (keyed_out31_eq sk) k.val
  have hr : (fun k : Fin 10 => @Keyed.wAppHash ⟨sk⟩ 20 k.val) =
      (fun k : Fin 10 => pubAppHash (owner sk) 20 k.val) :=
    funext fun k => congrFun (keyed_app_eq sk 20) k.val
  have haf : (fun j => if j = 0 then (fun k : Fin 10 => @Keyed.wAfter0 ⟨sk⟩ k.val) else Payment.emptyAt j) =
      (fun j => if j = 0 then (fun k : Fin 10 => pubAfter0 (owner sk) k.val) else Payment.emptyAt j) := by
    funext j
    split_ifs
    · exact funext fun k => congrFun (keyed_after0_eq sk) k.val
    · rfl
  unfold Keyed.wData pubData
  rw [ha, hnf, hc, hr, haf]
  rfl

theorem keyTrace_opening (sk : Key) : Redirect.opening (keyTrace sk) = keyInput sk := by
  funext i
  unfold Redirect.opening V2.Redirect.word keyTrace Keyed.wTraceLog keyInput demoSalt
  by_cases h14 : i.val < 14
  · simp only [h14, ↓reduceIte, show i.val % 27 = i.val by omega,
      show (412 : ℕ) % 1024 = 412 by decide, Equiv.apply_symm_apply,
      show (412 : ℕ) ≠ 1023 by decide]
    have hb : @Keyed.wTraceRaw ⟨sk⟩ 412 i.val = @Keyed.wAbs25 ⟨sk⟩ i.val := by
      unfold Keyed.wTraceRaw blockRowM Keyed.wBlockAbs
      simp [show i.val < 24 by omega]
    rw [hb]
    unfold Keyed.wAbs25 Keyed.wSk
    by_cases h10 : i.val < 10
    · simp [h10]
    · simp only [h10, h14, ↓reduceIte, ↓reduceDIte, show i.val - 10 < 4 by omega]
      exact congrArg (Nat.cast : ℕ → M) (by omega)
  · simp only [h14, ↓reduceIte, show (i.val - 14) % 27 = i.val - 14 by omega,
      show (428 : ℕ) % 1024 = 428 by decide, Equiv.apply_symm_apply,
      show (428 : ℕ) ≠ 1023 by decide]
    have hb : @Keyed.wTraceRaw ⟨sk⟩ 428 (i.val - 14) = Keyed.wAbs26 (i.val - 14) := by
      unfold Keyed.wTraceRaw blockRowM Keyed.wBlockAbs
      simp [show i.val - 14 < 24 by omega]
    rw [hb]
    unfold Keyed.wAbs26
    simp only [show i.val - 14 < 6 by omega, show ¬(i.val < 10) by omega,
      show ¬(i.val - 10 < 4) by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg (Nat.cast : ℕ → M) (by omega)

attribute [local irreducible] Keyed.wTraceLog in
theorem keyTrace_valid (sk : Key) :
    Valid (Payment.relation (pubPayment (owner sk) (nf (keyInput sk))).data.toStatement v2Geometry)
      (keyTrace sk) := by
  have h : Valid (Payment.relation (@Keyed.wData ⟨sk⟩).toStatement v2Geometry) (keyTrace sk) := by
    rw [payment_relation_v2Geometry]
    exact @Keyed.wTraceLog_valid ⟨sk⟩
  rw [keyData_eq sk] at h
  exact h

theorem keyTrace_normal (sk : Key) :
    V2.ZK.Campaign.Seeded.Online.Wire.Joint.normal (coeffWitness (keyTrace sk)) :=
  @Keyed.wTraceCoeff_normal ⟨sk⟩

#print axioms pubData_valid
#print axioms keyTrace_valid
#print axioms keyTrace_normal
#print axioms keyTrace_opening
end V2.Redirect2
""")
