import AspisRRSalt8Trees

/-! RR-SALT round 8, item 1 (part 2): `CampaignShape3`, `CampaignShape2` extended by the trees of
all salt families, and its two instances `shapeN3` (the model's `genN`: one family) and `shapeR3`
(the real run `genR2`: three families, eight attempts).

`CampaignShape3 n` extends `CampaignShape2 n` with: the number of families `nFam`; the
family-indexed derivation addresses `deriveF t m k f p` (call `m`, attempt `k`, family `f`, leaf
`p`), which for family 0 are the shape's `derive` (`deriveF_zero`), carry the seed of their
attempt (`deriveF_suffix`), determine the family, the leaf and the seed (`deriveF_inj`) and begin
with the byte 0x61 (`deriveF_head`, so they are never a leaf address, which begins with 0x10, nor a
node address, 0x12); and the payload table `pay` of the leaves (any function of the tape, the oracle,
the call, the family and the leaf). It is not a hypothesis of any security theorem and has no field
stating a probability or a security conclusion.

Defined over a shape: `salt` (the salt vector of an attempt and family: the oracle answers at the
`deriveF` addresses), `hidAddr` (the leaf address of leaf `p`: `0x10 || tag || payload || salt`,
built with `famAddr`), `treeLog` (the log of the tree of an attempt and family) and `IsHid` (an
address is a leaf address of call `m`, of some attempt, family and leaf).

Instances. `asShape3` turns any `CampaignShape2` into a one-family shape from its `derive`
(attempt `k`, leaf `p` is `derive t m (k * 262144 + p)`); `shapeN3 n` is that for `shapeN2 n` with
the model's zero payload. `shapeR3 P acc n W` has three families, `deriveF t m k f p = addrR P m
(tapeOf t m) k f p` and the payload `payFam f (W t H m f)` for an arbitrary word table `W`; its
experiment is `genR2` (`shapeR3_gen`), because its `CampaignShape2` is `shapeR2' P acc n`.
Every field of both is an earlier theorem or a short proof from them; nothing is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt8
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
open AspisRR.RoundSalt7
attribute [local instance] Classical.propDecidable

structure CampaignShape3 (n : Nat) extends CampaignShape2 n where
  /-- Number of salt families. -/
  nFam : Nat
  nFam_pos : 0 < nFam
  nFam_le : nFam ≤ 3
  /-- Family-indexed derivation addresses: call, attempt, family, leaf. -/
  deriveF : Tape → Nat → Nat → Nat → Nat → Bytes
  deriveF_zero : ∀ t m k p, k < nAtt → p < 262144 →
    deriveF t m k 0 p = derive t m (k * 262144 + p)
  deriveF_suffix : ∀ t m k f p, m < n → k < nAtt → f < nFam → p < 262144 →
    seedOf (deriveF t m k f p) =
      bytes (seedVal (seedFun tapeEquiv carDefault t (seedCoord m k)))
  deriveF_inj : ∀ t m k f p m' k' f' p', m < n → m' < n → k < nAtt → k' < nAtt →
    f < nFam → f' < nFam → p < 262144 → p' < 262144 →
    deriveF t m k f p = deriveF t m' k' f' p' →
    f = f' ∧ p = p' ∧
      seedVal (seedFun tapeEquiv carDefault t (seedCoord m k)) =
        seedVal (seedFun tapeEquiv carDefault t (seedCoord m' k'))
  deriveF_head : ∀ t m k f p, ∃ r, deriveF t m k f p = 97 :: r
  /-- Payload of leaf `u` of family `f` of call `m`. -/
  pay : Tape → (Bytes → State) → Nat → Nat → Nat → Bytes

namespace CampaignShape3
variable {n : Nat} (S : CampaignShape3 n)

/-- The salt vector of attempt `k` and family `f` of call `m`: the oracle answers at the
derivation addresses (0 outside the `2^18` leaves). -/
def salt (t : S.Tape) (H : Bytes → State) (m k f : Nat) : Nat → State :=
  fun u => if u < 262144 then H (S.deriveF t m k f u) else 0

/-- The oracle input of leaf `p` of the tree of attempt `k` and family `f` of call `m`. -/
def hidAddr (t : S.Tape) (H : Bytes → State) (m k f p : Nat) : Bytes :=
  famAddr f (S.pay t H m f) (S.salt t H m k f) p

/-- The log of the tree of attempt `k` and family `f` of call `m`. -/
def treeLog (t : S.Tape) (H : Bytes → State) (m k f : Nat) : List (Bytes × State) :=
  famLog f (S.pay t H m f) (S.salt t H m k f) H 18 0

/-- `x` is the oracle input of a leaf of some attempt and family of call `m`. -/
def IsHid (t : S.Tape) (H : Bytes → State) (m : Nat) (x : Bytes) : Prop :=
  ∃ k f p, k < S.nAtt ∧ f < S.nFam ∧ p < 262144 ∧ x = S.hidAddr t H m k f p

theorem hidAddr_suffix (t : S.Tape) (H : Bytes → State) (m k f p : Nat) (hp : p < 262144) :
    AspisRR.Round123.seedSuffix (S.hidAddr t H m k f p) = bytes (H (S.deriveF t m k f p)) := by
  unfold hidAddr
  rw [famAddr_suffix]
  simp only [salt, hp, ite_true]

theorem treeLog_length (t : S.Tape) (H : Bytes → State) (m k f : Nat) :
    (S.treeLog t H m k f).length = 524287 := famLog_length_18 _ _ _ _

/-- A leaf address is never a derivation address. -/
theorem hidAddr_ne_derive (t : S.Tape) (H : Bytes → State) (m k f p m' k' f' p' : Nat) :
    S.hidAddr t H m k f p ≠ S.deriveF t m' k' f' p' := by
  intro e
  obtain ⟨r, hr⟩ := S.deriveF_head t m' k' f' p'
  have h := congrArg List.head? e
  rw [hr] at h
  unfold hidAddr at h
  rw [famAddr_head] at h
  simp at h

theorem hidAddr_ne_node (t : S.Tape) (H : Bytes → State) (m k f p : Nat) (l r : State) :
    S.hidAddr t H m k f p ≠ Fixed.nodeAddress l r := famAddr_ne_node _ _ _ _ _ _

/-- Leaf addresses of different families are different. -/
theorem hidAddr_family_ne (t : S.Tape) (H : Bytes → State) (m k k' p p' : Nat) (f f' : Fin 3)
    (h : f ≠ f') : S.hidAddr t H m k f.val p ≠ S.hidAddr t H m k' f'.val p' :=
  famAddr_family_ne f f' h _ _ _ _ _ _

end CampaignShape3

/-! ### One-family shapes from `CampaignShape2` -/

theorem idx_lt_nAddr {n : Nat} (S : CampaignShape2 n) (k p : Nat) (hk : k < S.nAtt)
    (hp : p < 262144) : k * 262144 + p < S.nAddr := by
  rw [S.nAddr_eq]
  nlinarith

def asShape3 {n : Nat} (S : CampaignShape2 n)
    (pay : S.Tape → (Bytes → State) → Nat → Nat → Nat → Bytes)
    (hd : ∀ t a i, ∃ r, S.derive t a i = 97 :: r) : CampaignShape3 n where
  toCampaignShape2 := S
  nFam := 1
  nFam_pos := Nat.one_pos
  nFam_le := by omega
  deriveF := fun t m k _ p => S.derive t m (k * 262144 + p)
  deriveF_zero := fun t m k p _ _ => rfl
  deriveF_suffix := fun t m k f p hm hk hf hp => by
    have hlt := idx_lt_nAddr S k p hk hp
    have hatt : S.att (k * 262144 + p) = k := by
      rw [(S.layout _ hlt).2]
      omega
    show S.seedOf (S.derive t m (k * 262144 + p)) = _
    rw [S.derive_slice, S.seedAt_eq t m _ hm hlt, hatt]
  deriveF_inj := fun t m k f p m' k' f' p' hm hm' hk hk' hf hf' hp hp' e => by
    have hlt := idx_lt_nAddr S k p hk hp
    have hlt' := idx_lt_nAddr S k' p' hk' hp'
    obtain ⟨h1, h2⟩ := S.derive_inj t m m' _ _ hlt hlt' e
    have a1 := (S.layout _ hlt).1
    have a2 := (S.layout _ hlt').1
    have a3 : S.att (k * 262144 + p) = k := by rw [(S.layout _ hlt).2]; omega
    have a4 : S.att (k' * 262144 + p') = k' := by rw [(S.layout _ hlt').2]; omega
    refine ⟨by omega, by omega, ?_⟩
    rw [S.seedAt_eq t m _ hm hlt, S.seedAt_eq t m' _ hm' hlt', a3, a4] at h2
    exact h2
  deriveF_head := fun t m k f p => hd t m _
  pay := pay

theorem n_head (tape : Nat → State) (a i : Nat) : ∃ r, deriveN tape a i = 97 :: r :=
  ⟨_, rfl⟩

def shapeN3 (n : Nat) : CampaignShape3 n :=
  asShape3 (shapeN2 n) (fun _ _ _ _ _ => List.replicate 480 0)
    (fun t a i => n_head (extTape t) a i)

theorem shapeN3_gen {n : Nat} (t : Fin n → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) :
    (shapeN3 n).gen t C D = genN (extTape t) C D := shapeN2_gen t C D

/-! ### The real run with its three families -/

/-- The family as a `Fin 3` (every family index of the shape is below 3). -/
def fin3 (f : Nat) : Fin 3 := ⟨f % 3, Nat.mod_lt _ (by norm_num)⟩

theorem fin3_val (f : Nat) (h : f < 3) : (fin3 f).val = f := Nat.mod_eq_of_lt h

theorem r3_seed {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ) (m k : Nat) (hm : m < n)
    (hk : k < 8) :
    tapeOf t m k =
      (seedFun (Equiv.refl (Fin (8 * n) → RoundSalt2.NZ)) (Classical.arbitrary RoundSalt2.NZ) t
        (8 * m + k)).1 := by
  rw [tapeOf_at t m k hm hk]
  have hc : 8 * m + k < 8 * n := by omega
  simp only [seedFun, hc, dite_true]
  rfl

theorem saltFrame_head (b nn : State) (tag : Fin 256) (i : Fin (2 ^ 32)) (s : State) :
    ∃ r, Round121.saltFrame b nn tag i s = 97 :: r := by
  unfold Round121.saltFrame
  rw [AspisRR.Round123.salt_domain]
  exact ⟨_, rfl⟩

theorem r3_zero (P : PubData) (acc : AccFn) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (m k p : Nat) (hp : p < 262144) :
    addrR P m (tapeOf t m) k (fin3 0) (finPos p) =
      (shapeR2 P acc n).derive t m (k * 262144 + p) := by
  rw [shapeR2_derive_at P acc n t m k p hp]
  have e : finPos p = ⟨p, hp⟩ := Fin.ext (by simp only [finPos]; omega)
  rw [e]
  rfl

theorem r3_suffix (P : PubData) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (m k f p : Nat) (hm : m < n) (hk : k < 8) :
    AspisRR.Round123.seedSuffix (addrR P m (tapeOf t m) k (fin3 f) (finPos p)) =
      bytes (seedFun (Equiv.refl (Fin (8 * n) → RoundSalt2.NZ))
        (Classical.arbitrary RoundSalt2.NZ) t (8 * m + k)).1 := by
  rw [addrR_suffix, r3_seed t m k hm hk]

theorem r3_inj (P : PubData) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (m k f p m' k' f' p' : Nat) (hm : m < n) (hm' : m' < n) (hk : k < 8) (hk' : k' < 8)
    (hf : f < 3) (hf' : f' < 3) (hp : p < 262144) (hp' : p' < 262144)
    (e : addrR P m (tapeOf t m) k (fin3 f) (finPos p) =
      addrR P m' (tapeOf t m') k' (fin3 f') (finPos p')) :
    f = f' ∧ p = p' ∧
      (seedFun (Equiv.refl (Fin (8 * n) → RoundSalt2.NZ))
        (Classical.arbitrary RoundSalt2.NZ) t (8 * m + k)).1 =
      (seedFun (Equiv.refl (Fin (8 * n) → RoundSalt2.NZ))
        (Classical.arbitrary RoundSalt2.NZ) t (8 * m' + k')).1 := by
  obtain ⟨_, _, ht, hi, hs⟩ := AspisRR.Round123.salt_fields _ _ _ _ _ _ _ _ _ _ e
  have hfi := RoundSalt2.famTag_injective ht
  have hfv : f = f' := by
    have := congrArg Fin.val hfi
    rw [fin3_val f hf, fin3_val f' hf'] at this
    exact this
  have hpv : p = p' := by
    have := congrArg Fin.val (RoundSalt2.idx32_injective hi)
    simp only [finPos] at this
    rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp'] at this
    exact this
  refine ⟨hfv, hpv, ?_⟩
  rw [← r3_seed t m k hm hk, ← r3_seed t m' k' hm' hk']
  exact hs

def shapeR3 (P : PubData) (acc : AccFn) (n : Nat)
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes) :
    CampaignShape3 n where
  toCampaignShape2 := shapeR2' P acc n
  nFam := 3
  nFam_pos := by norm_num
  nFam_le := le_rfl
  deriveF := fun t m k f p => addrR P m (tapeOf t m) k (fin3 f) (finPos p)
  deriveF_zero := fun t m k p _ hp => r3_zero P acc t m k p hp
  deriveF_suffix := fun t m k f p hm hk _ _ => r3_suffix P t m k f p hm hk
  deriveF_inj := fun t m k f p m' k' f' p' hm hm' hk hk' hf hf' hp hp' e =>
    r3_inj P t m k f p m' k' f' p' hm hm' hk hk' hf hf' hp hp' e
  deriveF_head := fun t m k f p => saltFrame_head _ _ _ _ _
  pay := fun t H m f u => payFam f (W t H m (fin3 f)) u

theorem shapeR3_gen (P : PubData) (acc : AccFn) {n : Nat}
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes)
    (t : Fin (8 * n) → RoundSalt2.NZ) (C : CampN n) (D : LiteralByteProtocol.Decoder) :
    (shapeR3 P acc n W).gen t C D = genR2 P acc (tapeOf t) C D :=
  shapeR2'_gen P acc t C D

/-- The tree of the shape `shapeR3` is the tree of the real run at the same attempt and family. -/
theorem shapeR3_treeLog (P : PubData) (acc : AccFn) {n : Nat}
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes)
    (t : Fin (8 * n) → RoundSalt2.NZ) (H : Bytes → State) (m k : Nat) (f : Fin 3) :
    (shapeR3 P acc n W).treeLog t H m k f.val =
      realTree P (tapeOf t m) H (fun g => W t H m g) m k f := by
  have hs : (shapeR3 P acc n W).salt t H m k f.val = realSalts P (tapeOf t m) H m k f := by
    funext u
    unfold CampaignShape3.salt realSalts
    by_cases hu : u < 262144
    · simp only [hu, ite_true, dite_true]
      show H (addrR P m (tapeOf t m) k (fin3 f.val) (finPos u)) = _
      have e1 : fin3 f.val = f := Fin.ext (fin3_val f.val f.isLt)
      have e2 : finPos u = ⟨u, hu⟩ := Fin.ext (by simp only [finPos]; omega)
      rw [e1, e2]
    · simp only [hu, ite_false, dite_false]
  unfold CampaignShape3.treeLog realTree
  rw [hs]
  have e1 : fin3 f.val = f := Fin.ext (fin3_val f.val f.isLt)
  show famLog f.val (payFam f.val (W t H m (fin3 f.val))) _ H 18 0 = _
  rw [e1]

#print axioms shapeN3
#print axioms shapeN3_gen
#print axioms shapeR3
#print axioms shapeR3_gen
#print axioms shapeR3_treeLog
#print axioms CampaignShape3.hidAddr_suffix
#print axioms CampaignShape3.hidAddr_ne_derive
#print axioms CampaignShape3.hidAddr_family_ne
end AspisRR.RoundSalt8
end
