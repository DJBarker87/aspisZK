import AspisRRSalt8Shape3
import AspisRRSalt8Touch

/-! RR-SALT round 9, item 1: the node tag as a parameter of the tree grammar of
`CampaignShape3`.

Round 8 built the trees of the three salt families with the node input `0x12 || left || right`
fixed (`Fixed.nodeAddress`). The owner decided (23 November 2026) to domain-separate Merkle node
hashing, so the node tag will change. This module restates the grammar with the tag `τ` as a
parameter and proves that every round-8 object is the instance `τ = 0x12`.

* `nodeAddrT τ l r = [τ] ++ bytes l ++ bytes r` (`nodeAddrT_default`: at `0x12` it is
  `Fixed.nodeAddress`); `famValueT`, `famLogT`, `famNodesT` are `famValue`, `famLog`, `famNodes`
  with the node address `nodeAddrT τ` (`famValueT_default`, `famLogT_default`: at `0x12` the value and the log are the round-8 functions;
  `famNodesT` has the same definition as round 8's `famNodes` with `nodeAddrT 0x12 = Fixed.nodeAddress`,
  and round 8's module that defines it is not imported here).
* Facts that hold for every tag: the length of the log (`famLogT_length_18`, 524,287), the node
  address ends in the right child's value (`nodeAddrT_suffix`), is injective in the pair of child
  values (`nodeAddrT_inj`), and depends on the salt vector only through the salts of its own
  leaves (`famLogT_congr`). Disjointness of the address kinds needs the tag to differ from the
  other two first bytes: a leaf address begins with `0x10` (`famAddr_ne_nodeT`, premise
  `τ ≠ 16`), a derivation address with `0x61` (`nodeAddrT_ne_frame`, premise `τ ≠ 97`), and two
  node tags give different addresses (`nodeAddrT_ne_of_tag`).
* `CampaignShape3T n` is `CampaignShape3 n` with the field `nodeTag` and the two inequalities
  above. They are model facts about the tag (true for `0x12`), not hypotheses of any security
  theorem. `withNodeTag S τ` is any shape with any admissible tag; `shapeN3T`, `shapeR3T` are
  the two instances at a given tag, `shapeN3T0`, `shapeR3T0` at `0x12`. Defined over a shape:
  `treeLogT`, `nodeAddrsT`, `NodeHit3T`, `nNodeC`; proved: `treeLogT_length`,
  `hidAddr_ne_nodeT`, `nodeT_ne_derive`, `treeLogT_default` (at `0x12` the log is round 8's
  `treeLog`), `node_guess3T` (the counting half of `NodeHit3` for any tag, with the same
  multiplier `nAtt * nFam * 262143`) and its instances `genR2_node_guess_T`,
  `genN_node_guess_T`.

What this is not. The `gen` field of `CampaignShape3T` is still the experiment of the underlying
shape (`genN`, `genR2`), whose published code builds its tree with `0x12`
(`shape3T_published_tree` says exactly that, at the tag `0x12`). For another tag the program that
queries the tree changes; the tag parameter here is the model of the tree and of the oracle
addresses only. No probability beyond the counting half is proved here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt9
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
open AspisRR.RoundSalt7 AspisRR.RoundSalt8
attribute [local instance] Classical.propDecidable

/-! ### The grammar with the node tag as a parameter -/

/-- The oracle input of an internal node with tag `τ`: `τ || left || right`. -/
def nodeAddrT (τ : Fin 256) (l r : State) : Bytes := [τ] ++ bytes l ++ bytes r

theorem nodeAddrT_default (l r : State) : nodeAddrT 0x12 l r = Fixed.nodeAddress l r := rfl

/-- The value of the node at height `n` and index `i` of the perfect tree, node tag `τ`. -/
def famValueT (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    Nat → Nat → State
  | 0, i => K (famAddr f pay σ i)
  | n + 1, i => K (nodeAddrT τ (famValueT τ f pay σ K n (2 * i))
      (famValueT τ f pay σ K n (2 * i + 1)))

/-- The queries of the build of the tree, in postorder, with their answers; node tag `τ`. -/
def famLogT (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    Nat → Nat → List (Bytes × State)
  | 0, i => [(famAddr f pay σ i, K (famAddr f pay σ i))]
  | n + 1, i => famLogT τ f pay σ K n (2 * i) ++ famLogT τ f pay σ K n (2 * i + 1) ++
      [(nodeAddrT τ (famValueT τ f pay σ K n (2 * i)) (famValueT τ f pay σ K n (2 * i + 1)),
        famValueT τ f pay σ K (n + 1) i)]

/-- The internal-node addresses of the tree, in postorder; node tag `τ`. -/
def famNodesT (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    Nat → Nat → List Bytes
  | 0, _ => []
  | n + 1, i => famNodesT τ f pay σ K n (2 * i) ++ famNodesT τ f pay σ K n (2 * i + 1) ++
      [nodeAddrT τ (famValueT τ f pay σ K n (2 * i)) (famValueT τ f pay σ K n (2 * i + 1))]

/-- At the tag `0x12` the values, the log and the node addresses are round 8's. -/
theorem famValueT_default (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    ∀ n i, famValueT 0x12 f pay σ K n i = famValue f pay σ K n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    simp only [famValueT, famValue, ih]
    rfl

theorem famLogT_default (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    ∀ n i, famLogT 0x12 f pay σ K n i = famLog f pay σ K n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    simp only [famLogT, famLog, ih, famValueT_default]
    rfl

/-! ### Facts for every tag -/

theorem famLogT_length (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State)
    (n i : Nat) : (famLogT τ f pay σ K n i).length = 2 ^ (n + 1) - 1 := by
  induction n generalizing i with
  | zero => simp [famLogT]
  | succ n ih =>
    simp only [famLogT, List.length_append, ih, List.length_singleton]
    have h := Nat.one_le_two_pow (n := n + 1)
    rw [pow_succ 2 (n + 1)]
    omega

theorem famLogT_length_18 (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State)
    (K : Bytes → State) : (famLogT τ f pay σ K 18 0).length = 524287 := by
  rw [famLogT_length]
  norm_num

theorem famNodesT_length (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State)
    (n i : Nat) : (famNodesT τ f pay σ K n i).length = 2 ^ n - 1 := by
  induction n generalizing i with
  | zero => simp [famNodesT]
  | succ n ih =>
    simp only [famNodesT, List.length_append, ih, List.length_singleton]
    have h := Nat.one_le_two_pow (n := n)
    rw [pow_succ 2 n]
    omega

theorem nodeAddrT_head (τ : Fin 256) (l r : State) : (nodeAddrT τ l r).head? = some τ := by
  simp [nodeAddrT]

theorem nodeAddrT_suffix (τ : Fin 256) (l r : State) :
    AspisRR.Round123.seedSuffix (nodeAddrT τ l r) = bytes r := by
  have hl : (bytes l).length = 32 := by simp [bytes]
  have hr : (bytes r).length = 32 := by simp [bytes]
  unfold AspisRR.Round123.seedSuffix nodeAddrT
  have e : ([τ] ++ bytes l ++ bytes r).length - 32 = ([τ] ++ bytes l).length := by
    simp [hl, hr]
  rw [e, List.drop_left' rfl]

/-- The node address determines the pair of child values. -/
theorem nodeAddrT_inj (τ : Fin 256) (l r l' r' : State) (e : nodeAddrT τ l r = nodeAddrT τ l' r') :
    l = l' ∧ r = r' := by
  have hl : (bytes l).length = 32 := by simp [bytes]
  have hl' : (bytes l').length = 32 := by simp [bytes]
  unfold nodeAddrT at e
  have e1 : [τ] ++ (bytes l ++ bytes r) = [τ] ++ (bytes l' ++ bytes r') := by
    simpa only [List.append_assoc] using e
  have e2 := List.append_cancel_left e1
  obtain ⟨a, b⟩ := List.append_inj e2 (by rw [hl, hl'])
  exact ⟨ReadScope.bytes_injective a, ReadScope.bytes_injective b⟩

/-- A leaf address is not a node address of any tag other than `0x10`. -/
theorem famAddr_ne_nodeT (τ : Fin 256) (hτ : τ ≠ 16) (f : Nat) (pay : Nat → Bytes)
    (σ : Nat → State) (u : Nat) (l r : State) : famAddr f pay σ u ≠ nodeAddrT τ l r := by
  intro e
  have h := congrArg List.head? e
  rw [famAddr_head, nodeAddrT_head] at h
  exact hτ (Option.some.inj h).symm

/-- A derivation address (first byte `0x61`) is not a node address of any tag other than `0x61`. -/
theorem nodeAddrT_ne_frame (τ : Fin 256) (hτ : τ ≠ 97) (l r : State) (b nn : State) (tag : Fin 256)
    (i : Fin (2 ^ 32)) (s : State) : nodeAddrT τ l r ≠ Round121.saltFrame b nn tag i s := by
  intro e
  obtain ⟨rr, hr⟩ := saltFrame_head b nn tag i s
  have h := congrArg List.head? e
  rw [hr, nodeAddrT_head] at h
  exact hτ (Option.some.inj h)

/-- Node addresses of two different tags differ. -/
theorem nodeAddrT_ne_of_tag (τ τ' : Fin 256) (hτ : τ ≠ τ') (l r l' r' : State) :
    nodeAddrT τ l r ≠ nodeAddrT τ' l' r' := by
  intro e
  have h := congrArg List.head? e
  rw [nodeAddrT_head, nodeAddrT_head] at h
  exact hτ (Option.some.inj h)

/-- The tree depends on the salt vector only at its own leaves, for every tag. -/
theorem famLogT_congr (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ σ' : Nat → State) (K : Bytes → State) :
    ∀ (n i : Nat), (∀ u, i * 2 ^ n ≤ u → u < (i + 1) * 2 ^ n → σ u = σ' u) →
      famLogT τ f pay σ K n i = famLogT τ f pay σ' K n i ∧
      famValueT τ f pay σ K n i = famValueT τ f pay σ' K n i := by
  intro n
  induction n with
  | zero =>
    intro i h
    have := h i (by simp) (by simp)
    refine ⟨?_, ?_⟩ <;> simp only [famLogT, famValueT, famAddr, this]
  | succ n ih =>
    intro i h
    have hl := ih (2 * i) (fun u h1 h2 => h u (by rw [pow_succ]; nlinarith)
      (by rw [pow_succ]; nlinarith))
    have hr := ih (2 * i + 1) (fun u h1 h2 => h u (by rw [pow_succ]; nlinarith)
      (by rw [pow_succ]; nlinarith))
    have hv : famValueT τ f pay σ K (n + 1) i = famValueT τ f pay σ' K (n + 1) i := by
      simp only [famValueT, hl.2, hr.2]
    refine ⟨?_, hv⟩
    simp only [famLogT, hl.1, hr.1, hl.2, hr.2, hv]

/-- Every internal-node address of the tree ends in the value of one cell of the tree. -/
theorem famNodesT_suffix (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    ∀ (n i : Nat) (x : Bytes), x ∈ famNodesT τ f pay σ K n i →
      ∃ h j, h < n ∧ AspisRR.Round123.seedSuffix x = bytes (famValueT τ f pay σ K h j) := by
  intro n
  induction n with
  | zero => intro i x hx; simp [famNodesT] at hx
  | succ n ih =>
    intro i x hx
    simp only [famNodesT, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨h, j, hh, e⟩ := ih (2 * i) x hx
      exact ⟨h, j, by omega, e⟩
    · obtain ⟨h, j, hh, e⟩ := ih (2 * i + 1) x hx
      exact ⟨h, j, by omega, e⟩
    · subst hx
      exact ⟨n, 2 * i + 1, by omega, nodeAddrT_suffix _ _ _⟩

/-- Every internal-node address of the tree is a query of its log. -/
theorem famNodesT_mem_log (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    ∀ (n i : Nat) (x : Bytes), x ∈ famNodesT τ f pay σ K n i →
      ∃ v, (x, v) ∈ famLogT τ f pay σ K n i := by
  intro n
  induction n with
  | zero => intro i x hx; simp [famNodesT] at hx
  | succ n ih =>
    intro i x hx
    simp only [famNodesT, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨v, hv⟩ := ih (2 * i) x hx
      exact ⟨v, by simp only [famLogT, List.mem_append]; exact Or.inl (Or.inl hv)⟩
    · obtain ⟨v, hv⟩ := ih (2 * i + 1) x hx
      exact ⟨v, by simp only [famLogT, List.mem_append]; exact Or.inl (Or.inr hv)⟩
    · subst hx
      exact ⟨famValueT τ f pay σ K (n + 1) i, by simp [famLogT]⟩

/-! ### `CampaignShape3` with a node tag -/

/-- `CampaignShape3` with the tag of the internal-node hash. The two inequalities say that node
addresses are a third kind, distinct from leaf addresses (first byte `0x10`) and derivation
addresses (first byte `0x61`). A model fact about the tag, not a hypothesis of any security
theorem. -/
structure CampaignShape3T (n : Nat) extends CampaignShape3 n where
  nodeTag : Fin 256
  nodeTag_ne_leaf : nodeTag ≠ 16
  nodeTag_ne_derive : nodeTag ≠ 97

/-- A shape with any admissible node tag. -/
def withNodeTag {n : Nat} (S : CampaignShape3 n) (τ : Fin 256) (h1 : τ ≠ 16) (h2 : τ ≠ 97) :
    CampaignShape3T n :=
  { S with nodeTag := τ, nodeTag_ne_leaf := h1, nodeTag_ne_derive := h2 }

/-- The model's one-family shape at node tag `τ`. -/
def shapeN3T (n : Nat) (τ : Fin 256) (h1 : τ ≠ 16) (h2 : τ ≠ 97) : CampaignShape3T n :=
  withNodeTag (shapeN3 n) τ h1 h2

/-- The real run's three-family shape at node tag `τ`. -/
def shapeR3T (P : PubData) (acc : AccFn) (n : Nat)
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes)
    (τ : Fin 256) (h1 : τ ≠ 16) (h2 : τ ≠ 97) : CampaignShape3T n :=
  withNodeTag (shapeR3 P acc n W) τ h1 h2

/-- The shapes at the tag of today's emission. -/
def shapeN3T0 (n : Nat) : CampaignShape3T n := shapeN3T n 0x12 (by decide) (by decide)

def shapeR3T0 (P : PubData) (acc : AccFn) (n : Nat)
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes) :
    CampaignShape3T n := shapeR3T P acc n W 0x12 (by decide) (by decide)

namespace CampaignShape3T
variable {n : Nat} (S : CampaignShape3T n)

/-- The log of the tree of attempt `k` and family `f` of call `m`, with the shape's node tag. -/
def treeLogT (t : S.Tape) (H : Bytes → State) (m k f : Nat) : List (Bytes × State) :=
  famLogT S.nodeTag f (S.pay t H m f) (S.salt t H m k f) H 18 0

/-- The internal-node addresses of that tree. -/
def nodeAddrsT (t : S.Tape) (H : Bytes → State) (m k f : Nat) : List Bytes :=
  famNodesT S.nodeTag f (S.pay t H m f) (S.salt t H m k f) H 18 0

/-- The number of internal nodes of all trees of one call. -/
def nNodeC : Nat := S.nAtt * S.nFam * 262143

/-- `NodeHit` over a shape with a node tag. -/
def NodeHit3T (t : S.Tape) (H : Bytes → State) (m : Nat) (W : List (Bytes × State)) : Prop :=
  ∃ e ∈ W, ∃ k f, k < S.nAtt ∧ f < S.nFam ∧ e.1 ∈ S.nodeAddrsT t H m k f

theorem treeLogT_length (t : S.Tape) (H : Bytes → State) (m k f : Nat) :
    (S.treeLogT t H m k f).length = 524287 := famLogT_length_18 _ _ _ _ _

theorem nodeAddrsT_length (t : S.Tape) (H : Bytes → State) (m k f : Nat) :
    (S.nodeAddrsT t H m k f).length = 262143 := by
  unfold nodeAddrsT
  rw [famNodesT_length]
  norm_num

/-- A leaf address is never a node address. -/
theorem hidAddr_ne_nodeT (t : S.Tape) (H : Bytes → State) (m k f p : Nat) (l r : State) :
    S.hidAddr t H m k f p ≠ nodeAddrT S.nodeTag l r :=
  famAddr_ne_nodeT _ S.nodeTag_ne_leaf _ _ _ _ _ _

/-- A node address is never a derivation address. -/
theorem nodeT_ne_derive (t : S.Tape) (m k f p : Nat) (l r : State) :
    nodeAddrT S.nodeTag l r ≠ S.deriveF t m k f p := by
  intro e
  obtain ⟨rr, hr⟩ := S.deriveF_head t m k f p
  have h := congrArg List.head? e
  rw [hr, nodeAddrT_head] at h
  exact S.nodeTag_ne_derive (Option.some.inj h)

/-- At the tag `0x12` the tree is round 8's tree of the underlying shape. -/
theorem treeLogT_default (h : S.nodeTag = 0x12) (t : S.Tape) (H : Bytes → State)
    (m k f : Nat) : S.treeLogT t H m k f = S.toCampaignShape3.treeLog t H m k f := by
  unfold treeLogT CampaignShape3.treeLog
  rw [h, famLogT_default]

/-- The counting half of `NodeHit3T`, for every tag: a fixed list contains an internal-node
address of some attempt and family of one call with mass at most
`|qs| * nAtt * nFam * 262143 / 2^256`, for address families whose members end in a coordinate. -/
theorem node_guess3T {N : Nat} (qs : List Bytes)
    (e : Fin S.nAtt × Fin S.nFam × Fin 262143 → Fin N)
    (A : (Fin N → State) → Fin S.nAtt × Fin S.nFam × Fin 262143 → Bytes)
    (hA : ∀ w c, AspisRR.Round123.seedSuffix (A w c) = bytes (w (e c))) :
    mean (fun w : Fin N → State =>
      if ∃ q ∈ qs, ∃ c, q = A w c then (1 : ℚ) else 0) ≤
      (qs.length : ℚ) * ((S.nAtt * S.nFam * 262143 : Nat) : ℚ) / (2 : ℚ)^256 := by
  have h := suffix_guess (ι := Fin S.nAtt × Fin S.nFam × Fin 262143) e qs A hA
  have hc : Fintype.card (Fin S.nAtt × Fin S.nFam × Fin 262143) =
      S.nAtt * S.nFam * 262143 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hc] at h
  exact h

end CampaignShape3T

#print axioms famValueT_default
#print axioms famLogT_default
#print axioms famLogT_length_18
#print axioms famNodesT_length
#print axioms nodeAddrT_suffix
#print axioms nodeAddrT_inj
#print axioms famAddr_ne_nodeT
#print axioms nodeAddrT_ne_frame
#print axioms nodeAddrT_ne_of_tag
#print axioms famLogT_congr
#print axioms famNodesT_suffix
#print axioms famNodesT_mem_log
#print axioms shapeN3T0
#print axioms shapeR3T0
#print axioms CampaignShape3T.treeLogT_length
#print axioms CampaignShape3T.hidAddr_ne_nodeT
#print axioms CampaignShape3T.nodeT_ne_derive
#print axioms CampaignShape3T.treeLogT_default
#print axioms CampaignShape3T.node_guess3T
end AspisRR.RoundSalt9
end
