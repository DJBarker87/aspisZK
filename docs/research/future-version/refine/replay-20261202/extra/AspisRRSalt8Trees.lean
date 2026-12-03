import AspisRRSalt7Shape2
import AspisRRSalt7Inventory

/-! RR-SALT round 8, item 1 (part 1): the Merkle trees of the three salt families, as the pinned
prover builds them, at the level of oracle addresses and answers.

Pinned prover (wallet pin 881b95545d0), the lines this module follows:
* families 0 and 1 (trees C1 and C2): `Commitment::build` (host_commitment.rs 117-161) takes the
  tag `C1_TAG = 0x71` or `C2_TAG = 0xf1` (host_commitment.rs 147-148; merkle.rs 15-16), and
  `salted_leaves` (host_commitment.rs 390-397) sets, for every leaf index `u < 2^18`,
  `leaves[u] = private_leaf_hash_with_digest(hash, tag, &bytes[..at], salts.get(u))`, where
  `bytes` is the concatenation of four rows (`leaf_bytes`, host_commitment.rs 380-388; a lane
  contributes 4 bytes below lane 26 and 16 bytes otherwise, `leaf_row_bytes` 369-378).
* family 2 (the folded tree): `folded_leaves` (prover.rs 571-585, tree built at 458) sets, for `u < 2^18`, the value
  `values[0..128]` to the four 32-byte encodings of `word[4u..4u+4]` when `u < 2^16` and 128 zero
  bytes otherwise, and `leaves[u] = private_leaf_hash_with_digest(hash, 0x72, &values, salts.get(u))`.
* leaf hash (state_only_private_merkle.rs 40-47): the oracle input is `0x10 || tag || value || salt`
  with a 32-byte salt; node hash (multiproof.rs 21, 49-51): the input is
  `0x12 || left || right`, with `BinaryTree::new` building 18 levels over the `2^18` leaves.
* every family's salt vector is `derive_private_salts` (prover.rs 411-422): leaf `u` of family `f`
  of an attempt has the salt whose oracle input is the 138-byte frame `addrR P m s k f u`.

Model of the grammar. `payFam f w u` is the payload of leaf `u`; `w` is a table of byte rows (the
lane bytes of the committed words); its content is NOT modelled: every statement below holds for
every table, including tables that depend on the tape and on the oracle. `famAddr f pay sigma u` is
the leaf address, `famValue` and `famLog` are the node values and the log of the perfect tree of
height 18 (`HashTree.perfect 18 0`, the shape of the model's honest tree), with node inputs
`Fixed.nodeAddress`. `realSalts P s H m k f` is the salt vector of family `f` of attempt `k` of
call `m`: the oracle answers at the real addresses. `realTree` is the log of that family's tree.

Proved: `famLog_length` (a tree of height 18 has 2^19 - 1 queries: 2^18 leaf and 2^18 - 1 node
queries); `famAddr_suffix` (a leaf address ends in its salt); `famAddr_family_ne` (the three
families have distinct leaf addresses for every payload and salt); `famAddr_head` and
`node_head` (leaf addresses begin with 0x10, node addresses with 0x12, derivation addresses with
0x61: three disjoint kinds); `famLog_zero_eq` (the family-0 tree with the model's zero payload
is `Round163Core.indexedLog`, so the model's honest tree is the family-0 instance);
`famLog_congr` (the tree depends on the salt vector only at its own leaves);
`genR2_tree_family0` (the tree the real run's published code builds is `realTree` of family 0 at
the attempt where the sampler stopped, with the model's zero payload).
NOT proved here: that the rejected attempts' trees are queried by the model's program (genR2 does
not query them; they are addresses of the model only); the values of the payload table. -/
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
attribute [local instance] Classical.propDecidable

/-! ### The grammar of one tree -/

/-- The tree of family `f`: C1, C2, the folded tree. -/
def famT : Nat → Tree
  | 0 => Tree.C1
  | 1 => Tree.C2
  | _ => Tree.folded

/-- Payload of leaf `u` of family `f` from a table `w` of byte rows. -/
def payFam (f : Nat) (w : Nat → Bytes) (u : Nat) : Bytes :=
  if f = 2 ∧ 65536 ≤ u then List.replicate 128 0
  else w (4 * u) ++ w (4 * u + 1) ++ w (4 * u + 2) ++ w (4 * u + 3)

/-- The oracle input of leaf `u` of a tree of family `f`: `0x10 || tag || payload || salt`. -/
def famAddr (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (u : Nat) : Bytes :=
  Fixed.saltedLeafAddress (Round84.treeTag (famT f)) (pay u) (σ u)

/-- The value of the node at height `n` and index `i` of the perfect tree. -/
def famValue (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    Nat → Nat → State
  | 0, i => K (famAddr f pay σ i)
  | n + 1, i => K (Fixed.nodeAddress (famValue f pay σ K n (2 * i))
      (famValue f pay σ K n (2 * i + 1)))

/-- The queries of the build of the tree, in postorder, with their answers. -/
def famLog (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    Nat → Nat → List (Bytes × State)
  | 0, i => [(famAddr f pay σ i, K (famAddr f pay σ i))]
  | n + 1, i => famLog f pay σ K n (2 * i) ++ famLog f pay σ K n (2 * i + 1) ++
      [(Fixed.nodeAddress (famValue f pay σ K n (2 * i)) (famValue f pay σ K n (2 * i + 1)),
        famValue f pay σ K (n + 1) i)]

theorem famLog_length (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State)
    (n i : Nat) : (famLog f pay σ K n i).length = 2 ^ (n + 1) - 1 := by
  induction n generalizing i with
  | zero => simp [famLog]
  | succ n ih =>
    simp only [famLog, List.length_append, ih, List.length_singleton]
    have h := Nat.one_le_two_pow (n := n + 1)
    rw [pow_succ 2 (n + 1)]
    omega

theorem famLog_length_18 (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    (famLog f pay σ K 18 0).length = 524287 := by
  rw [famLog_length]
  norm_num

/-! ### Addresses -/

theorem famAddr_suffix (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (u : Nat) :
    AspisRR.Round123.seedSuffix (famAddr f pay σ u) = bytes (σ u) := by
  have hl : (famAddr f pay σ u).length - 32 =
      ([16, Round84.treeTag (famT f)] ++ pay u).length := by
    simp only [famAddr, Fixed.saltedLeafAddress, BinMerkle32Leaf.leafInput, List.length_append,
      List.length_cons, List.length_nil, bytes_length]
    omega
  unfold AspisRR.Round123.seedSuffix
  rw [hl]
  simp only [famAddr, Fixed.saltedLeafAddress, BinMerkle32Leaf.leafInput]
  exact List.drop_left' (by simp)

theorem famAddr_head (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (u : Nat) :
    (famAddr f pay σ u).head? = some 16 := by
  simp [famAddr, Fixed.saltedLeafAddress, BinMerkle32Leaf.leafInput]

theorem node_head (l r : State) : (Fixed.nodeAddress l r).head? = some 0x12 := by
  simp [Fixed.nodeAddress]

theorem node_suffix (l r : State) :
    AspisRR.Round123.seedSuffix (Fixed.nodeAddress l r) = bytes r := by
  have hl : (bytes l).length = 32 := by simp [bytes]
  have hr : (bytes r).length = 32 := by simp [bytes]
  unfold AspisRR.Round123.seedSuffix Fixed.nodeAddress
  have e : ([0x12] ++ bytes l ++ [0xFF] ++ bytes r).length - 32 = ([0x12] ++ bytes l ++ [0xFF]).length := by
    simp [hl, hr]
  rw [e, List.drop_left' rfl]

theorem famT_tag (f : Fin 3) : Round84.treeTag (famT f.val) = RoundSalt2.famTag f := by
  fin_cases f <;> rfl

/-- The three families have distinct leaf addresses for every payload and salt. -/
theorem famAddr_family_ne (f g : Fin 3) (hfg : f ≠ g) (pay pay' : Nat → Bytes)
    (σ σ' : Nat → State) (u v : Nat) : famAddr f.val pay σ u ≠ famAddr g.val pay' σ' v := by
  intro e
  have h1 := congrArg (fun l : Bytes => l[1]?) e
  simp only [famAddr, Fixed.saltedLeafAddress, BinMerkle32Leaf.leafInput, famT_tag] at h1
  simp at h1
  exact hfg (RoundSalt2.famTag_injective h1)

/-- A leaf address is not a node address, and conversely. -/
theorem famAddr_ne_node (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (u : Nat)
    (l r : State) : famAddr f pay σ u ≠ Fixed.nodeAddress l r := by
  intro e
  have h := congrArg List.head? e
  rw [famAddr_head, node_head] at h
  simp at h

/-- A derivation address (the 138-byte frame, first byte 0x61) is not a leaf address. -/
theorem famAddr_ne_frame (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (u : Nat)
    (b nn : State) (tag : Fin 256) (i : Fin (2 ^ 32)) (s : State) :
    famAddr f pay σ u ≠ Round121.saltFrame b nn tag i s := by
  intro e
  have h := congrArg List.head? e
  rw [famAddr_head] at h
  have h0 : (Round121.ascii "aspis:state-only:private-leaf-salt:v1").head? = some 97 := by
    rw [AspisRR.Round123.salt_domain]
    rfl
  simp [Round121.saltFrame, List.head?_append, h0] at h

/-! ### The model's tree is the family-0 instance -/

theorem famLog_zero_eq (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (n i : Nat) :
    Round163Core.indexedLog σ b K n i =
      famLog 0 (fun _ => List.replicate 480 0) (σ b) K n i ∧
    Round163Core.indexedValue σ b K n i =
      famValue 0 (fun _ => List.replicate 480 0) (σ b) K n i := by
  induction n generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a1, a2⟩ := ih (2 * i)
    obtain ⟨b1, b2⟩ := ih (2 * i + 1)
    have hv : Round163Core.indexedValue σ b K (n + 1) i =
        famValue 0 (fun _ => List.replicate 480 0) (σ b) K (n + 1) i := by
      simp only [Round163Core.indexedValue, famValue, a2, b2]
    refine ⟨?_, hv⟩
    simp only [Round163Core.indexedLog, famLog, a1, b1, a2, b2, hv]

/-- The tree depends on the salt vector only at its own leaves. -/
theorem famLog_congr (f : Nat) (pay : Nat → Bytes) (σ σ' : Nat → State) (K : Bytes → State) :
    ∀ (n i : Nat), (∀ u, i * 2 ^ n ≤ u → u < (i + 1) * 2 ^ n → σ u = σ' u) →
      famLog f pay σ K n i = famLog f pay σ' K n i ∧
      famValue f pay σ K n i = famValue f pay σ' K n i := by
  intro n
  induction n with
  | zero =>
    intro i h
    have := h i (by simp) (by simp)
    refine ⟨?_, ?_⟩ <;> simp only [famLog, famValue, famAddr, this]
  | succ n ih =>
    intro i h
    have hl := ih (2 * i) (fun u h1 h2 => h u (by rw [pow_succ]; nlinarith)
      (by rw [pow_succ]; nlinarith))
    have hr := ih (2 * i + 1) (fun u h1 h2 => h u (by rw [pow_succ]; nlinarith)
      (by rw [pow_succ]; nlinarith))
    have hv : famValue f pay σ K (n + 1) i = famValue f pay σ' K (n + 1) i := by
      simp only [famValue, hl.2, hr.2]
    refine ⟨?_, hv⟩
    simp only [famLog, hl.1, hr.1, hl.2, hr.2, hv]

/-! ### The trees of the real run -/

/-- The salt vector of family `f`, attempt `k`, call `m`: the oracle answers at the real
addresses (0 outside the `2^18` leaves). -/
def realSalts (P : PubData) (s : CallSeeds) (H : Bytes → State) (m k : Nat) (f : Fin 3) :
    Nat → State :=
  fun u => if h : u < 262144 then H (addrR P m s k f ⟨u, h⟩) else 0

/-- The log of the tree of family `f`, attempt `k`, call `m`, with payload table `w`. -/
def realTree (P : PubData) (s : CallSeeds) (H : Bytes → State) (w : Fin 3 → Nat → Bytes)
    (m k : Nat) (f : Fin 3) : List (Bytes × State) :=
  famLog f.val (payFam f.val (w f)) (realSalts P s H m k f) H 18 0

theorem realTree_length (P : PubData) (s : CallSeeds) (H : Bytes → State)
    (w : Fin 3 → Nat → Bytes) (m k : Nat) (f : Fin 3) :
    (realTree P s H w m k f).length = 524287 := famLog_length_18 _ _ _ _

/-- The leaves of the tree of a family are all below `2^18`. -/
theorem realSalts_leaf (P : PubData) (s : CallSeeds) (H : Bytes → State) (m k : Nat) (f : Fin 3)
    (u : Nat) (hu : u < 262144) : realSalts P s H m k f u = H (addrR P m s k f ⟨u, hu⟩) := by
  simp only [realSalts, hu, dite_true]

/-- The family-0 tree of the real run's published code is the family-0 tree at the attempt where
the sampler stopped, with the model's zero payload. -/
theorem genR2_tree_family0 (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (m : Nat) (h : History) :
    Round163Core.indexedLog (saltsR P acc tape (hxR P acc tape H m h)) (baseN m) H 18 0 =
      famLog 0 (fun _ => List.replicate 480 0)
        (realSalts P (tape m) H m (stopIdx P acc m (tape m) H) 0) H 18 0 := by
  rw [(famLog_zero_eq _ _ _ _ _).1]
  apply (famLog_congr _ _ _ _ _ 18 0 _).1
  intro u _ hu
  have hu' : u < 262144 := by norm_num at hu; omega
  rw [realSalts_leaf P (tape m) H m _ 0 u hu']
  have := saltsR_stop P acc tape H m h ⟨u, hu'⟩
  simp only [saltsR, base_attemptR, hu', dite_true]
  rw [accIdx_hxR]
  exact table_at_stop P acc tape H m h _ (mem_attemptInputs P m (tape m) _ 0 ⟨u, hu'⟩)

#print axioms famLog_length_18
#print axioms famAddr_suffix
#print axioms famAddr_family_ne
#print axioms famAddr_ne_node
#print axioms famAddr_ne_frame
#print axioms famLog_zero_eq
#print axioms famLog_congr
#print axioms realTree_length
#print axioms genR2_tree_family0
end AspisRR.RoundSalt8
end
