import AspisRRSalt8Touch

/-! RR-SALT round 8, item 3 (part 1): the internal-node addresses of the trees of all families,
the event `NodeHit3` over a shape (round 200's `NodeHit`), and its counting half with the real
run's multipliers.

* `famNodes f pay sigma K n i`: the oracle inputs of the internal nodes of the perfect tree of
  height `n` at index `i`, in postorder. `famNodes_length`: `2^n - 1` of them (`262143` for height
  18). `famNodes_suffix`: the input of an internal node ends in the value of one cell of the tree
  (its right child). `famNodes_mem_log`: every node input is a query of the tree's log.
* `NodeHit3 S t H m W`: some entry of `W` has as input an internal-node address of the tree of some
  attempt `k < nAtt` and family `f < nFam` of call `m`. It is a union over the `nNodeC = nAtt * nFam
  * 262143` internal nodes; `nNodeC = 6,291,432` for the real run and `262,143` for the model.
* `node_guess3`: for any uniform vector `w` of cell values and any family of node addresses
  `A w c` (arbitrary functions of `w`) that end in the value `w (e c)` of their node's right-child
  cell, a fixed list `qs` contains one of them with mass at most `|qs| * nNodeC / 2^256` (the
  counting lemma `suffix_guess` with the node index type).
* `node_ne_derive`, `famAddr_ne_node`: node, leaf and derivation addresses are pairwise distinct
  kinds (first bytes 0x12, 0x10, 0x61).

What this is NOT: that the right-child cells of a fresh tree are independent uniform coordinates
(round 200's `chain_law` and round 201's lazy chain) is not restated for a shape; `node_guess3`
takes the coordinate vector as the uniform measure and proves only the counting. -/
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

def famNodes (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    Nat → Nat → List Bytes
  | 0, _ => []
  | n + 1, i => famNodes f pay σ K n (2 * i) ++ famNodes f pay σ K n (2 * i + 1) ++
      [Fixed.nodeAddress (famValue f pay σ K n (2 * i)) (famValue f pay σ K n (2 * i + 1))]

theorem famNodes_length (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State)
    (n i : Nat) : (famNodes f pay σ K n i).length = 2 ^ n - 1 := by
  induction n generalizing i with
  | zero => simp [famNodes]
  | succ n ih =>
    simp only [famNodes, List.length_append, ih, List.length_singleton]
    have h := Nat.one_le_two_pow (n := n)
    rw [pow_succ 2 n]
    omega

theorem famNodes_suffix (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    ∀ (n i : Nat) (x : Bytes), x ∈ famNodes f pay σ K n i →
      ∃ h j, h < n ∧ AspisRR.Round123.seedSuffix x = bytes (famValue f pay σ K h j) := by
  intro n
  induction n with
  | zero => intro i x hx; simp [famNodes] at hx
  | succ n ih =>
    intro i x hx
    simp only [famNodes, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨h, j, hh, e⟩ := ih (2 * i) x hx
      exact ⟨h, j, by omega, e⟩
    · obtain ⟨h, j, hh, e⟩ := ih (2 * i + 1) x hx
      exact ⟨h, j, by omega, e⟩
    · subst hx
      refine ⟨n, 2 * i + 1, by omega, ?_⟩
      have hl : (bytes (famValue f pay σ K n (2 * i))).length = 32 := by simp [bytes]
      have hr : (bytes (famValue f pay σ K n (2 * i + 1))).length = 32 := by simp [bytes]
      unfold AspisRR.Round123.seedSuffix Fixed.nodeAddress
      have e : ([0x12] ++ bytes (famValue f pay σ K n (2 * i)) ++ [0xFF] ++
          bytes (famValue f pay σ K n (2 * i + 1))).length - 32 =
          ([0x12] ++ bytes (famValue f pay σ K n (2 * i)) ++ [0xFF]).length := by
        simp [hl, hr]
      rw [e, List.drop_left' rfl]

theorem famNodes_mem_log (f : Nat) (pay : Nat → Bytes) (σ : Nat → State) (K : Bytes → State) :
    ∀ (n i : Nat) (x : Bytes), x ∈ famNodes f pay σ K n i →
      ∃ v, (x, v) ∈ famLog f pay σ K n i := by
  intro n
  induction n with
  | zero => intro i x hx; simp [famNodes] at hx
  | succ n ih =>
    intro i x hx
    simp only [famNodes, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨v, hv⟩ := ih (2 * i) x hx
      exact ⟨v, by simp only [famLog, List.mem_append]; exact Or.inl (Or.inl hv)⟩
    · obtain ⟨v, hv⟩ := ih (2 * i + 1) x hx
      exact ⟨v, by simp only [famLog, List.mem_append]; exact Or.inl (Or.inr hv)⟩
    · subst hx
      exact ⟨famValue f pay σ K (n + 1) i, by simp [famLog]⟩

theorem node_ne_derive (l r : State) (b nn : State) (tag : Fin 256) (i : Fin (2 ^ 32))
    (s : State) : Fixed.nodeAddress l r ≠ Round121.saltFrame b nn tag i s := by
  intro e
  obtain ⟨rr, hr⟩ := saltFrame_head b nn tag i s
  have h := congrArg List.head? e
  rw [hr, node_head] at h
  simp at h

namespace CampaignShape3
variable {n : Nat} (S : CampaignShape3 n)

/-- The number of internal nodes of all trees of one call: attempts times families times
`2^18 - 1`. -/
def nNodeC : Nat := S.nAtt * S.nFam * 262143

/-- The internal-node addresses of the tree of attempt `k` and family `f` of call `m`. -/
def nodeAddrs (t : S.Tape) (H : Bytes → State) (m k f : Nat) : List Bytes :=
  famNodes f (S.pay t H m f) (S.salt t H m k f) H 18 0

theorem nodeAddrs_length (t : S.Tape) (H : Bytes → State) (m k f : Nat) :
    (S.nodeAddrs t H m k f).length = 262143 := by
  unfold nodeAddrs
  rw [famNodes_length]
  norm_num

/-- The event `NodeHit` over a shape. -/
def NodeHit3 (t : S.Tape) (H : Bytes → State) (m : Nat) (W : List (Bytes × State)) : Prop :=
  ∃ e ∈ W, ∃ k f, k < S.nAtt ∧ f < S.nFam ∧ e.1 ∈ S.nodeAddrs t H m k f

/-- Counting half of `NodeHit3`. -/
theorem node_guess3 {N : Nat} (qs : List Bytes) (e : Fin S.nAtt × Fin S.nFam × Fin 262143 → Fin N)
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

end CampaignShape3

theorem shapeR3_nNodeC (P : PubData) (acc : AccFn) (n : Nat)
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes) :
    (shapeR3 P acc n W).nNodeC = 6291432 := by
  show 8 * 3 * 262143 = 6291432
  norm_num

theorem shapeN3_nNodeC (n : Nat) : (shapeN3 n).nNodeC = 262143 := by
  show 1 * 1 * 262143 = 262143
  norm_num

/-- The real run: the counting half of `NodeHit3`, with `8 * 3 * 262143 = 6,291,432` nodes. -/
theorem genR2_node_guess (P : PubData) (acc : AccFn) (n : Nat)
    (W : (Fin (8 * n) → RoundSalt2.NZ) → (Bytes → State) → Nat → Fin 3 → Nat → Bytes)
    {N : Nat} (qs : List Bytes) (e : Fin 8 × Fin 3 × Fin 262143 → Fin N)
    (A : (Fin N → State) → Fin 8 × Fin 3 × Fin 262143 → Bytes)
    (hA : ∀ w c, AspisRR.Round123.seedSuffix (A w c) = bytes (w (e c))) :
    mean (fun w : Fin N → State =>
      if ∃ q ∈ qs, ∃ c, q = A w c then (1 : ℚ) else 0) ≤
      (qs.length : ℚ) * 6291432 / (2 : ℚ)^256 := by
  have h := (shapeR3 P acc n W).node_guess3 qs e A hA
  have e' : (((shapeR3 P acc n W).nAtt * (shapeR3 P acc n W).nFam * 262143 : Nat) : ℚ) =
      6291432 := by
    show ((8 * 3 * 262143 : Nat) : ℚ) = 6291432
    norm_num
  rw [e'] at h
  exact h

#print axioms famNodes_length
#print axioms famNodes_suffix
#print axioms famNodes_mem_log
#print axioms node_ne_derive
#print axioms CampaignShape3.node_guess3
#print axioms genR2_node_guess
#print axioms shapeR3_nNodeC
end AspisRR.RoundSalt8
end
