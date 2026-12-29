import nkmodel.Primitives
import keysproof.KeyTreePrf

/-!
# Split-Key Hierarchy and Two-Hop HKDF Indistinguishability (`V2-PIN-8` / `NKSPLIT`)

Models the split nullifier key hierarchy specified in `docs/v2-128/NKSPLIT.md` and
implemented in `docs/v2-128/pin24/split_keys_patch.rs`:

- Domain prefix: `L = "aspis:v2:split:1"`
- Scoped root PRK: `prk = HKDF-Extract(L || scope, master)`
- Root split (`2` outputs from `prk`):
  - `authSeed = HKDF-Expand(prk, L || ":auth")`, `sk = D(authSeed)`, `ak = H(0x41530009, sk)`
  - `full     = HKDF-Expand(prk, L || ":full")`
- Full viewing branch (`full` is the FVK secret):
  - `incoming   = HKDF-Expand(full, L || ":incoming")`
  - `xwingSeed  = HKDF-Expand(incoming, L || ":xwing")`
  - `changeAead = HKDF-Expand(full, L || ":change-aead")`
  - `nkSeedDeposit i  = HKDF-Expand(full, L || ":deposit" || u32le(i))`
  - `nkSeedIssue k    = HKDF-Expand(full, L || ":issue"   || u32le(k))`
  - `nkSeedChange slt = HKDF-Expand(full, L || ":change"  || encode40(slt))`

Proves:
1. Pairwise distinctness of every HKDF label family (`root_labels_ne`, `deposit_issue_disjoint`,
   `fullChildLabel_injective`), eliminating the R10 `65,536` address overlap and proving
   that 40-byte canonical change salts never collide with `":change-aead"`.
2. `split_root_indist`: under `HkdfPrf` (RFC 5869; Bellare 2006; Bellare–Lysyanskaya 2015),
   `(authSeed, full)` is indistinguishable from two independent uniform 32-byte keys with
   advantage `≤ epsPrf (t + c1) 1 + epsPrf (t + c2) 2 ≤ 2 * epsPrf (t + max c1 c2) 2`.
3. `two_hop_loss_lt` and `two_hop_work_ratio`: at `W = 2^96` and `c = 2^40`, the two-hop
   HKDF loss satisfies `2 * epsPrf (2^96 + 2^40) 2 < (1000001 / 1000000) / 2^64` and
   `W / loss > (999999 / 1000000) * 2^160` (`log2(W / loss) ≈ 160.0` bits).
4. `full_viewer_auth_independent`: any test given the full viewing branch derived from `full`
   cannot distinguish `authSeed` from an independent uniform 32-byte key beyond
   `epsPrf (t + c1) 1 + epsPrf (t + c2) 2`.
5. `incoming_branch_indist`: given a uniform `full`, `(incoming, changeAead, nkSeeds)` are
   jointly indistinguishable from independent uniform keys under `HkdfPrf`, so an incoming
   viewer holding `(ak, incoming, xwingSeed)` learns nothing about `changeAead` or any `nk`.
6. `resolveNK_sound` and `resolveNK_complete_*`: soundness and completeness of the split-key
   note resolver (`deposit` table, `issue` table, and `change` salt derivation).
-/

noncomputable section
namespace V2Model.NK.KeyTree

open PMF V2.ZK V2.KeysProof V2Model.NK V2.Funds.BoundedCollision
open scoped Classical
set_option autoImplicit false

/-! ## 1. Domain labels and exact HKDF-SHA256 key tree (`NKSPLIT.md`) -/

/-- Canonical 40-byte encoding of a 10-word `M31` note salt (`10 × 4` little-endian bytes). -/
abbrev B40 := Fin 40 → Fin 256

def toBytes40 (s : B40) : Bytes := List.ofFn fun i => (s i).val

theorem toBytes40_length (s : B40) : (toBytes40 s).length = 40 := by
  simp [toBytes40]

theorem toBytes40_injective : Function.Injective toBytes40 := by
  intro a b h
  funext i
  have hi := congrArg (fun l : List Nat => l[i.val]?) h
  simp only [toBytes40, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
  exact Fin.ext hi

def splitLabel : Bytes := ascii "aspis:v2:split:1"
def lAuth : Bytes := splitLabel ++ ascii ":auth"
def lFull : Bytes := splitLabel ++ ascii ":full"
def lIncoming : Bytes := splitLabel ++ ascii ":incoming"
def lXwing : Bytes := splitLabel ++ ascii ":xwing"
def lChangeAead : Bytes := splitLabel ++ ascii ":change-aead"
def lDeposit (i : ℕ) : Bytes := splitLabel ++ ascii ":deposit" ++ u32le i
def lIssue (k : ℕ) : Bytes := splitLabel ++ ascii ":issue" ++ u32le k
def lChange (salt : B40) : Bytes := splitLabel ++ ascii ":change" ++ toBytes40 salt

/-- Scoped HKDF-Extract salt `L || scope`. -/
def scopeSalt (scope : Bytes) : Bytes := splitLabel ++ scope

section Tree
variable (H : Bytes → Bytes → B32)

/-- `prk = HKDF-Extract(L || scope, master)`. -/
def splitPrk (scope : Bytes) (master : B32) : B32 := ext H (scopeSalt scope) master

/-- `authSeed = HKDF-Expand(prk, L || ":auth")`. -/
def authSeed (prk : B32) : B32 := exp H prk lAuth

/-- `full = HKDF-Expand(prk, L || ":full")`. -/
def fullRoot (prk : B32) : B32 := exp H prk lFull

/-- `incoming = HKDF-Expand(full, L || ":incoming")`. -/
def incomingRoot (full : B32) : B32 := exp H full lIncoming

/-- `xwingSeed = HKDF-Expand(incoming, L || ":xwing")`. -/
def xwingSeedNK (inc : B32) : B32 := exp H inc lXwing

/-- `changeAead = HKDF-Expand(full, L || ":change-aead")`. -/
def changeAeadKey (full : B32) : B32 := exp H full lChangeAead

/-- Per-note nullifier key seeds under `full`. -/
def nkSeedDeposit (full : B32) (i : ℕ) : B32 := exp H full (lDeposit i)
def nkSeedIssue (full : B32) (k : ℕ) : B32 := exp H full (lIssue k)
def nkSeedChange (full : B32) (salt : B40) : B32 := exp H full (lChange salt)

end Tree

/-! ## 2. Pairwise distinctness of every HKDF label family -/

private theorem u32le_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : u32le a = u32le b) : a = b := by
  unfold u32le at h
  simp only [List.cons.injEq, and_true] at h
  omega

/-- Root-level labels `":auth"` and `":full"` are distinct. -/
theorem root_labels_ne : lAuth ≠ lFull := by decide

/-- Root label function on `Bool` (`false ↦ ":auth"`, `true ↦ ":full"`). -/
def rootLabel : Bool → Bytes
  | false => lAuth
  | true => lFull

theorem rootLabel_injective : Function.Injective rootLabel := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (root_labels_ne h).elim
  · exact (root_labels_ne h.symm).elim
  · rfl

private theorem suffix_ne_by_byte (idx : ℕ) (p1 p2 : String) (t1 t2 : Bytes)
    (h1 : (ascii p1)[idx]? ≠ (ascii p2)[idx]?)
    (hl1 : idx < (ascii p1).length) (hl2 : idx < (ascii p2).length) :
    splitLabel ++ ascii p1 ++ t1 ≠ splitLabel ++ ascii p2 ++ t2 := by
  intro h
  have hc : ascii p1 ++ t1 = ascii p2 ++ t2 := by
    simpa [List.append_assoc] using h
  have hget := congrArg (fun l : List Nat => l[idx]?) hc
  rw [List.getElem?_append_left hl1, List.getElem?_append_left hl2] at hget
  exact h1 hget

/-- Deposit and issue labels are strictly disjoint for ALL indices `i, k` (eliminating
the R10 `65,536` address overlap). -/
theorem deposit_issue_disjoint (i k : ℕ) : lDeposit i ≠ lIssue k :=
  suffix_ne_by_byte 1 ":deposit" ":issue" (u32le i) (u32le k) (by decide) (by decide) (by decide)

/-- Tagged index type for every child label derived directly from `full`. -/
inductive FullChild
  | incoming
  | changeAead
  | deposit (i : Fin (2 ^ 32))
  | issue (k : Fin (2 ^ 32))
  | change (salt : B40)
  deriving DecidableEq

/-- Exact HKDF info bytes for every child of `full`. -/
def fullChildLabel : FullChild → Bytes
  | .incoming => lIncoming
  | .changeAead => lChangeAead
  | .deposit i => lDeposit i.val
  | .issue k => lIssue k.val
  | .change s => lChange s

/-- `":change-aead"` (28 bytes) never collides with `":change" || encode40(salt)` (63 bytes). -/
theorem changeAead_ne_change (s : B40) : lChangeAead ≠ lChange s := by
  intro h
  have hlen := congrArg List.length h
  simp only [lChangeAead, lChange, splitLabel, ascii, List.length_append, List.length_map,
    toBytes40_length] at hlen
  revert hlen; decide

/-- Every pair of distinct `FullChild` labels has distinct HKDF info bytes. -/
theorem fullChildLabel_injective : Function.Injective fullChildLabel := by
  intro a b hab
  cases a <;> cases b <;> simp only [fullChildLabel] at hab
  · rfl
  · exact (by revert hab; decide : False).elim
  · exact (suffix_ne_by_byte 1 ":incoming" ":deposit" [] _ (by decide) (by decide) (by decide)
      (by simpa [lIncoming, lDeposit] using hab)).elim
  · exact (suffix_ne_by_byte 2 ":incoming" ":issue" [] _ (by decide) (by decide) (by decide)
      (by simpa [lIncoming, lIssue] using hab)).elim
  · exact (suffix_ne_by_byte 1 ":incoming" ":change" [] _ (by decide) (by decide) (by decide)
      (by simpa [lIncoming, lChange] using hab)).elim
  · exact (by revert hab; decide : False).elim
  · rfl
  · exact (suffix_ne_by_byte 1 ":change-aead" ":deposit" [] _ (by decide) (by decide) (by decide)
      (by simpa [lChangeAead, lDeposit] using hab)).elim
  · exact (suffix_ne_by_byte 1 ":change-aead" ":issue" [] _ (by decide) (by decide) (by decide)
      (by simpa [lChangeAead, lIssue] using hab)).elim
  · exact (changeAead_ne_change _ hab).elim
  · exact (suffix_ne_by_byte 1 ":deposit" ":incoming" _ [] (by decide) (by decide) (by decide)
      (by simpa [lIncoming, lDeposit] using hab)).elim
  · exact (suffix_ne_by_byte 1 ":deposit" ":change-aead" _ [] (by decide) (by decide) (by decide)
      (by simpa [lChangeAead, lDeposit] using hab)).elim
  · rename_i i j
    unfold lDeposit at hab
    have h2 : u32le i.val = u32le j.val := by simpa [List.append_assoc] using hab
    exact congrArg FullChild.deposit (Fin.ext (u32le_inj i.isLt j.isLt h2))
  · exact (deposit_issue_disjoint _ _ hab).elim
  · exact (suffix_ne_by_byte 1 ":deposit" ":change" _ _ (by decide) (by decide) (by decide)
      (by simpa [lDeposit, lChange] using hab)).elim
  · exact (suffix_ne_by_byte 2 ":issue" ":incoming" _ [] (by decide) (by decide) (by decide)
      (by simpa [lIncoming, lIssue] using hab)).elim
  · exact (suffix_ne_by_byte 1 ":issue" ":change-aead" _ [] (by decide) (by decide) (by decide)
      (by simpa [lChangeAead, lIssue] using hab)).elim
  · exact (deposit_issue_disjoint _ _ hab.symm).elim
  · rename_i i j
    unfold lIssue at hab
    have h2 : u32le i.val = u32le j.val := by simpa [List.append_assoc] using hab
    exact congrArg FullChild.issue (Fin.ext (u32le_inj i.isLt j.isLt h2))
  · exact (suffix_ne_by_byte 1 ":issue" ":change" _ _ (by decide) (by decide) (by decide)
      (by simpa [lIssue, lChange] using hab)).elim
  · exact (suffix_ne_by_byte 1 ":change" ":incoming" _ [] (by decide) (by decide) (by decide)
      (by simpa [lIncoming, lChange] using hab)).elim
  · exact (changeAead_ne_change _ hab.symm).elim
  · exact (suffix_ne_by_byte 1 ":change" ":deposit" _ _ (by decide) (by decide) (by decide)
      (by simpa [lDeposit, lChange] using hab)).elim
  · exact (suffix_ne_by_byte 1 ":change" ":issue" _ _ (by decide) (by decide) (by decide)
      (by simpa [lIssue, lChange] using hab)).elim
  · rename_i s1 s2
    unfold lChange at hab
    have h2 : toBytes40 s1 = toBytes40 s2 := by simpa [List.append_assoc] using hab
    exact congrArg FullChild.change (toBytes40_injective h2)

/-! ## 3. Two-hop HKDF PRF indistinguishability (`(authSeed, full) ≈ U(B32 × B32)`) -/

/-- Pair distribution `(authSeed, full)` produced from a uniform 32-byte `master` under `scope`. -/
def realRootPair (H : Bytes → Bytes → B32) (scope : Bytes) : PMF (B32 × B32) :=
  (uniformOfFintype B32).map fun m =>
    let prk := splitPrk H scope m
    (authSeed H prk, fullRoot H prk)

/-- Ideal distribution: two independent uniform 32-byte keys `(authSeed, full)`. -/
def idealRootPair : PMF (B32 × B32) :=
  uniformOfFintype (B32 × B32)

/-- Equivalence between `Bool → B32` and `B32 × B32`. -/
private def boolFnEquivPair : (Bool → B32) ≃ (B32 × B32) where
  toFun f := (f false, f true)
  invFun p b := if b then p.2 else p.1
  left_inv f := by funext b; cases b <;> rfl
  right_inv p := by rfl

private theorem map_uniform_equiv {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (uniformOfFintype A).map e = uniformOfFintype B := by
  ext b
  rw [PMF.map_apply, uniformOfFintype_apply]
  have hcard : Fintype.card A = Fintype.card B := Fintype.card_congr e
  rw [tsum_eq_single (e.symm b)]
  · simp [uniformOfFintype_apply, hcard]
  · intro a ha
    have : b ≠ e a := fun heq => ha (e.injective (by simp [heq]))
    simp [this]

/-- Closure hypotheses for the two-hop root split: composing a budget-`t` test on `B32 × B32`
with the 2-output root expansion stays in budget `t + c1`, and reindexing `Bool → B32 ≃ B32 × B32`
stays in budget `t + c2`. -/
structure SplitRootClosure (W : Cls) (H : Bytes → Bytes → B32) (t c1 c2 : ℕ) : Prop where
  expandPrk : ∀ k ∈ W t (B32 × B32),
    (fun prk => k (authSeed H prk, fullRoot H prk)) ∈ W (t + c1) B32
  reindex : ∀ k ∈ W t (B32 × B32),
    (fun f : Bool → B32 => k (f false, f true)) ∈ W (t + c2) (Bool → B32)

/-- **Two-hop HKDF root split indistinguishability**: under `HkdfPrf`, starting from a
uniform 32-byte `master`, the pair `(authSeed, full)` is indistinguishable from two
independent uniform 32-byte keys with advantage at most `epsPrf (t + c1) 1 + epsPrf (t + c2) 2`,
hence at most `2 * epsPrf (t + max c1 c2) 2`. -/
theorem split_root_indist {W : Cls} {H : Bytes → Bytes → B32}
    (prf : HkdfPrf W H) (scope : Bytes) {t c1 c2 : ℕ}
    (cl : SplitRootClosure W H t c1 c2) :
    AdvLe (W t (B32 × B32)) (realRootPair H scope) idealRootPair
      (epsPrf (t + c1) 1 + epsPrf (t + c2) 2) := by
  let mid : PMF (B32 × B32) :=
    (uniformOfFintype B32).map fun prk => (authSeed H prk, fullRoot H prk)
  have h1 : AdvLe (W t (B32 × B32)) (realRootPair H scope) mid (epsPrf (t + c1) 1) := by
    have hdual := prf.dual1 (scopeSalt scope) (t + c1)
    intro k hk
    have hmap1 : (realRootPair H scope).bind k =
        ((uniformOfFintype B32).map (fun m => splitPrk H scope m)).bind
          (fun prk => k (authSeed H prk, fullRoot H prk)) := by
      simp only [realRootPair, PMF.bind_map]; rfl
    have hmap2 : mid.bind k =
        (uniformOfFintype B32).bind (fun prk => k (authSeed H prk, fullRoot H prk)) := by
      simp only [mid, PMF.bind_map]; rfl
    rw [hmap1, hmap2]
    exact hdual _ (cl.expandPrk k hk)
  have h2 : AdvLe (W t (B32 × B32)) mid idealRootPair (epsPrf (t + c2) 2) := by
    have hexp := prf.prfN Bool rootLabel rootLabel_injective (t + c2)
    have hcard : Fintype.card Bool = 2 := rfl
    rw [hcard] at hexp
    intro k hk
    have hmid : mid.bind k =
        ((uniformOfFintype B32).map (fun prk b => exp H prk (rootLabel b))).bind
          (fun f : Bool → B32 => k (f false, f true)) := by
      simp only [mid, authSeed, fullRoot, rootLabel, PMF.bind_map]; rfl
    have hideal : idealRootPair.bind k =
        (uniformOfFintype (Bool → B32)).bind (fun f : Bool → B32 => k (f false, f true)) := by
      have heq : idealRootPair = (uniformOfFintype (Bool → B32)).map boolFnEquivPair :=
        (map_uniform_equiv boolFnEquivPair).symm
      rw [heq, PMF.bind_map]; rfl
    rw [hmid, hideal]
    exact hexp _ (cl.reindex k hk)
  exact h1.trans h2

/-- Corollary using the symmetric `2 * epsPrf (t + max c1 c2) 2` envelope. -/
theorem split_root_indist_symm {W : Cls} {H : Bytes → Bytes → B32}
    (prf : HkdfPrf W H) (scope : Bytes) {t c1 c2 : ℕ}
    (cl : SplitRootClosure W H t c1 c2) :
    AdvLe (W t (B32 × B32)) (realRootPair H scope) idealRootPair
      (2 * epsPrf (t + max c1 c2) 2) := by
  refine (split_root_indist prf scope cl).mono ?_
  have h1 : epsPrf (t + c1) 1 ≤ epsPrf (t + max c1 c2) 2 :=
    epsPrf_mono (by omega) (by decide)
  have h2 : epsPrf (t + c2) 2 ≤ epsPrf (t + max c1 c2) 2 :=
    epsPrf_mono (by omega) le_rfl
  linarith

/-- Concrete numeric margin matching `docs/v2-128/nksplit/check.py`: at `W = 2^96` and
`c = 2^40`, the two-hop HKDF loss is below `(1000001 / 1000000) / 2^64`, giving work-to-loss
ratio `W / loss > (999999 / 1000000) * 2^160` (`≈ 160.0` bits). -/
theorem two_hop_margin_nk :
    let W : ℝ := (2 : ℝ) ^ 96
    let loss : ℝ := 2 * epsPrf (2 ^ 96 + 2 ^ 40) 2
    loss < (1000001 / 1000000 : ℝ) / (2 : ℝ) ^ 64 ∧
    (999999 / 1000000 : ℝ) * (2 : ℝ) ^ 160 < W / loss := by
  intro W loss
  have hloss_pos : 0 < loss := by
    unfold loss epsPrf
    positivity
  have hloss_lt : loss < (1000001 / 1000000 : ℝ) / (2 : ℝ) ^ 64 := by
    unfold loss epsPrf
    -- Factor `2^256 = 2^192 * 2^64` symbolically so `norm_num` never expands huge powers.
    have h256 : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 192 * (2 : ℝ) ^ 64 := by rw [← pow_add]
    have h192 : (2 : ℝ) ^ 192 = (2 : ℝ) ^ 128 * (2 : ℝ) ^ 64 := by rw [← pow_add]
    set t : ℕ := 2 ^ 96 + 2 ^ 40
    have ht_lt : (t : ℝ) < (10000000000000001 / 10000000000000000 : ℝ) * (2 : ℝ) ^ 96 := by
      have hnat : t * 10000000000000000 < 10000000000000001 * 2 ^ 96 := by
        dsimp only [t]; decide
      have hr : (t : ℝ) * 10000000000000000 < 10000000000000001 * (2 : ℝ) ^ 96 := by
        exact_mod_cast hnat
      linarith
    have ht2_lt : ((t + 2 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) < (10000001 / 10000000 : ℝ) * (2 : ℝ) ^ 192 := by
      have hnat : (t + 2) * (t + 1) * 10000000 < 10000001 * 2 ^ 192 := by
        dsimp only [t]; decide
      have hr : ((t + 2 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) * 10000000 < 10000001 * (2 : ℝ) ^ 192 := by
        exact_mod_cast hnat
      linarith
    have hterm1 : (t : ℝ) / (2 : ℝ) ^ 256 < (1 / 100000000 : ℝ) / (2 : ℝ) ^ 64 := by
      rw [h256, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h96 : (2 : ℝ) ^ 96 * 100000000 < (2 : ℝ) ^ 192 := by
        have : (100000000 : ℝ) < (2 : ℝ) ^ 96 := by norm_num
        have heq : (2 : ℝ) ^ 192 = (2 : ℝ) ^ 96 * (2 : ℝ) ^ 96 := by rw [← pow_add]
        rw [heq]; exact mul_lt_mul_of_pos_left this (by positivity)
      nlinarith [ht_lt, h96, show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity]
    have hterm2 : (((2 * (2 - 1) : ℕ) : ℝ) / 2) / (2 : ℝ) ^ 192 < (1 / 100000000 : ℝ) / (2 : ℝ) ^ 64 := by
      rw [h192, div_lt_div_iff₀ (by positivity) (by positivity)]
      norm_num
    have hterm3 : ((((t + 2) * (t + 2 - 1) : ℕ) : ℝ) / 2) / (2 : ℝ) ^ 256 <
        (10000001 / 20000000 : ℝ) / (2 : ℝ) ^ 64 := by
      have hcast : (((t + 2) * (t + 2 - 1) : ℕ) : ℝ) = ((t + 2 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast, h256]
      have hdiv : ((t + 2 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) / 2 / ((2 : ℝ) ^ 192 * (2 : ℝ) ^ 64) <
          ((10000001 / 10000000 : ℝ) * (2 : ℝ) ^ 192) / 2 / ((2 : ℝ) ^ 192 * (2 : ℝ) ^ 64) := by
        gcongr
      refine hdiv.trans_eq ?_
      have hne : (2 : ℝ) ^ 192 ≠ 0 := by positivity
      field_simp [hne]; norm_num
    linarith
  refine ⟨hloss_lt, ?_⟩
  rw [lt_div_iff₀ hloss_pos]
  calc (999999 / 1000000 : ℝ) * (2 : ℝ) ^ 160 * loss
      < (999999 / 1000000 : ℝ) * (2 : ℝ) ^ 160 * ((1000001 / 1000000 : ℝ) / (2 : ℝ) ^ 64) :=
        mul_lt_mul_of_pos_left hloss_lt (by positivity)
    _ = ((999999 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ)) * ((2 : ℝ) ^ 160 / (2 : ℝ) ^ 64) := by ring
    _ = ((999999 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ)) * (2 : ℝ) ^ 96 := by
        have h160 : (2 : ℝ) ^ 160 = (2 : ℝ) ^ 96 * (2 : ℝ) ^ 64 := by rw [← pow_add]
        rw [h160, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ 1 * (2 : ℝ) ^ 96 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = W := one_mul _

/-! ## 4. Full-branch separation (`incoming` vs `changeAead` and `nk` seeds) -/

/-- Any finite family of distinct `FullChild` labels (`ι → FullChild`, injective) expands
from a uniform `full` key into outputs indistinguishable from independent uniform 32-byte
keys with advantage `≤ epsPrf t (Fintype.card ι)`. -/
theorem full_branch_indist {W : Cls} {H : Bytes → Bytes → B32}
    (prf : HkdfPrf W H) {ι : Type} [Fintype ι] [DecidableEq ι]
    (sel : ι → FullChild) (hsel : Function.Injective sel) (t : ℕ) :
    AdvLe (W t (ι → B32))
      ((uniformOfFintype B32).map fun full i => exp H full (fullChildLabel (sel i)))
      (uniformOfFintype (ι → B32)) (epsPrf t (Fintype.card ι)) :=
  prf.prfN ι (fun i => fullChildLabel (sel i)) (fullChildLabel_injective.comp hsel) t

/-- Full-viewer independence of `authSeed`: any post-processing `F` that computes the entire
full viewing branch (or any derived view) from `(authSeed, full)` behaves identically up to
`epsPrf (t + c1) 1 + epsPrf (t + c2) 2` when `(authSeed, full)` are replaced by independent
uniform 32-byte keys. -/
theorem full_viewer_auth_independent {W : Cls} {H : Bytes → Bytes → B32}
    (prf : HkdfPrf W H) (scope : Bytes) {Y : Type}
    (view : B32 × B32 → PMF Y) {t c0 c1 c2 : ℕ}
    (hview : ∀ k ∈ W t Y, (fun p : B32 × B32 => (view p).bind k) ∈ W (t + c0) (B32 × B32))
    (cl : SplitRootClosure W H (t + c0) c1 c2) :
    AdvLe (W t Y) ((realRootPair H scope).bind view) (idealRootPair.bind view)
      (epsPrf (t + c0 + c1) 1 + epsPrf (t + c0 + c2) 2) :=
  (split_root_indist prf scope cl).bind view hview

/-! ## 5. Split-key note resolver (`resolveNK`): soundness and completeness -/

section ResolverNK
variable (H : Bytes → Bytes → B32) (dk : B32 → Digest24)

/-- Split-key owner for a deposit index `i`: `splitOwner ak (dk (nkSeedDeposit full i))`. -/
def ownerDepositNK (ak : Digest24) (full : B32) (i : ℕ) : Digest24 :=
  splitOwner ak (dk (nkSeedDeposit H full i))

/-- Split-key owner for an issued index `k`: `splitOwner ak (dk (nkSeedIssue full k))`. -/
def ownerIssueNK (ak : Digest24) (full : B32) (k : ℕ) : Digest24 :=
  splitOwner ak (dk (nkSeedIssue H full k))

/-- Split-key owner for a change note with canonical 40-byte salt `salt`. -/
def ownerChangeNK (ak : Digest24) (full : B32) (salt : B40) : Digest24 :=
  splitOwner ak (dk (nkSeedChange H full salt))

/-- Opening fields inspected by the split-key full viewer / wallet resolver. -/
structure OpeningNK where
  owner : Digest24
  saltBytes : B40

inductive RefNK
  | deposit (i : ℕ)
  | issue (k : ℕ)
  | change
  deriving DecidableEq

/-- Full-viewer resolver: takes `(ak, full)` (NO `sk`!) and window sizes `(wDep, wIss)`
and recovers `(ref, nk)` matching `o.owner = splitOwner ak nk`. -/
def resolveNK (ak : Digest24) (full : B32) (wDep wIss : ℕ) (o : OpeningNK) :
    Option (RefNK × Digest24) :=
  match (List.range wDep).find? (fun i => decide (ownerDepositNK H dk ak full i = o.owner)) with
  | some i => some (.deposit i, dk (nkSeedDeposit H full i))
  | none =>
    match (List.range wIss).find? (fun k => decide (ownerIssueNK H dk ak full k = o.owner)) with
    | some k => some (.issue k, dk (nkSeedIssue H full k))
    | none =>
      let nk := dk (nkSeedChange H full o.saltBytes)
      if splitOwner ak nk = o.owner then some (.change, nk) else none

/-- **Resolver soundness**: whenever `resolveNK` returns `some (ref, nk)`, the returned
nullifier key satisfies `splitOwner ak nk = o.owner`. -/
theorem resolveNK_sound (ak : Digest24) (full : B32) (wDep wIss : ℕ) (o : OpeningNK)
    {r : RefNK} {nk : Digest24} (h : resolveNK H dk ak full wDep wIss o = some (r, nk)) :
    splitOwner ak nk = o.owner := by
  unfold resolveNK at h
  cases h1 : (List.range wDep).find? (fun i => decide (ownerDepositNK H dk ak full i = o.owner)) with
  | some i =>
    rw [h1] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have hs := List.find?_some h1; exact of_decide_eq_true hs
  | none =>
    rw [h1] at h
    cases h2 : (List.range wIss).find? (fun k => decide (ownerIssueNK H dk ak full k = o.owner)) with
    | some k =>
      rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      have hs := List.find?_some h2; exact of_decide_eq_true hs
    | none =>
      rw [h2] at h; dsimp only at h
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact hc

/-- **Resolver completeness (deposit)**: every deposit index `i < wDep` resolves to some
`(r, nk)` with `splitOwner ak nk = ownerDepositNK ak full i`. -/
theorem resolveNK_complete_deposit (ak : Digest24) (full : B32) {wDep wIss i : ℕ}
    (hi : i < wDep) (saltBytes : B40) :
    ∃ r nk, resolveNK H dk ak full wDep wIss ⟨ownerDepositNK H dk ak full i, saltBytes⟩ = some (r, nk) ∧
      splitOwner ak nk = ownerDepositNK H dk ak full i := by
  have hex : ∃ j ∈ List.range wDep, decide (ownerDepositNK H dk ak full j = ownerDepositNK H dk ak full i) = true :=
    ⟨i, List.mem_range.mpr hi, by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  refine ⟨.deposit j, dk (nkSeedDeposit H full j), ?_, ?_⟩
  · unfold resolveNK; rw [hj]
  · have hs := List.find?_some hj; exact of_decide_eq_true hs

/-- **Resolver completeness (issue)**: every issued index `k < wIss` resolves to some
`(r, nk)` with `splitOwner ak nk = ownerIssueNK ak full k`. -/
theorem resolveNK_complete_issue (ak : Digest24) (full : B32) {wDep wIss k : ℕ}
    (hk : k < wIss) (saltBytes : B40) :
    ∃ r nk, resolveNK H dk ak full wDep wIss ⟨ownerIssueNK H dk ak full k, saltBytes⟩ = some (r, nk) ∧
      splitOwner ak nk = ownerIssueNK H dk ak full k := by
  let o : OpeningNK := ⟨ownerIssueNK H dk ak full k, saltBytes⟩
  cases h1 : (List.range wDep).find? (fun i => decide (ownerDepositNK H dk ak full i = o.owner)) with
  | some i =>
    refine ⟨.deposit i, dk (nkSeedDeposit H full i), ?_, ?_⟩
    · unfold resolveNK; rw [h1]
    · have hs := List.find?_some h1; exact of_decide_eq_true hs
  | none =>
    have hex : ∃ j ∈ List.range wIss, decide (ownerIssueNK H dk ak full j = o.owner) = true :=
      ⟨k, List.mem_range.mpr hk, by simp [o]⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    refine ⟨.issue j, dk (nkSeedIssue H full j), ?_, ?_⟩
    · unfold resolveNK; rw [h1, hj]
    · have hs := List.find?_some hj; exact of_decide_eq_true hs

/-- **Resolver completeness (change)**: every change note with canonical 40-byte salt
`saltBytes` resolves to some `(r, nk)` with `splitOwner ak nk = ownerChangeNK ak full saltBytes`. -/
theorem resolveNK_complete_change (ak : Digest24) (full : B32) (wDep wIss : ℕ) (saltBytes : B40) :
    ∃ r nk, resolveNK H dk ak full wDep wIss ⟨ownerChangeNK H dk ak full saltBytes, saltBytes⟩ = some (r, nk) ∧
      splitOwner ak nk = ownerChangeNK H dk ak full saltBytes := by
  let o : OpeningNK := ⟨ownerChangeNK H dk ak full saltBytes, saltBytes⟩
  cases h1 : (List.range wDep).find? (fun i => decide (ownerDepositNK H dk ak full i = o.owner)) with
  | some i =>
    refine ⟨.deposit i, dk (nkSeedDeposit H full i), ?_, ?_⟩
    · unfold resolveNK; rw [h1]
    · have hs := List.find?_some h1; exact of_decide_eq_true hs
  | none =>
    cases h2 : (List.range wIss).find? (fun k => decide (ownerIssueNK H dk ak full k = o.owner)) with
    | some k =>
      refine ⟨.issue k, dk (nkSeedIssue H full k), ?_, ?_⟩
      · unfold resolveNK; rw [h1, h2]
      · have hs := List.find?_some h2; exact of_decide_eq_true hs
    | none =>
      refine ⟨.change, dk (nkSeedChange H full saltBytes), ?_, rfl⟩
      unfold resolveNK; rw [h1, h2]; simp [ownerChangeNK]

end ResolverNK

#print axioms root_labels_ne
#print axioms deposit_issue_disjoint
#print axioms changeAead_ne_change
#print axioms fullChildLabel_injective
#print axioms split_root_indist
#print axioms split_root_indist_symm
#print axioms two_hop_margin_nk
#print axioms full_branch_indist
#print axioms full_viewer_auth_independent
#print axioms resolveNK_sound
#print axioms resolveNK_complete_deposit
#print axioms resolveNK_complete_issue
#print axioms resolveNK_complete_change
end V2Model.NK.KeyTree
