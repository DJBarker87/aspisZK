import Cost.Trie
import Geom.Soundness

/-!
# Shared-trie O(1) root cutoff lookups and metered MSB-first path recovery (`Cost2`)

Fixes two accounting gaps identified in `REFEREE-XCOST.md` for Merkle leaf recovery:
1. `rootCutoffM`: instead of evaluating `r.pre.length` (an `O(q)` list walk) inside each of
   the `4,718,592` leaf lookups, looks up the root's absorption output digest `r.answer.1`
   in the shared binary trie once per root (`≤ 769` ops, `O(1)` independent of `q`),
   recovering `r.pre.length` identically on every clean log with `r.absorbed l i`.
2. `pathBitsM`: meters the MSB-first 21-bit binary Merkle path generation matching
   `V2.Sound.RO.Exchange.Strict.Run.path` and `V2.Sound.Geom.v2Layout` (`21` comparisons per leaf).
-/

namespace V2.Cost2

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Cost V2.Cost.CostM
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- Look up the chronological cutoff `r.pre.length` of an absorbed root directly in the
shared binary trie via its output digest `ansDigest = r.answer.1` (`O(1)` independent of `q`). -/
def rootCutoffM {P : Type} (t : Trie (ℕ × Key P)) (ansDigest : Digest) : CostM ℕ := do
  let res ← Trie.lookupM ansDigest t
  CostM.pure (match res with | some (idx, _) => idx | none => 0)

theorem rootCutoffM_cost_le {P : Type} (t : Trie (ℕ × Key P)) (ansDigest : Digest) :
    (rootCutoffM t ansDigest).cost ≤ Trie.lookupCost := by
  simp only [rootCutoffM, bind_cost, mk_pure_cost, OpCost.add_zero]
  exact Trie.lookupM_cost_le ansDigest t

theorem rootCutoffM_eq_pre_length {P X : Type} {bad : Fault P X} {l : Log P X}
    (ok : Clean bad l) {r : Root P X} {i : Test} (habs : r.absorbed l i) :
    (rootCutoffM (buildLogTrieM l).val r.answer.1).val = r.pre.length := by
  obtain ⟨nw, hnw⟩ := habs
  have hlook :
      (Trie.lookupM r.answer.1 (buildLogTrieM l).val).val =
        some (r.pre.length, .ask i 0 r.payload r.state r.digest) :=
    (buildLogTrieM_lookup_some ok r.answer.1 r.pre.length _).mpr
      ⟨nw, r.pre, r.answer.2, hnw, rfl⟩
  simp only [rootCutoffM, bind_val, mk_pure_val, hlook]

/-- Metered MSB-first `n`-bit Merkle path generation matching `Exchange.Strict.Run.path`. -/
def pathBitsM (idx : ℕ) : ℕ → CostM (List Bool)
  | 0 => CostM.pure []
  | n + 1 => do
    tickCmp 1
    let bs ← pathBitsM idx n
    CostM.pure (decide (idx / 2 ^ n % 2 = 1) :: bs)

theorem pathBitsM_val (idx n : ℕ) :
    (pathBitsM idx n).val = Exchange.Strict.Run.path idx n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pathBitsM, Exchange.Strict.Run.path, bind_val, mk_pure_val, tickCmp, ih]

theorem pathBitsM_cost (idx n : ℕ) :
    (pathBitsM idx n).cost = n • OpCost.ofCmp 1 := by
  induction n with
  | zero => simp [pathBitsM, OpCost.zero_smul]
  | succ n ih =>
    simp only [pathBitsM, bind_cost, mk_pure_cost, tickCmp, ih, OpCost.add_zero, OpCost.succ_smul]
    rw [OpCost.add_comm]

/-- Metered recovery of one leaf from a shared binary trie given a pre-fetched `ℕ` cutoff,
root digest, fallback payload, and leaf index (MSB-first 21-bit path). -/
def trieLeafIdxM {P : Type} (t : Trie (ℕ × Key P)) (cutoff : ℕ) (rootDigest : Digest)
    (fallback : P) (leafIdx : ℕ) : CostM P := do
  let bs ← pathBitsM leafIdx 21
  let v ← trieDescendM t cutoff rootDigest bs
  CostM.pure (v.getD fallback)

def leafRecoverCost : OpCost := 21 • OpCost.ofCmp 1 + 22 • lookupBeforeCost

theorem trieLeafIdxM_cost_le {P : Type} (t : Trie (ℕ × Key P)) (cutoff : ℕ)
    (rootDigest : Digest) (fallback : P) (leafIdx : ℕ) :
    (trieLeafIdxM t cutoff rootDigest fallback leafIdx).cost ≤ leafRecoverCost := by
  simp only [trieLeafIdxM, bind_cost, mk_pure_cost, OpCost.add_zero, pathBitsM_cost, pathBitsM_val]
  have hlen : (Exchange.Strict.Run.path leafIdx 21).length = 21 := by
    have haux : ∀ m, (Exchange.Strict.Run.path leafIdx m).length = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [Exchange.Strict.Run.path, ih]
    exact haux 21
  have hd := trieDescendM_cost_le t cutoff rootDigest (Exchange.Strict.Run.path leafIdx 21)
  rw [hlen] at hd
  exact OpCost.add_le_add (OpCost.le_refl _) hd

/-- Minimal computable root metadata needed by the shared-trie leaf recovery stage:
the three Merkle root digests and their three absorption output digests in the shared log. -/
structure RootDigests where
  firstDigest   : Digest
  firstAns      : Digest
  secondDigest  : Digest
  secondAns     : Digest
  foldedDigest  : Digest
  foldedAns     : Digest
  deriving DecidableEq, Repr

def RootDigests.ofRoots {P X : Type} (roots : Roots P X) : RootDigests where
  firstDigest  := roots.first.digest
  firstAns     := roots.first.answer.1
  secondDigest := roots.second.digest
  secondAns    := roots.second.answer.1
  foldedDigest := roots.folded.digest
  foldedAns    := roots.folded.answer.1

/-- Computable metered recovery of all `2^21 + 2^21 + 2^19` V2 Merkle leaves from a single
shared binary trie `t`: fetches each root cutoff once via `rootCutoffM` (`O(1)` in `q`),
generates every 21-bit MSB-first path inside `CostM`, and descends `t`. -/
def recoverLeavesV2M (t : Trie (ℕ × Key Exchange.Bytes)) (rd : RootDigests) :
    CostM (Leaves Exchange.Bytes) := do
  let c1 ← rootCutoffM t rd.firstAns
  let c2 ← rootCutoffM t rd.secondAns
  let cf ← rootCutoffM t rd.foldedAns
  let first ← gridM fun i : Line₁ =>
    trieLeafIdxM t c1 rd.firstDigest ([] : Exchange.Bytes) (4 * i.1.val + i.2.val)
  let second ← gridM fun i : Line₁ =>
    trieLeafIdxM t c2 rd.secondDigest ([] : Exchange.Bytes) (4 * i.1.val + i.2.val)
  let folded ← tabM fun i : Line₂ =>
    trieLeafIdxM t cf rd.foldedDigest ([] : Exchange.Bytes) i.val
  CostM.pure ⟨first, second, folded⟩

def recoverLeavesV2Cost : OpCost :=
  3 • Trie.lookupCost + (524288 * 4 + 524288 * 4 + 524288) • leafRecoverCost

theorem recoverLeavesV2M_cost_le (t : Trie (ℕ × Key Exchange.Bytes)) (rd : RootDigests) :
    (recoverLeavesV2M t rd).cost ≤ recoverLeavesV2Cost := by
  simp only [recoverLeavesV2M, bind_cost, mk_pure_cost, OpCost.add_zero]
  have hc1 := rootCutoffM_cost_le t rd.firstAns
  have hc2 := rootCutoffM_cost_le t rd.secondAns
  have hcf := rootCutoffM_cost_le t rd.foldedAns
  have hg1 := gridM_cost_le_const
    (fun i : Line₁ => trieLeafIdxM t (rootCutoffM t rd.firstAns).val rd.firstDigest [] (4 * i.1.val + i.2.val))
    (fun i => trieLeafIdxM_cost_le _ _ _ _ _)
  have hg2 := gridM_cost_le_const
    (fun i : Line₁ => trieLeafIdxM t (rootCutoffM t rd.secondAns).val rd.secondDigest [] (4 * i.1.val + i.2.val))
    (fun i => trieLeafIdxM_cost_le _ _ _ _ _)
  have hg3 : (tabM fun i : Line₂ =>
      trieLeafIdxM t (rootCutoffM t rd.foldedAns).val rd.foldedDigest [] i.val).cost ≤
      524288 • leafRecoverCost := by
    rw [tabM_cost]
    exact sumFin_le_const fun i => trieLeafIdxM_cost_le _ _ _ _ _
  have htot := OpCost.add_le_add hc1 (OpCost.add_le_add hc2 (OpCost.add_le_add hcf
    (OpCost.add_le_add hg1 (OpCost.add_le_add hg2 hg3))))
  refine OpCost.le_trans htot (OpCost.le_refl _ |>.trans_eq ?_)
  ext <;> simp [recoverLeavesV2Cost] <;> ring

theorem recoverLeavesV2Cost_exact :
    recoverLeavesV2Cost = ⟨0, 0, 0, 26778010368, 26678919939, 26575110912⟩ ∧
    recoverLeavesV2Cost.total = 80032041219 :=
  ⟨rfl, rfl⟩

private theorem exchange_line_val (i : Line₁) :
    (Exchange.line i).val = 4 * i.1.val + i.2.val := by
  exact fibreIdx_eq i.1 i.2

private theorem trieLeafIdxM_val {P : Type} (t : Trie (ℕ × Key P)) (cutoff : ℕ)
    (rootDigest : Digest) (fallback : P) (leafIdx : ℕ) :
    (trieLeafIdxM t cutoff rootDigest fallback leafIdx).val =
      (trieDescendM t cutoff rootDigest (Exchange.Strict.Run.path leafIdx 21)).val.getD fallback := by
  rw [trieLeafIdxM, bind_val, bind_val, mk_pure_val, pathBitsM_val]

private theorem recoverLeavesV2M_val (t : Trie (ℕ × Key Exchange.Bytes)) (rd : RootDigests) :
    (recoverLeavesV2M t rd).val =
      ⟨fun i => (trieLeafIdxM t (rootCutoffM t rd.firstAns).val rd.firstDigest []
          (4 * i.1.val + i.2.val)).val,
       fun i => (trieLeafIdxM t (rootCutoffM t rd.secondAns).val rd.secondDigest []
          (4 * i.1.val + i.2.val)).val,
       fun i => (trieLeafIdxM t (rootCutoffM t rd.foldedAns).val rd.foldedDigest [] i.val).val⟩ := by
  rw [recoverLeavesV2M, bind_val, bind_val, bind_val, bind_val, gridM_val, bind_val, gridM_val,
    bind_val, tabM_val, mk_pure_val]

private theorem v2Layout_zero : v2Layout.zero = ([] : Exchange.Bytes) := rfl
private theorem v2Layout_path (i : Line₁) :
    v2Layout.path i = Exchange.Strict.Run.path (Exchange.line i).val 21 := rfl
private theorem v2Layout_foldedPath (i : Line₂) :
    v2Layout.foldedPath i = Exchange.Strict.Run.path i.val 21 := rfl

theorem recoverLeavesV2M_eq_complete {X : Type}
    (D : Geometry M F G) (m : Finset F) [Nonempty (Outside m)]
    (w : Coins D m) (roots : Roots Exchange.Bytes X) {leaves : Leaves Exchange.Bytes}
    {l : Log Exchange.Bytes X} {bad : Fault Exchange.Bytes X} (ok : Clean bad l)
    (auth : Paths D m w v2Layout roots leaves l) :
    (recoverLeavesV2M (buildLogTrieM l).val (RootDigests.ofRoots roots)).val =
      complete v2Layout roots := by
  have hc1 := rootCutoffM_eq_pre_length ok auth.first
  have hc2 := rootCutoffM_eq_pre_length ok auth.second
  have hcf := rootCutoffM_eq_pre_length ok auth.folded
  have suf1 : ∃ newer, l = newer ++ roots.first.pre := by
    obtain ⟨nw, hnw⟩ := auth.first
    exact ⟨nw ++ [(.ask .copy 0 roots.first.payload roots.first.state roots.first.digest,
      roots.first.answer)], by simp [hnw]⟩
  have suf2 : ∃ newer, l = newer ++ roots.second.pre := by
    obtain ⟨nw, hnw⟩ := auth.second
    exact ⟨nw ++ [(.ask .theta 0 roots.second.payload roots.second.state roots.second.digest,
      roots.second.answer)], by simp [hnw]⟩
  have suf3 : ∃ newer, l = newer ++ roots.folded.pre := by
    obtain ⟨nw, hnw⟩ := auth.folded
    exact ⟨nw ++ [(.ask .fold₁ 0 roots.folded.payload roots.folded.state roots.folded.digest,
      roots.folded.answer)], by simp [hnw]⟩
  rw [recoverLeavesV2M_val]
  unfold complete
  congr 1
  · funext i
    rw [trieLeafIdxM_val, RootDigests.ofRoots, hc1, ← exchange_line_val i,
      trieDescendM_eq_descend ok suf1, Root.value, v2Layout_path, v2Layout_zero,
      ← lookup (prior_clean ok auth.first).1]
  · funext i
    rw [trieLeafIdxM_val, RootDigests.ofRoots, hc2, ← exchange_line_val i,
      trieDescendM_eq_descend ok suf2, Root.value, v2Layout_path, v2Layout_zero,
      ← lookup (prior_clean ok auth.second).1]
  · funext i
    rw [trieLeafIdxM_val, RootDigests.ofRoots, hcf,
      trieDescendM_eq_descend ok suf3, Root.value, v2Layout_foldedPath, v2Layout_zero,
      ← lookup (prior_clean ok auth.folded).1]

#print axioms rootCutoffM_cost_le
#print axioms rootCutoffM_eq_pre_length
#print axioms pathBitsM_val
#print axioms pathBitsM_cost
#print axioms recoverLeavesV2M_cost_le
#print axioms recoverLeavesV2Cost_exact
#print axioms recoverLeavesV2M_eq_complete
end V2.Cost2
