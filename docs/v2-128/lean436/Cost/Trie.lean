import Cost.Monad
import P5.Lookup
import P4.Paths
import P6.Paths

/-!
# Computable `O(q + N)` binary-trie oracle-log index and Merkle leaf recovery

Replaces the `O(N * q)` linear scan of `P6/Merkle.lean` with a 256-bit binary
trie indexed by `Digest = Fin (2^256)`. Indexing a log of length `q` takes
`256 * q` trie edge steps, and each 21-level Merkle descent takes at most
`22 * 256 = 5,632` trie edge steps independent of `q`.
-/

namespace V2.Cost

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost.CostM

/-- Binary trie keyed by the 256 bits of a `Digest = Fin (2^256)`. -/
inductive Trie (V : Type) where
  | empty : Trie V
  | leaf  : V → Trie V
  | node  : Trie V → Trie V → Trie V
  deriving DecidableEq, Repr

/-- Extract bit `k` of a 256-bit digest. -/
def digestBit (d : Digest) (k : ℕ) : Bool :=
  d.val.testBit k

/-- Distinct 256-bit digests differ at some bit position `< 256`. -/
theorem digestBit_ne_of_ne {d d' : Digest} (hne : d ≠ d') :
    ∃ k < 256, digestBit d k ≠ digestBit d' k := by
  by_contra h
  push Not at h
  apply hne
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 256
  · exact h k hk
  · have h1 : d.val < 2 ^ k := d.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : d'.val < 2 ^ k := d'.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

namespace Trie

variable {V : Type}

/-- Insert `(d, v)` at remaining bit depth `n`, charging 1 trie edge step and
1 bit comparison per level. -/
def insertAux : ℕ → Digest → V → Trie V → CostM (Trie V)
  | 0, _, v, _ => CostM.pure (Trie.leaf v)
  | n + 1, d, v, t => do
    tickTrie 1
    tickCmp 1
    match t with
    | Trie.node l r =>
      if digestBit d n then
        let r' ← insertAux n d v r
        CostM.pure (Trie.node l r')
      else
        let l' ← insertAux n d v l
        CostM.pure (Trie.node l' r)
    | _ =>
      if digestBit d n then
        let r' ← insertAux n d v Trie.empty
        CostM.pure (Trie.node Trie.empty r')
      else
        let l' ← insertAux n d v Trie.empty
        CostM.pure (Trie.node l' Trie.empty)

/-- Look up `d` at remaining bit depth `n`, charging 1 memory read per node
visited plus 1 trie edge step and 1 bit comparison per internal level. -/
def lookupAux : ℕ → Digest → Trie V → CostM (Option V)
  | 0, _, Trie.leaf v => do
    tickRead 1
    CostM.pure (some v)
  | 0, _, _ => do
    tickRead 1
    CostM.pure none
  | n + 1, d, Trie.node l r => do
    tickRead 1
    tickTrie 1
    tickCmp 1
    if digestBit d n then lookupAux n d r else lookupAux n d l
  | _ + 1, _, _ => do
    tickRead 1
    CostM.pure none

def insertM (d : Digest) (v : V) (t : Trie V) : CostM (Trie V) :=
  insertAux 256 d v t

def lookupM (d : Digest) (t : Trie V) : CostM (Option V) :=
  lookupAux 256 d t

/-- Per-bit insertion cost: 1 trie step + 1 comparison. -/
def insertBitCost : OpCost := ⟨0, 0, 0, 1, 0, 1⟩
/-- Full 256-bit insertion cost. -/
def insertCost : OpCost := 256 • insertBitCost

/-- Per-bit lookup cost: 1 trie step + 1 comparison + 1 memory read. -/
def lookupBitCost : OpCost := ⟨0, 0, 0, 1, 1, 1⟩
/-- Worst-case 256-bit lookup cost (including final leaf read). -/
def lookupCost : OpCost := 256 • lookupBitCost + OpCost.ofRead 1

theorem insertAux_cost (n : ℕ) (d : Digest) (v : V) (t : Trie V) :
    (insertAux n d v t).cost = n • insertBitCost := by
  induction n generalizing t with
  | zero => simp [insertAux, OpCost.zero_smul]
  | succ n ih =>
    cases t <;> simp only [insertAux, tickTrie, tickCmp, bind_cost, OpCost.succ_smul] <;>
    (split <;> simp only [bind_cost, mk_pure_cost, OpCost.add_zero, ih] <;>
      ext <;> simp [insertBitCost, OpCost.ofTrie, OpCost.ofCmp] <;> omega)

theorem insertM_cost (d : Digest) (v : V) (t : Trie V) :
    (insertM d v t).cost = insertCost :=
  insertAux_cost 256 d v t

theorem lookupAux_cost_le (n : ℕ) (d : Digest) (t : Trie V) :
    (lookupAux n d t).cost ≤ n • lookupBitCost + OpCost.ofRead 1 := by
  induction n generalizing t with
  | zero =>
    cases t <;> simp [lookupAux, tickRead, OpCost.zero_smul, OpCost.zero_add, OpCost.add_zero] <;>
      exact OpCost.le_refl _
  | succ n ih =>
    cases t with
    | node l r =>
      simp only [lookupAux, tickRead, tickTrie, tickCmp, bind_cost, OpCost.succ_smul]
      have hsub :
          (if digestBit d n = true then lookupAux n d r else lookupAux n d l).cost ≤
          n • lookupBitCost + OpCost.ofRead 1 := by
        split
        · exact ih r
        · exact ih l
      have h1 :
          OpCost.ofRead 1 + (OpCost.ofTrie 1 + (OpCost.ofCmp 1 +
            (if digestBit d n = true then lookupAux n d r else lookupAux n d l).cost)) ≤
          OpCost.ofRead 1 + (OpCost.ofTrie 1 + (OpCost.ofCmp 1 +
            (n • lookupBitCost + OpCost.ofRead 1))) :=
        OpCost.add_le_add (OpCost.le_refl _)
          (OpCost.add_le_add (OpCost.le_refl _) (OpCost.add_le_add (OpCost.le_refl _) hsub))
      refine OpCost.le_trans h1 ?_
      have heq :
          OpCost.ofRead 1 + (OpCost.ofTrie 1 + (OpCost.ofCmp 1 +
            (n • lookupBitCost + OpCost.ofRead 1))) =
          n • lookupBitCost + lookupBitCost + OpCost.ofRead 1 := by
        ext <;> simp [lookupBitCost, OpCost.ofRead, OpCost.ofTrie, OpCost.ofCmp] <;> omega
      rw [heq]
      exact OpCost.le_refl _
    | empty | leaf _ =>
      simp only [lookupAux, tickRead, bind_cost, mk_pure_cost, OpCost.add_zero]
      have h0 : (0 : OpCost) ≤ (n + 1) • lookupBitCost := OpCost.zero_le _
      simpa [OpCost.zero_add] using OpCost.add_le_add h0 (OpCost.le_refl (OpCost.ofRead 1))

theorem lookupM_cost_le (d : Digest) (t : Trie V) :
    (lookupM d t).cost ≤ lookupCost :=
  lookupAux_cost_le 256 d t

theorem lookupAux_empty (n : ℕ) (d : Digest) :
    (lookupAux n d (Trie.empty : Trie V)).val = none := by
  cases n <;> simp [lookupAux]

theorem lookupAux_insertAux_same (n : ℕ) (d : Digest) (v : V) (t : Trie V) :
    (lookupAux n d (insertAux n d v t).val).val = some v := by
  induction n generalizing t with
  | zero => simp [insertAux, lookupAux]
  | succ n ih =>
    cases t <;> simp only [insertAux, bind_val] <;>
    · cases h : digestBit d n <;> simp [lookupAux, h, ih]

/-- Structural invariant: all leaves lie at exact depth `n`. -/
def Depth : Trie V → ℕ → Prop
  | Trie.empty, _ => True
  | Trie.leaf _, 0 => True
  | Trie.leaf _, _ + 1 => False
  | Trie.node _ _, 0 => False
  | Trie.node l r, n + 1 => Depth l n ∧ Depth r n

theorem depth_empty (n : ℕ) : Depth (Trie.empty : Trie V) n := trivial

theorem depth_insertAux (n : ℕ) (d : Digest) (v : V) (t : Trie V) (ht : Depth t n) :
    Depth (insertAux n d v t).val n := by
  induction n generalizing t with
  | zero => simp [insertAux, Depth]
  | succ n ih =>
    cases t with
    | empty =>
      simp only [insertAux, bind_val]
      cases digestBit d n <;> simp [Depth, ih Trie.empty trivial]
    | leaf _ => exact ht.elim
    | node l r =>
      simp only [insertAux, bind_val]
      cases digestBit d n <;> simp [Depth, ht.1, ht.2, ih _ ht.1, ih _ ht.2]

theorem lookupAux_insertAux_other (n : ℕ) (d d' : Digest) (v : V) (t : Trie V)
    (ht : Depth t n) (hdiff : ∃ k < n, digestBit d k ≠ digestBit d' k) :
    (lookupAux n d' (insertAux n d v t).val).val = (lookupAux n d' t).val := by
  induction n generalizing t with
  | zero => obtain ⟨k, hk, _⟩ := hdiff; omega
  | succ n ih =>
    cases t with
    | leaf _ => exact ht.elim
    | empty =>
      simp only [insertAux, bind_val]
      by_cases htop : digestBit d n = digestBit d' n
      · obtain ⟨k, hk, hne⟩ := hdiff
        have hlt : k < n := by
          by_contra hge
          have heq : k = n := by omega
          subst heq; exact hne htop
        cases hd : digestBit d n <;> simp [lookupAux, ← htop, hd]
        · exact (ih Trie.empty trivial ⟨k, hlt, hne⟩).trans (lookupAux_empty n d')
        · exact (ih Trie.empty trivial ⟨k, hlt, hne⟩).trans (lookupAux_empty n d')
      · cases hd : digestBit d n <;> cases hd' : digestBit d' n <;>
          simp [hd, hd'] at htop <;>
          simp [lookupAux, hd', lookupAux_empty]
    | node l r =>
      simp only [insertAux, bind_val]
      by_cases htop : digestBit d n = digestBit d' n
      · obtain ⟨k, hk, hne⟩ := hdiff
        have hlt : k < n := by
          by_contra hge
          have heq : k = n := by omega
          subst heq; exact hne htop
        cases hd : digestBit d n <;> simp [lookupAux, ← htop, hd]
        · exact ih l ht.1 ⟨k, hlt, hne⟩
        · exact ih r ht.2 ⟨k, hlt, hne⟩
      · cases hd : digestBit d n <;> cases hd' : digestBit d' n <;>
          simp [hd, hd'] at htop <;>
          simp [lookupAux, hd']

theorem lookupM_insertM_same (d : Digest) (v : V) (t : Trie V) :
    (lookupM d (insertM d v t).val).val = some v :=
  lookupAux_insertAux_same 256 d v t

theorem lookupM_insertM_ne {d d' : Digest} (hne : d ≠ d') (v : V) (t : Trie V)
    (ht : Depth t 256) :
    (lookupM d' (insertM d v t).val).val = (lookupM d' t).val :=
  lookupAux_insertAux_other 256 d d' v t ht (digestBit_ne_of_ne hne)

end Trie

/-! ### Indexing a grouped `RO.Log` once in `O(q)` with chronological cutoffs -/

section GroupedRO

variable {P X : Type}

/-- Build a binary trie from a grouped oracle log `l` of length `q`, tagging
each entry with its chronological index (`0` = oldest, `q - 1` = newest). -/
def buildLogTrieAux : Log P X → CostM (Trie (ℕ × Key P) × ℕ)
  | [] => CostM.pure (Trie.empty, 0)
  | (k, a) :: rest => do
    let (t, len) ← buildLogTrieAux rest
    tickRead 1
    let t' ← Trie.insertM a.1 (len, k) t
    CostM.pure (t', len + 1)

def buildLogTrieM (l : Log P X) : CostM (Trie (ℕ × Key P)) := do
  let res ← buildLogTrieAux l
  CostM.pure res.1

/-- Per-log-entry indexing cost: 1 log read + 256 trie edge steps + 256 bit cmps. -/
def indexEntryCost : OpCost := OpCost.ofRead 1 + Trie.insertCost

theorem buildLogTrieAux_len (l : Log P X) :
    (buildLogTrieAux l).val.2 = l.length := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨k, a⟩
    simp [buildLogTrieAux, ih]

theorem buildLogTrieAux_depth (l : Log P X) :
    Trie.Depth (buildLogTrieAux l).val.1 256 := by
  induction l with
  | nil => exact Trie.depth_empty 256
  | cons e rest ih =>
    rcases e with ⟨k, a⟩
    simp only [buildLogTrieAux, bind_val, mk_pure_val]
    exact Trie.depth_insertAux 256 a.1 _ _ ih

theorem buildLogTrieAux_cost (l : Log P X) :
    (buildLogTrieAux l).cost = l.length • indexEntryCost := by
  induction l with
  | nil => simp [buildLogTrieAux, OpCost.zero_smul]
  | cons e rest ih =>
    rcases e with ⟨k, a⟩
    simp only [buildLogTrieAux, bind_cost, mk_pure_cost, tickRead, Trie.insertM_cost,
      List.length_cons, OpCost.succ_smul, OpCost.add_zero, ih]
    rfl

theorem buildLogTrieM_cost (l : Log P X) :
    (buildLogTrieM l).cost = l.length • indexEntryCost := by
  simp [buildLogTrieM, buildLogTrieAux_cost, OpCost.add_zero]

/-- On a clean log `l`, `lookupM d` recovers the unique `(idx, k)` matching `d`,
where `idx` is the length of the suffix strictly following that entry. -/
theorem buildLogTrieM_lookup_some {bad : Fault P X} {l : Log P X} (ok : Clean bad l)
    (d : Digest) (idx : ℕ) (k : Key P) :
    (Trie.lookupM d (buildLogTrieM l).val).val = some (idx, k) ↔
      ∃ newer pre x, l = newer ++ (k, d, x) :: pre ∧ pre.length = idx := by
  induction l generalizing idx with
  | nil =>
    simp [buildLogTrieM, buildLogTrieAux, Trie.lookupM, Trie.lookupAux_empty]
  | cons e rest ih =>
    rcases e with ⟨k', y, z⟩
    have hrest : Clean bad rest := ok.1
    simp only [buildLogTrieM, buildLogTrieAux, bind_val, mk_pure_val]
    by_cases heq : y = d
    · subst heq
      rw [Trie.lookupM_insertM_same, buildLogTrieAux_len]
      constructor
      · intro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨[], rest, z, rfl, rfl⟩
      · rintro ⟨newer, pre, x, hl, hlen⟩
        have hmem : (k, y, x) ∈ (k', y, z) :: rest := by rw [hl]; simp
        have hk : k' = k := binding ok List.mem_cons_self hmem rfl
        subst hk
        cases newer with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          obtain ⟨_, rfl⟩ := hl
          rw [hlen]
        | cons h' t' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          obtain ⟨_, hrestEq⟩ := hl
          have hin : (k', y, x) ∈ rest := by rw [hrestEq]; simp
          exact (ok.2.1 (Finset.mem_union_right _ (recorded hin).1)).elim
    · rw [Trie.lookupM_insertM_ne heq _ _ (buildLogTrieAux_depth rest)]
      change (Trie.lookupM d (buildLogTrieM rest).val).val = some (idx, k) ↔ _
      rw [ih hrest]
      constructor
      · rintro ⟨newer, pre, x, hr, hlen⟩
        exact ⟨(k', y, z) :: newer, pre, x, by simp [hr], hlen⟩
      · rintro ⟨newer, pre, x, hl, hlen⟩
        cases newer with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hl
          exact (heq hl.1.2.1).elim
        | cons h' t' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          exact ⟨t', pre, x, hl.2, hlen⟩

/-- Look up `d` in the shared trie, restricting to entries chronologically
earlier than `cutoff` (charging 1 comparison for `idx < cutoff`). -/
def lookupBeforeM (t : Trie (ℕ × Key P)) (cutoff : ℕ) (d : Digest) :
    CostM (Option (Key P)) := do
  let res ← Trie.lookupM d t
  match res with
  | none => CostM.pure none
  | some (idx, k) => do
    tickCmp 1
    CostM.pure (if idx < cutoff then some k else none)

def lookupBeforeCost : OpCost := Trie.lookupCost + OpCost.ofCmp 1

theorem lookupBeforeM_cost_le (t : Trie (ℕ × Key P)) (cutoff : ℕ) (d : Digest) :
    (lookupBeforeM t cutoff d).cost ≤ lookupBeforeCost := by
  simp only [lookupBeforeM, bind_cost]
  cases (Trie.lookupM d t).val with
  | none =>
    simp only [mk_pure_cost, OpCost.add_zero]
    exact OpCost.le_trans (Trie.lookupM_cost_le d t)
      (by simpa [lookupBeforeCost, OpCost.add_zero] using
        OpCost.add_le_add (OpCost.le_refl Trie.lookupCost) (OpCost.zero_le (OpCost.ofCmp 1)))
  | some ik =>
    simp only [tickCmp, bind_cost, mk_pure_cost, OpCost.add_zero]
    exact OpCost.add_le_add (Trie.lookupM_cost_le d t) (OpCost.le_refl _)

theorem lookupBeforeM_eq_seek {bad : Fault P X} {l pre : Log P X}
    (ok : Clean bad l) (hsuf : ∃ newer, l = newer ++ pre) (d : Digest) :
    (lookupBeforeM (buildLogTrieM l).val pre.length d).val = (RO.seek d pre).1 := by
  obtain ⟨newer, rfl⟩ := hsuf
  have hpre : Clean bad pre := by
    induction newer with
    | nil => exact ok
    | cons _ _ ih => exact ih ok.1
  have hiff : ∀ k : Key P,
      (lookupBeforeM (buildLogTrieM (newer ++ pre)).val pre.length d).val = some k ↔
        (RO.seek d pre).1 = some k := by
    intro k
    rw [seek_spec hpre]
    simp only [lookupBeforeM, bind_val]
    cases hlook : (Trie.lookupM d (buildLogTrieM (newer ++ pre)).val).val with
    | none =>
      simp only [mk_pure_val, reduceCtorEq, false_iff, not_exists]
      intro x hmem
      obtain ⟨p1, p2, hp⟩ := List.append_of_mem hmem
      have hfull : newer ++ pre = (newer ++ p1) ++ (k, d, x) :: p2 := by
        rw [hp, List.append_assoc]
      have hsome := (buildLogTrieM_lookup_some ok d p2.length k).mpr
        ⟨newer ++ p1, p2, x, hfull, rfl⟩
      rw [hlook] at hsome
      contradiction
    | some ik =>
      rcases ik with ⟨idx, k'⟩
      simp only [bind_val, mk_pure_val]
      obtain ⟨m1, m2, x, hm, hlen⟩ := (buildLogTrieM_lookup_some ok d idx k').mp hlook
      constructor
      · intro hite
        split at hite
        · rename_i hlt
          obtain rfl := Option.some.inj hite
          have hmem_pre : (k', d, x) ∈ pre := by
            have htot := congrArg List.length hm
            simp only [List.length_append, List.length_cons] at htot
            have hdrop : m1.length ≥ newer.length := by omega
            have htail : pre = (m1.drop newer.length) ++ (k', d, x) :: m2 := by
              have := congrArg (List.drop newer.length) hm
              rw [List.drop_left, List.drop_append_of_le_length hdrop] at this
              exact this
            rw [htail]; simp
          exact ⟨x, hmem_pre⟩
        · contradiction
      · rintro ⟨x', hmem⟩
        have hmem_full : (k, d, x') ∈ newer ++ pre := List.mem_append_right _ hmem
        have hmem_m : (k', d, x) ∈ newer ++ pre := by rw [hm]; simp
        have hkeq : k' = k := binding ok hmem_m hmem_full rfl
        subst hkeq
        obtain ⟨p1, p2, hp⟩ := List.append_of_mem hmem
        have hfull : newer ++ pre = (newer ++ p1) ++ (k', d, x') :: p2 := by
          rw [hp, List.append_assoc]
        have hsome2 := (buildLogTrieM_lookup_some ok d p2.length k').mpr
          ⟨newer ++ p1, p2, x', hfull, rfl⟩
        rw [hlook] at hsome2
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hsome2)
        have hlt : p2.length < pre.length := by
          rw [hp, List.length_append, List.length_cons]; omega
        simp [hlt]
  cases h1 : (lookupBeforeM (buildLogTrieM (newer ++ pre)).val pre.length d).val with
  | none =>
    cases h2 : (RO.seek d pre).1 with
    | none => rfl
    | some k =>
      have := (hiff k).mpr h2
      rw [h1] at this; contradiction
  | some k =>
    exact ((hiff k).mp h1).symm

/-- Cost-instrumented Merkle descent using the shared binary trie. -/
def trieDescendM (t : Trie (ℕ × Key P)) (cutoff : ℕ) (d : Digest) :
    List Bool → CostM (Option P)
  | [] => do
    let r ← lookupBeforeM t cutoff d
    CostM.pure (match r with | some (.leaf v) => some v | _ => none)
  | b :: bs => do
    let r ← lookupBeforeM t cutoff d
    match r with
    | some (.parent u w) =>
      trieDescendM t cutoff (if b then w else u) bs
    | _ => CostM.pure none

theorem trieDescendM_cost_le (t : Trie (ℕ × Key P)) (cutoff : ℕ)
    (d : Digest) (bs : List Bool) :
    (trieDescendM t cutoff d bs).cost ≤ (bs.length + 1) • lookupBeforeCost := by
  induction bs generalizing d with
  | nil =>
    simp only [trieDescendM, bind_cost, mk_pure_cost, OpCost.add_zero, List.length_nil,
      Nat.zero_add, OpCost.one_smul]
    exact lookupBeforeM_cost_le t cutoff d
  | cons b bs ih =>
    simp only [trieDescendM, bind_cost, List.length_cons]
    have hrhs : (bs.length + 1 + 1) • lookupBeforeCost =
        lookupBeforeCost + (bs.length + 1) • lookupBeforeCost := by
      rw [OpCost.succ_smul, OpCost.add_comm]
    rw [hrhs]
    cases (lookupBeforeM t cutoff d).val with
    | none =>
      simp only [mk_pure_cost]
      exact OpCost.add_le_add (lookupBeforeM_cost_le t cutoff d) (OpCost.zero_le _)
    | some k =>
      cases k with
      | parent u w =>
        exact OpCost.add_le_add (lookupBeforeM_cost_le t cutoff d) (ih (if b then w else u))
      | leaf _ | ask _ _ _ _ _ | other _ =>
        simp only [mk_pure_cost]
        exact OpCost.add_le_add (lookupBeforeM_cost_le t cutoff d) (OpCost.zero_le _)

theorem trieDescendM_eq_descend {bad : Fault P X} {l pre : Log P X}
    (ok : Clean bad l) (hsuf : ∃ newer, l = newer ++ pre) (d : Digest) (bs : List Bool) :
    (trieDescendM (buildLogTrieM l).val pre.length d bs).val = (RO.descend pre d bs).1 := by
  induction bs generalizing d with
  | nil =>
    simp only [trieDescendM, RO.descend, bind_val, mk_pure_val, lookupBeforeM_eq_seek ok hsuf]
    rfl
  | cons b bs ih =>
    simp only [trieDescendM, RO.descend, bind_val, lookupBeforeM_eq_seek ok hsuf]
    cases (RO.seek d pre).1 with
    | none => rfl
    | some k =>
      cases k with
      | parent u w => exact ih (if b then w else u)
      | leaf _ | ask _ _ _ _ _ | other _ => rfl

/-- Recover one leaf payload with default fallback `z` from the shared trie. -/
def trieLeafM (t : Trie (ℕ × Key P)) (r : Root P X) (z : P) (bs : List Bool) : CostM P := do
  let v ← trieDescendM t r.pre.length r.digest bs
  CostM.pure (v.getD z)

theorem trieLeafM_val (t : Trie (ℕ × Key P)) (r : Root P X) (z : P) (bs : List Bool) :
    (trieLeafM t r z bs).val = (trieDescendM t r.pre.length r.digest bs).val.getD z := rfl

/-- Recover all three Merkle leaf tables (`2^21 + 2^21 + 2^19 = 4,718,592`
leaves) from the shared binary trie. -/
def recoverLeavesM {B E K : Type} [Field B] [Field E] [Field K]
    (layout : Layout B E K P) (t : Trie (ℕ × Key P)) (roots : Roots P X) :
    CostM (Leaves P) := do
  let first ← gridM fun i : Line₁ => trieLeafM t roots.first layout.zero (layout.path i)
  let second ← gridM fun i : Line₁ => trieLeafM t roots.second layout.zero (layout.path i)
  let folded ← tabM fun i : Line₂ => trieLeafM t roots.folded layout.zero (layout.foldedPath i)
  CostM.pure ⟨first, second, folded⟩

/-- Closed-form cost bound for recovering all three Merkle leaf tables from
the binary trie: `(2 * 2^21 + 2^19) * 22 = 103,809,024` trie lookups,
independent of log size `q`. -/
def recoverLeavesCost : OpCost :=
  (524288 * 4 + 524288 * 4 + 524288) • (22 • lookupBeforeCost)

theorem recoverLeavesM_val {B E K : Type} [Field B] [Field E] [Field K]
    (layout : Layout B E K P) (t : Trie (ℕ × Key P)) (roots : Roots P X) :
    (recoverLeavesM layout t roots).val =
      ⟨fun i => (trieLeafM t roots.first layout.zero (layout.path i)).val,
       fun i => (trieLeafM t roots.second layout.zero (layout.path i)).val,
       fun i => (trieLeafM t roots.folded layout.zero (layout.foldedPath i)).val⟩ := by
  rw [recoverLeavesM, bind_val, gridM_val, bind_val, gridM_val, bind_val, tabM_val, mk_pure_val]

theorem recoverLeavesM_cost_le {B E K : Type} [Field B] [Field E] [Field K]
    (layout : Layout B E K P) (t : Trie (ℕ × Key P)) (roots : Roots P X) :
    (recoverLeavesM layout t roots).cost ≤ recoverLeavesCost := by
  have h1 (i : Line₁) :
      (trieLeafM t roots.first layout.zero (layout.path i)).cost ≤ 22 • lookupBeforeCost := by
    simp only [trieLeafM, bind_cost, mk_pure_cost, OpCost.add_zero]
    simpa only [layout.height i] using trieDescendM_cost_le t roots.first.pre.length roots.first.digest (layout.path i)
  have h2 (i : Line₁) :
      (trieLeafM t roots.second layout.zero (layout.path i)).cost ≤ 22 • lookupBeforeCost := by
    simp only [trieLeafM, bind_cost, mk_pure_cost, OpCost.add_zero]
    simpa only [layout.height i] using trieDescendM_cost_le t roots.second.pre.length roots.second.digest (layout.path i)
  have h3 (i : Line₂) :
      (trieLeafM t roots.folded layout.zero (layout.foldedPath i)).cost ≤ 22 • lookupBeforeCost := by
    simp only [trieLeafM, bind_cost, mk_pure_cost, OpCost.add_zero]
    simpa only [layout.foldedHeight i] using trieDescendM_cost_le t roots.folded.pre.length roots.folded.digest (layout.foldedPath i)
  rw [recoverLeavesM, bind_cost, bind_cost, bind_cost, mk_pure_cost, OpCost.add_zero]
  have g1 := gridM_cost_le_const (fun i : Line₁ => trieLeafM t roots.first layout.zero (layout.path i)) h1
  have g2 := gridM_cost_le_const (fun i : Line₁ => trieLeafM t roots.second layout.zero (layout.path i)) h2
  have g3 : (tabM fun i : Line₂ => trieLeafM t roots.folded layout.zero (layout.foldedPath i)).cost ≤
      524288 • (22 • lookupBeforeCost) := by
    rw [tabM_cost]
    exact sumFin_le_const h3
  have hsum := OpCost.add_le_add g1 (OpCost.add_le_add g2 g3)
  refine OpCost.le_trans hsum (OpCost.le_refl _ |>.trans_eq ?_)
  simp only [recoverLeavesCost, OpCost.add_smul, OpCost.add_assoc]

theorem recoverLeavesM_eq_complete {B E K : Type} [Field B] [Field E] [Field K]
    (D : Geometry B E K) (m : Finset E) [Nonempty (Outside m)] [Fintype E] [Fintype K]
    (w : Coins D m) (layout : Layout B E K P) (roots : Roots P X) {leaves : Leaves P}
    {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (auth : Paths D m w layout roots leaves l) :
    (recoverLeavesM layout (buildLogTrieM l).val roots).val = complete layout roots := by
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
  rw [recoverLeavesM_val]
  unfold complete
  congr 1
  · funext i
    rw [trieLeafM_val, trieDescendM_eq_descend ok suf1, lookup (prior_clean ok auth.first).1]; rfl
  · funext i
    rw [trieLeafM_val, trieDescendM_eq_descend ok suf2, lookup (prior_clean ok auth.second).1]; rfl
  · funext i
    rw [trieLeafM_val, trieDescendM_eq_descend ok suf3, lookup (prior_clean ok auth.folded).1]; rfl

/-- Combined indexing + recovery cost on a log of length `q`. -/
def indexAndRecoverM {B E K : Type} [Field B] [Field E] [Field K]
    (layout : Layout B E K P) (l : Log P X) (roots : Roots P X) : CostM (Leaves P) := do
  let t ← buildLogTrieM l
  recoverLeavesM layout t roots

theorem indexAndRecoverM_cost_le {B E K : Type} [Field B] [Field E] [Field K]
    (layout : Layout B E K P) (l : Log P X) (roots : Roots P X) :
    (indexAndRecoverM layout l roots).cost ≤ l.length • indexEntryCost + recoverLeavesCost := by
  rw [indexAndRecoverM, bind_cost, buildLogTrieM_cost]
  exact OpCost.add_le_add (OpCost.le_refl _) (recoverLeavesM_cost_le layout _ roots)

theorem indexAndRecoverM_eq_complete {B E K : Type} [Field B] [Field E] [Field K]
    (D : Geometry B E K) (m : Finset E) [Nonempty (Outside m)] [Fintype E] [Fintype K]
    (w : Coins D m) (layout : Layout B E K P) (roots : Roots P X) {leaves : Leaves P}
    {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (auth : Paths D m w layout roots leaves l) :
    (indexAndRecoverM layout l roots).val = complete layout roots := by
  rw [indexAndRecoverM, bind_val]
  exact recoverLeavesM_eq_complete D m w layout roots ok auth

end GroupedRO

#print axioms Trie.insertM_cost
#print axioms Trie.lookupM_cost_le
#print axioms Trie.lookupM_insertM_same
#print axioms Trie.lookupM_insertM_ne
#print axioms buildLogTrieM_cost
#print axioms lookupBeforeM_eq_seek
#print axioms trieDescendM_cost_le
#print axioms trieDescendM_eq_descend
#print axioms recoverLeavesM_cost_le
#print axioms recoverLeavesM_eq_complete
#print axioms indexAndRecoverM_cost_le
#print axioms indexAndRecoverM_eq_complete
end V2.Cost
