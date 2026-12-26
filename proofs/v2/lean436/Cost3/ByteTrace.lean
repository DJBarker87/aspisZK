import Cost2.Trie
import Cost2.Decode
import GeomDec.ScaledLayout
import P7.Reader

/-!
# Metered raw byte-oracle trace indexing and lifting inside `CostM` (`Cost3/ByteTrace.lean`)

Closes the trace-lifting half of Scope Limit 3 from `REFEREE-XCOST2.md`: instead of passing
an already-lifted grouped-RO log `glog` into the extractor from outside `CostM`, we index the
raw byte-oracle SHA-256 query trace `z : Exchange.Trace` ONCE inside `CostM` across all `k`
campaign submissions, building two synchronized tries in a single chronological pass:

1. **`fwd : ByteTrie Digest`**: a 256-way byte-keyed trie storing `x ↦ d` for all queries with
   `x.length ≤ 2598` (covering every transcript absorption, squeeze, advance, reseed, branch,
   and leaf in `V2-PIN-1`), proving exact equality with `z.lookup key` on every key of length
   `≤ 2598`.
2. **`merkle : Trie (ℕ × Key Exchange.Bytes)`**: a 256-bit digest-keyed binary trie using
   single-pass first-write-wins `TrieIfAbsent.insertM` and metered `parseMerkleKeyM` for every
   ordinary query (`36 ≤ x.length`), proving that `Cost2.recoverLeavesV2M` run directly on
   `idx.merkle` recovers `RO.complete v2ScaledLayout.pathsLayout roots` identically on any clean
   lifted byte-oracle trace.
-/

namespace V2.Cost3

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### Part 1: 256-way byte-keyed trie `ByteTrie` inside `CostM` -/

/-- 256-way byte-keyed trie mapping byte strings `Exchange.Bytes` to values `α`. -/
inductive ByteTrie (α : Type) : Type where
  | empty : ByteTrie α
  | node  : Option α → (Fin 256 → ByteTrie α) → ByteTrie α

namespace ByteTrie

variable {α : Type}

/-- Per-byte step cost in `ByteTrie`: 1 memory read + 1 trie edge step. -/
def stepCost : OpCost := ⟨0, 0, 0, 0, 1, 1⟩

/-- Metered lookup of `key : List UInt8` in `ByteTrie α`. -/
def lookupM : List UInt8 → ByteTrie α → CostM (Option α)
  | [], .empty => do
    tickRead 1
    CostM.pure none
  | [], .node v _ => do
    tickRead 1
    CostM.pure v
  | _ :: _, .empty => do
    tickRead 1
    CostM.pure none
  | b :: bs, .node _ ch => do
    tickRead 1
    tickTrie 1
    lookupM bs (ch ⟨b.toNat, b.toNat_lt⟩)

/-- Metered insertion (overwrite) of `(key, v)` into `ByteTrie α`. -/
def insertM : List UInt8 → α → ByteTrie α → CostM (ByteTrie α)
  | [], v, .empty => do
    tickRead 1
    CostM.pure (.node (some v) (fun _ => .empty))
  | [], v, .node _ ch => do
    tickRead 1
    CostM.pure (.node (some v) ch)
  | b :: bs, v, .empty => do
    tickRead 1
    tickTrie 1
    let idx : Fin 256 := ⟨b.toNat, b.toNat_lt⟩
    let child ← insertM bs v .empty
    CostM.pure (.node none (fun c => if c = idx then child else .empty))
  | b :: bs, v, .node cur ch => do
    tickRead 1
    tickTrie 1
    let idx : Fin 256 := ⟨b.toNat, b.toNat_lt⟩
    let child ← insertM bs v (ch idx)
    CostM.pure (.node cur (fun c => if c = idx then child else ch c))

theorem lookupM_cost_le (key : List UInt8) (t : ByteTrie α) :
    (lookupM key t).cost ≤ key.length • stepCost + OpCost.ofRead 1 := by
  induction key generalizing t with
  | nil =>
    cases t <;> simp [lookupM, tickRead, OpCost.zero_smul, OpCost.zero_add, OpCost.add_zero] <;>
      exact OpCost.le_refl _
  | cons b bs ih =>
    cases t with
    | empty =>
      simp only [lookupM, tickRead, bind_cost, mk_pure_cost, OpCost.add_zero]
      have h0 : (0 : OpCost) ≤ (bs.length + 1) • stepCost := OpCost.zero_le _
      simpa [OpCost.zero_add] using OpCost.add_le_add h0 (OpCost.le_refl (OpCost.ofRead 1))
    | node _ ch =>
      simp only [lookupM, tickRead, tickTrie, bind_cost, List.length_cons, OpCost.succ_smul]
      have hsub := ih (ch ⟨b.toNat, b.toNat_lt⟩)
      have h1 := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
        (OpCost.add_le_add (OpCost.le_refl (OpCost.ofTrie 1)) hsub)
      refine OpCost.le_trans h1 (OpCost.le_refl _ |>.trans_eq ?_)
      ext <;> simp [stepCost, OpCost.ofRead, OpCost.ofTrie] <;> omega

theorem insertM_cost (key : List UInt8) (v : α) (t : ByteTrie α) :
    (insertM key v t).cost = key.length • stepCost + OpCost.ofRead 1 := by
  induction key generalizing t with
  | nil =>
    cases t <;> simp [insertM, tickRead, OpCost.zero_smul, OpCost.zero_add, OpCost.add_zero]
  | cons b bs ih =>
    cases t <;>
    · simp only [insertM, tickRead, tickTrie, bind_cost, mk_pure_cost, OpCost.add_zero, ih,
        List.length_cons, OpCost.succ_smul]
      ext <;> simp [stepCost, OpCost.ofRead, OpCost.ofTrie] <;> omega

theorem lookupM_empty (key : List UInt8) :
    (lookupM key (ByteTrie.empty : ByteTrie α)).val = none := by
  cases key <;> rfl

private theorem uint8_fin_eq_iff (a b : UInt8) :
    (⟨a.toNat, a.toNat_lt⟩ : Fin 256) = ⟨b.toNat, b.toNat_lt⟩ ↔ a = b := by
  constructor
  · intro h
    have hn : a.toNat = b.toNat := congrArg Fin.val h
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  · intro h; subst h; rfl

theorem lookupM_insertM (key key' : List UInt8) (v : α) (t : ByteTrie α) :
    (lookupM key' (insertM key v t).val).val =
      if key' = key then some v else (lookupM key' t).val := by
  induction key generalizing key' t with
  | nil =>
    cases key' with
    | nil =>
      cases t <;> simp [insertM, lookupM]
    | cons b' bs' =>
      cases t with
      | empty => simp [insertM, lookupM, lookupM_empty]
      | node cur ch => simp [insertM, lookupM]
  | cons b bs ih =>
    cases key' with
    | nil =>
      cases t <;> simp [insertM, lookupM]
    | cons b' bs' =>
      cases t with
      | empty =>
        simp only [insertM, lookupM, bind_val, mk_pure_val, tickRead, tickTrie]
        by_cases hb : b' = b
        · subst hb
          simp only [↓reduceIte, List.cons.injEq, true_and]
          rw [ih bs' .empty, lookupM_empty]
        · have hne : (⟨b'.toNat, b'.toNat_lt⟩ : Fin 256) ≠ ⟨b.toNat, b.toNat_lt⟩ :=
            fun h => hb ((uint8_fin_eq_iff b' b).mp h)
          have hcons : b' :: bs' ≠ b :: bs := fun h => hb (List.cons.inj h).1
          simp only [hne, ↓reduceIte, hcons, lookupM_empty]
      | node cur ch =>
        simp only [insertM, lookupM, bind_val, mk_pure_val, tickRead, tickTrie]
        by_cases hb : b' = b
        · subst hb
          simp only [↓reduceIte, List.cons.injEq, true_and]
          exact ih bs' (ch ⟨b'.toNat, b'.toNat_lt⟩)
        · have hne : (⟨b'.toNat, b'.toNat_lt⟩ : Fin 256) ≠ ⟨b.toNat, b.toNat_lt⟩ :=
            fun h => hb ((uint8_fin_eq_iff b' b).mp h)
          have hcons : b' :: bs' ≠ b :: bs := fun h => hb (List.cons.inj h).1
          simp only [hne, ↓reduceIte, hcons]

end ByteTrie

/-! ### Part 2: Single-pass first-write-wins insertion into `Cost.Trie` -/

namespace TrieIfAbsent

variable {V : Type}

/-- Single-pass 256-bit first-write-wins insertion into `Cost.Trie V`: if a leaf already exists
at `d`, preserves the existing value; otherwise writes `Trie.leaf v`. Same cost as `Trie.insertM`. -/
def insertAux : ℕ → Digest → V → Trie V → CostM (Trie V)
  | 0, _, _, Trie.leaf old => CostM.pure (Trie.leaf old)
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

def insertM (d : Digest) (v : V) (t : Trie V) : CostM (Trie V) :=
  insertAux 256 d v t

theorem insertAux_cost (n : ℕ) (d : Digest) (v : V) (t : Trie V) :
    (insertAux n d v t).cost = n • Trie.insertBitCost := by
  induction n generalizing t with
  | zero => cases t <;> simp [insertAux, OpCost.zero_smul]
  | succ n ih =>
    cases t <;> simp only [insertAux, tickTrie, tickCmp, bind_cost, OpCost.succ_smul] <;>
    (split <;> simp only [bind_cost, mk_pure_cost, OpCost.add_zero, ih] <;>
      ext <;> simp [Trie.insertBitCost, OpCost.ofTrie, OpCost.ofCmp] <;> omega)

theorem insertM_cost (d : Digest) (v : V) (t : Trie V) :
    (insertM d v t).cost = Trie.insertCost :=
  insertAux_cost 256 d v t

theorem depth_insertAux (n : ℕ) (d : Digest) (v : V) (t : Trie V) (ht : Trie.Depth t n) :
    Trie.Depth (insertAux n d v t).val n := by
  induction n generalizing t with
  | zero => cases t <;> simp [insertAux, Trie.Depth]
  | succ n ih =>
    cases t with
    | empty =>
      simp only [insertAux, bind_val]
      cases digestBit d n <;> simp [Trie.Depth, ih Trie.empty trivial]
    | leaf _ => exact ht.elim
    | node l r =>
      simp only [insertAux, bind_val]
      cases digestBit d n <;> simp [Trie.Depth, ht.1, ht.2, ih _ ht.1, ih _ ht.2]

theorem depth_insertM (d : Digest) (v : V) (t : Trie V) (ht : Trie.Depth t 256) :
    Trie.Depth (insertM d v t).val 256 :=
  depth_insertAux 256 d v t ht

theorem lookupAux_insertAux_same (n : ℕ) (d : Digest) (v : V) (t : Trie V) (ht : Trie.Depth t n) :
    (Trie.lookupAux n d (insertAux n d v t).val).val =
      ((Trie.lookupAux n d t).val <|> some v) := by
  induction n generalizing t with
  | zero =>
    cases t with
    | empty => rfl
    | leaf old => rfl
    | node _ _ => exact ht.elim
  | succ n ih =>
    cases t with
    | leaf _ => exact ht.elim
    | empty =>
      simp only [insertAux, bind_val]
      cases h : digestBit d n
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_val, mk_pure_val, Trie.lookupAux, h,
          tickRead, tickTrie, tickCmp]
        rw [ih Trie.empty trivial, Trie.lookupAux_empty]
      · simp only [↓reduceIte, bind_val, mk_pure_val, Trie.lookupAux, h,
          tickRead, tickTrie, tickCmp]
        rw [ih Trie.empty trivial, Trie.lookupAux_empty]
    | node l r =>
      simp only [insertAux, bind_val]
      cases h : digestBit d n
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_val, mk_pure_val, Trie.lookupAux, h,
          tickRead, tickTrie, tickCmp]
        exact ih l ht.1
      · simp only [↓reduceIte, bind_val, mk_pure_val, Trie.lookupAux, h,
          tickRead, tickTrie, tickCmp]
        exact ih r ht.2

theorem lookupAux_insertAux_other (n : ℕ) (d d' : Digest) (v : V) (t : Trie V)
    (ht : Trie.Depth t n) (hdiff : ∃ k < n, digestBit d k ≠ digestBit d' k) :
    (Trie.lookupAux n d' (insertAux n d v t).val).val = (Trie.lookupAux n d' t).val := by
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
        cases hd : digestBit d n <;> simp [Trie.lookupAux, ← htop, hd]
        · exact (ih Trie.empty trivial ⟨k, hlt, hne⟩).trans (Trie.lookupAux_empty n d')
        · exact (ih Trie.empty trivial ⟨k, hlt, hne⟩).trans (Trie.lookupAux_empty n d')
      · cases hd : digestBit d n <;> cases hd' : digestBit d' n <;>
          simp [hd, hd'] at htop <;>
          simp [Trie.lookupAux, hd', Trie.lookupAux_empty]
    | node l r =>
      simp only [insertAux, bind_val]
      by_cases htop : digestBit d n = digestBit d' n
      · obtain ⟨k, hk, hne⟩ := hdiff
        have hlt : k < n := by
          by_contra hge
          have heq : k = n := by omega
          subst heq; exact hne htop
        cases hd : digestBit d n <;> simp [Trie.lookupAux, ← htop, hd]
        · exact ih l ht.1 ⟨k, hlt, hne⟩
        · exact ih r ht.2 ⟨k, hlt, hne⟩
      · cases hd : digestBit d n <;> cases hd' : digestBit d' n <;>
          simp [hd, hd'] at htop <;>
          simp [Trie.lookupAux, hd']

theorem lookupM_insertM_same (d : Digest) (v : V) (t : Trie V) (ht : Trie.Depth t 256) :
    (Trie.lookupM d (insertM d v t).val).val = ((Trie.lookupM d t).val <|> some v) :=
  lookupAux_insertAux_same 256 d v t ht

theorem lookupM_insertM_ne {d d' : Digest} (hne : d ≠ d') (v : V) (t : Trie V)
    (ht : Trie.Depth t 256) :
    (Trie.lookupM d' (insertM d v t).val).val = (Trie.lookupM d' t).val :=
  lookupAux_insertAux_other 256 d d' v t ht (digestBit_ne_of_ne hne)

end TrieIfAbsent

/-! ### Part 3: Metered digest decoding, serialization, and Merkle key parsing -/

/-- Metered 32-byte digest reader matching `Exchange.digest x off` (`32` reads + `31` muls + `31` adds). -/
noncomputable def digestM (x : Exchange.Bytes) (off : ℕ) : CostM Digest := do
  let bs ← tabM fun j : Fin 32 => readByteM x (off + j.val)
  tickMul 31
  tickAdd 31
  CostM.pure (finFunctionFinEquiv (m := 256) (n := 32) (fun j => ⟨(bs j).toNat, UInt8.toNat_lt _⟩))

def digestCost : OpCost := ⟨31, 31, 0, 0, 32, 0⟩

theorem digestM_cost (x : Exchange.Bytes) (off : ℕ) : (digestM x off).cost = digestCost := by
  simp only [digestM, readByteM, bind_cost, mk_pure_cost, tickRead, tickMul, tickAdd, tabM_cost,
    sumFin_const]
  rfl

theorem digestM_val (x : Exchange.Bytes) (off : ℕ) :
    (digestM x off).val = Exchange.digest x off := by
  rw [digestM, bind_val, tabM_val, bind_val, bind_val]
  rfl

/-- Metered 32-byte digest serializer matching `Exchange.octets d` (`32` reads + `32` muls). -/
noncomputable def octetsM (d : Digest) : CostM Exchange.Bytes := do
  tickRead 32
  tickMul 32
  CostM.pure (Exchange.octets d)

def octetsCost : OpCost := ⟨0, 32, 0, 0, 32, 0⟩

theorem octetsM_cost (d : Digest) : (octetsM d).cost = octetsCost := by
  simp only [octetsM, bind_cost, mk_pure_cost, tickRead, tickMul]; rfl

theorem octetsM_val (d : Digest) : (octetsM d).val = Exchange.octets d := rfl

/-- Metered Merkle key parser inside `CostM`: distinguishes 66-byte binary Merkle parents
(`[0x52, 2] || l || r`), pinned 546-byte C1 leaves (`[0x10, 0x71]`), and pinned 194-byte
C2 (`[0x10, 0xf1]`) / folded (`[0x10, 0x72]`) leaves from all other queries. -/
noncomputable def parseMerkleKeyM (x : Exchange.Bytes) : CostM (Key Exchange.Bytes) := do
  tickRead 1
  tickCmp 3
  let len := x.length
  let b0 ← readByteM x 0
  let b1 ← readByteM x 1
  tickCmp 6
  if len = 66 ∧ b0 = 0x52 ∧ b1 = 2 then do
    let l ← digestM x 2
    let r ← digestM x 34
    CostM.pure (.parent l r)
  else if (len = 546 ∧ b0 = 0x10 ∧ b1 = 0x71) ∨
      (len = 194 ∧ b0 = 0x10 ∧ (b1 = 0xf1 ∨ b1 = 0x72)) then
    CostM.pure (.leaf x)
  else
    CostM.pure (.other x)

def parseMerkleKeyCost : OpCost :=
  ⟨0, 0, 0, 9, 3, 0⟩ + 2 • digestCost

theorem parseMerkleKeyM_cost_le (x : Exchange.Bytes) :
    (parseMerkleKeyM x).cost ≤ parseMerkleKeyCost := by
  unfold parseMerkleKeyM
  simp only [readByteM, bind_cost, tickRead, tickCmp]
  have hbranch :
      (if x.length = 66 ∧ x[0]?.getD 0 = 0x52 ∧ x[1]?.getD 0 = 2 then
        (do let l ← digestM x 2; let r ← digestM x 34; CostM.pure (Key.parent l r))
      else if (x.length = 546 ∧ x[0]?.getD 0 = 0x10 ∧ x[1]?.getD 0 = 0x71) ∨
          (x.length = 194 ∧ x[0]?.getD 0 = 0x10 ∧ (x[1]?.getD 0 = 0xf1 ∨ x[1]?.getD 0 = 0x72)) then
        CostM.pure (Key.leaf x)
      else CostM.pure (Key.other x)).cost ≤ 2 • digestCost := by
    split_ifs
    · simp only [bind_cost, mk_pure_cost, OpCost.add_zero, digestM_cost]
      exact OpCost.le_refl _ |>.trans_eq (by ext <;> simp [digestCost])
    · exact OpCost.zero_le _
    · exact OpCost.zero_le _
  have h1 := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
    (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 3))
      (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
        (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
          (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 6)) hbranch))))
  refine OpCost.le_trans h1 (OpCost.le_refl _ |>.trans_eq ?_)
  ext <;> simp [parseMerkleKeyCost, digestCost, OpCost.ofRead, OpCost.ofCmp]

private theorem octets_digest_getElem (x : Exchange.Bytes) (off : ℕ) (j : Fin 32) :
    (Exchange.octets (Exchange.digest x off))[j.val]? = some (x[off + j.val]?.getD 0) := by
  have hsz : (Exchange.octets (Exchange.digest x off)).length = 32 := by simp [Exchange.octets]
  rw [List.getElem?_eq_getElem (by rw [hsz]; exact j.isLt)]
  simp only [Exchange.octets, List.getElem_ofFn, Exchange.digest, Equiv.symm_apply_apply]
  congr 1
  exact UInt8.ofNat_toNat

private theorem eq_branch_iff (x : Exchange.Bytes) :
    x = Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34) ↔
      x.length = 66 ∧ x[0]?.getD 0 = 0x52 ∧ x[1]?.getD 0 = 2 := by
  constructor
  · intro h
    have hlen : x.length = 66 := by rw [h]; simp [Exchange.branch, Exchange.octets]
    have h0 : x[0]?.getD 0 = 0x52 := by rw [h]; rfl
    have h1 : x[1]?.getD 0 = 2 := by rw [h]; rfl
    exact ⟨hlen, h0, h1⟩
  · rintro ⟨hlen, h0, h1⟩
    have hblen : (Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34)).length = 66 := by
      simp [Exchange.branch, Exchange.octets]
    apply List.ext_getElem (by omega)
    intro k hk1 hk2
    have hget : x[k]? = (Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34))[k]? := by
      by_cases hk0 : k = 0
      · subst hk0
        have hx0 : x[0]? = some x[0] := List.getElem?_eq_getElem hk1
        rw [hx0] at h0; simp only [Option.getD_some] at h0
        rw [hx0, h0]; rfl
      · by_cases hk1' : k = 1
        · subst hk1'
          have hx1 : x[1]? = some x[1] := List.getElem?_eq_getElem hk1
          rw [hx1] at h1; simp only [Option.getD_some] at h1
          rw [hx1, h1]; rfl
        · by_cases hk34 : k < 34
          · let j : Fin 32 := ⟨k - 2, by omega⟩
            have hbr : (Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34))[k]? =
                (Exchange.octets (Exchange.digest x 2))[j.val]? := by
              unfold Exchange.branch
              rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
              have hsz : ([0x52, 2] : Exchange.Bytes).length = 2 := rfl
              rw [hsz, List.getElem?_append_left (by simp [Exchange.octets]; omega)]
            rw [hbr, octets_digest_getElem x 2 j]
            have hidx : 2 + j.val = k := by dsimp only [j]; omega
            rw [hidx, List.getElem?_eq_getElem hk1, Option.getD_some]
          · let j : Fin 32 := ⟨k - 34, by omega⟩
            have hbr : (Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34))[k]? =
                (Exchange.octets (Exchange.digest x 34))[j.val]? := by
              unfold Exchange.branch
              rw [List.getElem?_append_right (by simp [Exchange.octets]; omega)]
              have hsz : (([0x52, 2] : Exchange.Bytes) ++ Exchange.octets (Exchange.digest x 2)).length = 34 := by
                simp [Exchange.octets]
              rw [hsz]
            rw [hbr, octets_digest_getElem x 34 j]
            have hidx : 34 + j.val = k := by dsimp only [j]; omega
            rw [hidx, List.getElem?_eq_getElem hk1, Option.getD_some]
    rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hget
    exact Option.some.inj hget

private theorem take_two_eq_iff (x : Exchange.Bytes) (hlen : 2 ≤ x.length) (a b : UInt8) :
    x.take 2 = [a, b] ↔ x[0]?.getD 0 = a ∧ x[1]?.getD 0 = b := by
  rcases x with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp

private theorem leaf_iff_bytes (x : Exchange.Bytes) :
    Exchange.leaf x ↔
      (x.length = 546 ∧ x[0]?.getD 0 = 0x10 ∧ x[1]?.getD 0 = 0x71) ∨
      (x.length = 194 ∧ x[0]?.getD 0 = 0x10 ∧ (x[1]?.getD 0 = 0xf1 ∨ x[1]?.getD 0 = 0x72)) := by
  unfold Exchange.leaf
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
    · exact Or.inl ⟨h1, (take_two_eq_iff x (by omega) 0x10 0x71).mp h2⟩
    · have ⟨ha, hb⟩ := (take_two_eq_iff x (by omega) 0x10 0xf1).mp h2
      exact Or.inr ⟨h1, ha, Or.inl hb⟩
    · have ⟨ha, hb⟩ := (take_two_eq_iff x (by omega) 0x10 0x72).mp h2
      exact Or.inr ⟨h1, ha, Or.inr hb⟩
  · rintro (⟨h1, ha, hb⟩ | ⟨h1, ha, hb | hb⟩)
    · exact Or.inl ⟨h1, (take_two_eq_iff x (by omega) 0x10 0x71).mpr ⟨ha, hb⟩⟩
    · exact Or.inr ⟨h1, Or.inl ((take_two_eq_iff x (by omega) 0x10 0xf1).mpr ⟨ha, hb⟩)⟩
    · exact Or.inr ⟨h1, Or.inr ((take_two_eq_iff x (by omega) 0x10 0x72).mpr ⟨ha, hb⟩)⟩

private theorem parseMerkleKeyM_val (x : Exchange.Bytes) :
    (parseMerkleKeyM x).val =
      if x.length = 66 ∧ x[0]?.getD 0 = 0x52 ∧ x[1]?.getD 0 = 2 then
        .parent (Exchange.digest x 2) (Exchange.digest x 34)
      else if (x.length = 546 ∧ x[0]?.getD 0 = 0x10 ∧ x[1]?.getD 0 = 0x71) ∨
          (x.length = 194 ∧ x[0]?.getD 0 = 0x10 ∧ (x[1]?.getD 0 = 0xf1 ∨ x[1]?.getD 0 = 0x72)) then
        .leaf x
      else
        .other x := by
  unfold parseMerkleKeyM
  rw [bind_val, bind_val, bind_val, bind_val, bind_val]
  have hb0 : (readByteM x 0).val = x[0]?.getD 0 := rfl
  have hb1 : (readByteM x 1).val = x[1]?.getD 0 := rfl
  rw [hb0, hb1]
  split_ifs
  · rw [bind_val, bind_val, mk_pure_val, digestM_val, digestM_val]
  · rfl
  · rfl

theorem parseMerkleKeyM_eq_parent (x : Exchange.Bytes) (l r : Digest) :
    (parseMerkleKeyM x).val = .parent l r ↔ Exchange.parse x = .parent l r := by
  rw [parseMerkleKeyM_val]
  unfold Exchange.parse
  by_cases hb : x = Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34)
  · have hb' := (eq_branch_iff x).mp hb
    rw [ite_eq_left_of_eq_true _ _ (eq_true hb'), ite_eq_left_of_eq_true _ _ (eq_true hb)]
  · have hb' : ¬(x.length = 66 ∧ x[0]?.getD 0 = 0x52 ∧ x[1]?.getD 0 = 2) :=
      fun h => hb ((eq_branch_iff x).mpr h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hb'), ite_eq_right_of_eq_false _ _ (eq_false hb)]
    split_ifs <;> simp

theorem parseMerkleKeyM_eq_leaf (x y : Exchange.Bytes) :
    (parseMerkleKeyM x).val = .leaf y ↔ Exchange.parse x = .leaf y := by
  rw [parseMerkleKeyM_val]
  unfold Exchange.parse
  by_cases hb : x = Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34)
  · have hb' := (eq_branch_iff x).mp hb
    rw [ite_eq_left_of_eq_true _ _ (eq_true hb'), ite_eq_left_of_eq_true _ _ (eq_true hb)]
  · have hb' : ¬(x.length = 66 ∧ x[0]?.getD 0 = 0x52 ∧ x[1]?.getD 0 = 2) :=
      fun h => hb ((eq_branch_iff x).mpr h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hb'), ite_eq_right_of_eq_false _ _ (eq_false hb)]
    by_cases hl : Exchange.leaf x
    · have hl' := (leaf_iff_bytes x).mp hl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hl'), ite_eq_left_of_eq_true _ _ (eq_true hl)]
    · have hl' : ¬((x.length = 546 ∧ x[0]?.getD 0 = 0x10 ∧ x[1]?.getD 0 = 0x71) ∨
          (x.length = 194 ∧ x[0]?.getD 0 = 0x10 ∧ (x[1]?.getD 0 = 0xf1 ∨ x[1]?.getD 0 = 0x72))) :=
        fun h => hl ((leaf_iff_bytes x).mpr h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hl'), ite_eq_right_of_eq_false _ _ (eq_false hl)]
      split_ifs <;> simp

/-! ### Part 4: Single-pass shared byte-trace index `indexByteTraceM` inside `CostM` -/

/-- Synchronized reverse Merkle trie and forward byte-keyed transcript trie built in one
chronological pass over `z : Exchange.Trace`. -/
structure ByteTraceIndex where
  merkle : Trie (ℕ × Key Exchange.Bytes)
  fwd    : ByteTrie Digest
  len    : ℕ

/-- Maximum byte length of any query inspected by `parseProof` (row 34 = `32 + 6 + 2560 = 2598`). -/
def maxTranscriptQueryBytes : ℕ := 2598

/-- Index a raw byte-oracle SHA-256 trace `z : Exchange.Trace` ONCE inside `CostM`, walking
from oldest entry (`0`) to newest (`z.length - 1`):
- inserts `(x ↦ d)` into `fwd` for all `x.length ≤ 2598` (matching `z.lookup`),
- parses Merkle keys and inserts `d ↦ (idx, k)` first-write-wins into `merkle` for all
  ordinary queries (`36 ≤ x.length`). -/
noncomputable def indexByteTraceM : Exchange.Trace → CostM ByteTraceIndex
  | [] => CostM.pure ⟨Trie.empty, ByteTrie.empty, 0⟩
  | (x, d) :: rest => do
    let st ← indexByteTraceM rest
    tickRead 1
    tickCmp 2
    let fwd' ← if x.length ≤ maxTranscriptQueryBytes then
      ByteTrie.insertM x d st.fwd
    else
      CostM.pure st.fwd
    let mkl' ← if 36 ≤ x.length then do
      let k ← parseMerkleKeyM x
      TrieIfAbsent.insertM d (st.len, k) st.merkle
    else
      CostM.pure st.merkle
    CostM.pure ⟨mkl', fwd', st.len + 1⟩

/-- Worst-case per-entry cost of `indexByteTraceM` (`5,912` elementary ops). -/
def byteTraceEntryCost : OpCost :=
  OpCost.ofRead 1 + OpCost.ofCmp 2 +
  (maxTranscriptQueryBytes • ByteTrie.stepCost + OpCost.ofRead 1) +
  parseMerkleKeyCost + Trie.insertCost

theorem byteTraceEntryCost_exact :
    byteTraceEntryCost = ⟨62, 62, 0, 267, 2667, 2854⟩ ∧
    byteTraceEntryCost.fieldOps = 124 ∧
    byteTraceEntryCost.total = 5912 :=
  ⟨rfl, rfl, rfl⟩

private theorem indexByteTraceM_cons_val (x : Exchange.Bytes) (d : Digest) (rest : Exchange.Trace) :
    (indexByteTraceM ((x, d) :: rest)).val =
      { merkle := if 36 ≤ x.length then
          (TrieIfAbsent.insertM d ((indexByteTraceM rest).val.len, (parseMerkleKeyM x).val)
            (indexByteTraceM rest).val.merkle).val
        else (indexByteTraceM rest).val.merkle
        fwd := if x.length ≤ maxTranscriptQueryBytes then
          (ByteTrie.insertM x d (indexByteTraceM rest).val.fwd).val
        else (indexByteTraceM rest).val.fwd
        len := (indexByteTraceM rest).val.len + 1 } := by
  conv_lhs => unfold indexByteTraceM
  rw [bind_val, bind_val, bind_val]
  by_cases h1 : x.length ≤ maxTranscriptQueryBytes <;>
  by_cases h2 : 36 ≤ x.length <;>
  simp [h1, h2]

theorem indexByteTraceM_cost_le (z : Exchange.Trace) :
    (indexByteTraceM z).cost ≤ z.length • byteTraceEntryCost := by
  induction z with
  | nil =>
    simp only [indexByteTraceM, mk_pure_cost, List.length_nil, OpCost.zero_smul]
    exact OpCost.le_refl _
  | cons hd rest ih =>
    rcases hd with ⟨x, d⟩
    have hcost : (indexByteTraceM ((x, d) :: rest)).cost =
        (indexByteTraceM rest).cost +
        (OpCost.ofRead 1 + (OpCost.ofCmp 2 +
          ((if x.length ≤ maxTranscriptQueryBytes then
              (ByteTrie.insertM x d (indexByteTraceM rest).val.fwd).cost else 0) +
           (if 36 ≤ x.length then
              (parseMerkleKeyM x).cost + Trie.insertCost else 0)))) := by
      conv_lhs => unfold indexByteTraceM
      rw [bind_cost, bind_cost, bind_cost]
      by_cases h1 : x.length ≤ maxTranscriptQueryBytes <;>
      by_cases h2 : 36 ≤ x.length <;>
      simp [h1, h2, tickRead, tickCmp, TrieIfAbsent.insertM_cost, OpCost.add_zero]
    rw [hcost, List.length_cons, OpCost.succ_smul]
    have hfwd :
        (if x.length ≤ maxTranscriptQueryBytes then
          (ByteTrie.insertM x d (indexByteTraceM rest).val.fwd).cost else 0) ≤
        maxTranscriptQueryBytes • ByteTrie.stepCost + OpCost.ofRead 1 := by
      split_ifs with hlen
      · rw [ByteTrie.insertM_cost]
        exact OpCost.add_le_add (OpCost.smul_le_smul_right hlen _) (OpCost.le_refl _)
      · exact OpCost.zero_le _
    have hmkl :
        (if 36 ≤ x.length then (parseMerkleKeyM x).cost + Trie.insertCost else 0) ≤
        parseMerkleKeyCost + Trie.insertCost := by
      split_ifs
      · exact OpCost.add_le_add (parseMerkleKeyM_cost_le x) (OpCost.le_refl _)
      · exact OpCost.zero_le _
    have hstep := OpCost.add_le_add ih
      (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
        (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 2))
          (OpCost.add_le_add hfwd hmkl)))
    refine OpCost.le_trans hstep (OpCost.le_refl _ |>.trans_eq ?_)
    ext <;> simp [byteTraceEntryCost, ByteTrie.stepCost, parseMerkleKeyCost, digestCost,
      Trie.insertCost, Trie.insertBitCost, OpCost.ofRead, OpCost.ofCmp, maxTranscriptQueryBytes]

theorem indexByteTraceM_len (z : Exchange.Trace) :
    (indexByteTraceM z).val.len = z.length := by
  induction z with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨x, d⟩
    rw [indexByteTraceM_cons_val, List.length_cons, ih]

theorem indexByteTraceM_depth (z : Exchange.Trace) :
    Trie.Depth (indexByteTraceM z).val.merkle 256 := by
  induction z with
  | nil => exact Trie.depth_empty 256
  | cons hd rest ih =>
    rcases hd with ⟨x, d⟩
    rw [indexByteTraceM_cons_val]
    dsimp only
    split_ifs
    · exact TrieIfAbsent.depth_insertM _ _ _ ih
    · exact ih

/-- Forward byte-trie exactness: for ANY byte trace `z` and any key of length `≤ 2598`,
`ByteTrie.lookupM` on `(indexByteTraceM z).val.fwd` equals `z.lookup key` identically. -/
theorem indexByteTraceM_fwd_eq_lookup (z : Exchange.Trace) (key : Exchange.Bytes)
    (hlen : key.length ≤ maxTranscriptQueryBytes) :
    (ByteTrie.lookupM key (indexByteTraceM z).val.fwd).val = z.lookup key := by
  induction z with
  | nil =>
    simp [indexByteTraceM, ByteTrie.lookupM_empty, List.lookup]
  | cons hd rest ih =>
    rcases hd with ⟨x, d⟩
    rw [indexByteTraceM_cons_val]
    dsimp only
    by_cases hkx : key = x
    · subst hkx
      simp only [hlen, ↓reduceIte, ByteTrie.lookupM_insertM, List.lookup, beq_self_eq_true]
    · have hbeq : (key == x) = false := beq_false_of_ne hkx
      simp only [List.lookup, hbeq]
      split_ifs
      · rw [ByteTrie.lookupM_insertM, ite_eq_right_of_eq_false _ _ (eq_false hkx), ih]
      · exact ih

/-! ### Part 5: Merkle reverse-trie correspondence on lifted byte-oracle traces -/

private theorem indexByteTraceM_merkle_lookup (z : Exchange.Trace) (d : Digest) :
    ∀ idx k,
      (Trie.lookupM d (indexByteTraceM z).val.merkle).val = some (idx, k) →
      ∃ pre x post, z = post ++ (x, d) :: pre ∧ pre.length = idx ∧
        36 ≤ x.length ∧ k = (parseMerkleKeyM x).val := by
  induction z with
  | nil =>
    intro idx k h
    simp [indexByteTraceM, Trie.lookupM, Trie.lookupAux_empty] at h
  | cons hd rest ih =>
    rcases hd with ⟨x, d'⟩
    intro idx k h
    rw [indexByteTraceM_cons_val] at h
    dsimp only at h
    split_ifs at h with hx
    · by_cases hdd : d' = d
      · subst hdd
        rw [TrieIfAbsent.lookupM_insertM_same d' _ _ (indexByteTraceM_depth rest)] at h
        cases hprev : (Trie.lookupM d' (indexByteTraceM rest).val.merkle).val with
        | some old =>
          rw [hprev] at h
          change some old = some (idx, k) at h
          have heq := Option.some.inj h
          obtain ⟨pre, x0, post, hz, hlen, h36, hk⟩ := ih idx k (by rwa [← heq])
          exact ⟨pre, x0, (x, d') :: post, by rw [hz]; rfl, hlen, h36, hk⟩
        | none =>
          rw [hprev] at h
          change some ((indexByteTraceM rest).val.len, (parseMerkleKeyM x).val) = some (idx, k) at h
          have heq := Option.some.inj h
          rw [Prod.mk.injEq] at heq
          exact ⟨rest, x, [], rfl, by rw [← heq.1, indexByteTraceM_len], hx, heq.2.symm⟩
      · rw [TrieIfAbsent.lookupM_insertM_ne hdd _ _ (indexByteTraceM_depth rest)] at h
        obtain ⟨pre, x0, post, hz, hlen, h36, hk⟩ := ih idx k h
        exact ⟨pre, x0, (x, d') :: post, by rw [hz]; rfl, hlen, h36, hk⟩
    · obtain ⟨pre, x0, post, hz, hlen, h36, hk⟩ := ih idx k h
      exact ⟨pre, x0, (x, d') :: post, by rw [hz]; rfl, hlen, h36, hk⟩

private theorem indexByteTraceM_merkle_some_of_mem (z : Exchange.Trace) {x : Exchange.Bytes}
    {d : Digest} (hmem : (x, d) ∈ z) (h36 : 36 ≤ x.length) :
    ((Trie.lookupM d (indexByteTraceM z).val.merkle).val).isSome := by
  induction z with
  | nil => simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨x', d'⟩
    rw [indexByteTraceM_cons_val]
    dsimp only
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      simp only [h36, ↓reduceIte,
        TrieIfAbsent.lookupM_insertM_same d _ _ (indexByteTraceM_depth rest)]
      cases (Trie.lookupM d (indexByteTraceM rest).val.merkle).val <;> rfl
    · have hih := ih htail
      split_ifs with hx'
      · by_cases hdd : d' = d
        · subst hdd
          rw [TrieIfAbsent.lookupM_insertM_same d' _ _ (indexByteTraceM_depth rest)]
          cases (Trie.lookupM d' (indexByteTraceM rest).val.merkle).val <;> rfl
        · rw [TrieIfAbsent.lookupM_insertM_ne hdd _ _ (indexByteTraceM_depth rest)]
          exact hih
      · exact hih

private theorem prefixLog_length {Q : ℕ} (u : Exchange.User) (w : Exchange.Words Q)
    (n : ℕ) (hn : n ≤ Q) : (Exchange.prefixLog u w n hn).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Exchange.prefix_step u w n hn, List.length_cons, ih (Nat.le_of_succ_le hn)]

private theorem trace_length_eq {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) : z.length = Q := by
  have h0 := Exchange.rebuildLog v Q le_rfl
  simpa [Nat.sub_self] using (congrArg List.length h0).trans (prefixLog_length u v.offers Q le_rfl)

private theorem trace_split_entry {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog)
    {pre post : Exchange.Trace} {x : Exchange.Bytes} {d : Digest}
    (hz : z = post ++ (x, d) :: pre) :
    ∃ (i : Fin Q), i.val = pre.length ∧ Exchange.entry z i = some (x, d) ∧
      x = Exchange.keyAt u v.offers i := by
  have hzlen := trace_length_eq v
  have hpre_lt : pre.length < Q := by
    have h1 := congrArg List.length hz
    simp only [List.length_append, List.length_cons] at h1
    omega
  let i : Fin Q := ⟨pre.length, hpre_lt⟩
  have hdrop : Q - (i.val + 1) = post.length := by
    have h1 := congrArg List.length hz
    simp only [List.length_append, List.length_cons] at h1
    dsimp only [i]
    omega
  have hent : Exchange.entry z i = some (x, d) := by
    unfold Exchange.entry
    rw [hdrop, hz, List.drop_left]
    rfl
  obtain ⟨y, hy, _⟩ := Exchange.records v i
  rw [hent] at hy
  have hx := (Prod.mk.inj (Option.some.inj hy)).1
  exact ⟨i, rfl, hent, hx⟩

private theorem unique_initial_of_clean {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog)
    {x : Exchange.Bytes} {d : Digest} (hmem : (x, d) ∈ z) (h36 : 36 ≤ x.length) :
    ∃ (i : Fin Q), Exchange.Initial u v.offers i ∧ Exchange.keyAt u v.offers i = x ∧
      v.offers i = d ∧ (v.calls i).1 = d ∧
      At glog (Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j))
        v.calls i.val) (Exchange.parse x) (v.calls i) := by
  obtain ⟨i, hinit, hkey, hoff⟩ := Exchange.firstOffer v hmem
  have hpl : v.offers i = (v.calls i).1 := Exchange.plain v i (by rw [hkey]; exact h36)
  have hat := Exchange.first (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls i
    (fun j hj h => hinit j hj (Exchange.distinct h))
  have hgl : Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls Q = glog :=
    v.groupedLog
  rw [hgl, hkey] at hat
  exact ⟨i, hinit, hkey, hoff, hpl.symm.trans hoff, hat⟩

private theorem merkle_lookup_exact {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog)
    {d : Digest} {idx : ℕ} {k : Key Exchange.Bytes}
    (hlook : (Trie.lookupM d (indexByteTraceM z).val.merkle).val = some (idx, k)) :
    ∃ (i : Fin Q), i.val = idx ∧ Exchange.Initial u v.offers i ∧
      36 ≤ (Exchange.keyAt u v.offers i).length ∧
      v.offers i = d ∧ (v.calls i).1 = d ∧
      k = (parseMerkleKeyM (Exchange.keyAt u v.offers i)).val ∧
      At glog (Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j))
        v.calls i.val) (Exchange.parse (Exchange.keyAt u v.offers i)) (v.calls i) := by
  obtain ⟨pre, x, post, hz, hpre_len, h36, hk⟩ :=
    indexByteTraceM_merkle_lookup z d idx k hlook
  obtain ⟨i, hival, _, hx⟩ := trace_split_entry v hz
  have hmem : (x, d) ∈ z := by rw [hz]; simp
  obtain ⟨i0, hinit0, hkey0, hoff0, hcall0, hat0⟩ := unique_initial_of_clean v hmem h36
  have hi0_le : i0.val ≤ i.val := by
    by_contra hlt
    push Not at hlt
    exact hinit0 i hlt (hx.symm.trans hkey0.symm)
  have hi_le : i.val ≤ i0.val := by
    by_contra hgt
    push Not at hgt
    have hzlen := trace_length_eq v
    have hpre_eq : pre = Exchange.prefixLog u v.offers i.val i.isLt.le := by
      have h1 := Exchange.rebuildLog v i.val i.isLt.le
      have hsub : Q - i.val = post.length + 1 := by
        have hlen := congrArg List.length hz
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have hdrop : (post ++ (x, d) :: pre).drop (post.length + 1) = pre := by
        rw [show post ++ (x, d) :: pre = (post ++ [(x, d)]) ++ pre by simp]
        rw [List.drop_left' (by simp)]
      have h1' : (post ++ (x, d) :: pre).drop (post.length + 1) =
          Exchange.prefixLog u v.offers i.val i.isLt.le := by
        rw [← hz, ← hsub]
        exact h1
      exact hdrop.symm.trans h1'
    have hmem_pre : (x, d) ∈ pre := by
      have hstep : Exchange.prefixLog u v.offers (i0.val + 1) i0.isLt =
          (x, d) :: Exchange.prefixLog u v.offers i0.val i0.isLt.le := by
        rw [Exchange.prefix_step u v.offers i0.val i0.isLt]
        have hnone : (Exchange.prefixLog u v.offers i0.val i0.isLt.le).lookup x = none := by
          rw [List.lookup_eq_none_iff]
          intro p hp
          rcases p with ⟨x', y⟩
          have hx' : x' = x → False := by
            intro hxx
            subst hxx
            obtain ⟨j, hj, _, hkj, _⟩ := Exchange.observed u v.offers i0.val i0.isLt.le x' y hp
            exact hinit0 j hj (hkj.trans hkey0.symm)
          exact bne_iff_ne.mpr (fun h => hx' h.symm)
        have hfin : (⟨i0.val, i0.isLt⟩ : Fin Q) = i0 := Fin.eta i0 _
        rw [hfin, hkey0, hnone, Option.getD_none, hoff0]
      have hdrop : (Exchange.prefixLog u v.offers i.val i.isLt.le).drop (i.val - (i0.val + 1)) =
          Exchange.prefixLog u v.offers (i0.val + 1) i0.isLt := by
        have hd := Exchange.dropPrefix u v.offers (i0.val + 1) (i.val - (i0.val + 1)) (by omega)
        have hadd : i0.val + 1 + (i.val - (i0.val + 1)) = i.val := by omega
        have hpref : Exchange.prefixLog u v.offers (i0.val + 1 + (i.val - (i0.val + 1))) (by omega) =
            Exchange.prefixLog u v.offers i.val i.isLt.le := by
          congr 1
        rwa [hpref] at hd
      rw [hpre_eq]
      have hmem_sub : (x, d) ∈ (Exchange.prefixLog u v.offers i.val i.isLt.le).drop (i.val - (i0.val + 1)) := by
        rw [hdrop, hstep]
        exact List.mem_cons_self
      exact List.mem_of_mem_drop hmem_sub
    have hsome_pre := indexByteTraceM_merkle_some_of_mem pre hmem_pre h36
    obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp hsome_pre
    have hpres : ∀ (l : Exchange.Trace),
        (Trie.lookupM d (indexByteTraceM (l ++ pre)).val.merkle).val = some p0 := by
      intro l
      induction l with
      | nil => exact hp0
      | cons e0 es ihl =>
        rcases e0 with ⟨xe, de⟩
        rw [List.cons_append, indexByteTraceM_cons_val]
        dsimp only
        split_ifs
        · by_cases hde : de = d
          · subst hde
            rw [TrieIfAbsent.lookupM_insertM_same de _ _ (indexByteTraceM_depth _), ihl]
            rfl
          · rw [TrieIfAbsent.lookupM_insertM_ne hde _ _ (indexByteTraceM_depth _), ihl]
        · exact ihl
    have hfull := hpres (post ++ [(x, d)])
    have hcat : (post ++ [(x, d)]) ++ pre = z := by rw [hz]; simp
    rw [hcat, hlook] at hfull
    have hp0_eq : p0 = (idx, k) := Option.some.inj hfull.symm
    obtain ⟨pre0, _, _, hpre_split, hpre0_len, _, _⟩ :=
      indexByteTraceM_merkle_lookup pre d p0.1 p0.2 hp0
    have hlen_lt : pre0.length < pre.length := by
      have h := congrArg List.length hpre_split
      simp only [List.length_append, List.length_cons] at h
      omega
    have heq_idx : p0.1 = pre.length := by rw [hp0_eq, hpre_len]
    omega
  have hi_eq : i = i0 := Fin.ext (le_antisymm hi_le hi0_le)
  subst hi_eq
  exact ⟨i, hival.trans hpre_len, hinit0, by rw [hkey0]; exact h36, hoff0, hcall0,
    by rw [hk, hkey0], by rw [hkey0]; exact hat0⟩

private theorem merkle_lookup_of_at_log {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    {bad : Fault Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) (ok : Clean bad glog)
    {i : Fin Q} (hinit : Exchange.Initial u v.offers i)
    (h36 : 36 ≤ (Exchange.keyAt u v.offers i).length) :
    (Trie.lookupM (v.offers i) (indexByteTraceM z).val.merkle).val =
      some (i.val, (parseMerkleKeyM (Exchange.keyAt u v.offers i)).val) := by
  have hmem : (Exchange.keyAt u v.offers i, v.offers i) ∈ z := by
    have h0 := Exchange.rebuildLog v Q le_rfl
    rw [Nat.sub_self, List.drop_zero] at h0
    have hdrop : (Exchange.prefixLog u v.offers Q le_rfl).drop (Q - (i.val + 1)) =
        Exchange.prefixLog u v.offers (i.val + 1) i.isLt := by
      have hd := Exchange.dropPrefix u v.offers (i.val + 1) (Q - (i.val + 1)) (by omega)
      have hadd : i.val + 1 + (Q - (i.val + 1)) = Q := by omega
      have hpref : Exchange.prefixLog u v.offers (i.val + 1 + (Q - (i.val + 1))) (by omega) =
          Exchange.prefixLog u v.offers Q le_rfl := by
        congr 1
      rwa [hpref] at hd
    have hstep : Exchange.prefixLog u v.offers (i.val + 1) i.isLt =
        (Exchange.keyAt u v.offers i, v.offers i) :: Exchange.prefixLog u v.offers i.val i.isLt.le := by
      rw [Exchange.prefix_step u v.offers i.val i.isLt]
      have hnone : (Exchange.prefixLog u v.offers i.val i.isLt.le).lookup (Exchange.keyAt u v.offers i) = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        rcases p with ⟨x', y⟩
        have hx' : x' = Exchange.keyAt u v.offers i → False := by
          intro hxx
          rw [hxx] at hp
          obtain ⟨j, hj, _, hkj, _⟩ := Exchange.observed u v.offers i.val i.isLt.le _ y hp
          exact hinit j hj hkj
        exact bne_iff_ne.mpr (fun h => hx' h.symm)
      have hfin : (⟨i.val, i.isLt⟩ : Fin Q) = i := Fin.eta i _
      rw [hfin, hnone, Option.getD_none]
    have hmem_sub : (Exchange.keyAt u v.offers i, v.offers i) ∈
        (Exchange.prefixLog u v.offers Q le_rfl).drop (Q - (i.val + 1)) := by
      rw [hdrop, hstep]; exact List.mem_cons_self
    have hmem_p := List.mem_of_mem_drop hmem_sub
    exact Eq.mp (congrArg ((Exchange.keyAt u v.offers i, v.offers i) ∈ ·) h0.symm) hmem_p
  have hsome := indexByteTraceM_merkle_some_of_mem z hmem h36
  obtain ⟨⟨idx, k⟩, hlook⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨j, hj_val, hj_init, _, _, hj_call, hj_k, hj_at⟩ := merkle_lookup_exact v hlook
  have hi_call : (v.calls i).1 = v.offers i := (Exchange.plain v i h36).symm
  have hi_at := Exchange.first (fun _ m => Exchange.parse (Exchange.keyAt u v.offers m)) v.calls i
    (fun m hm h => hinit m hm (Exchange.distinct h))
  have hgl : Exchange.logAt (fun _ m => Exchange.parse (Exchange.keyAt u v.offers m)) v.calls Q = glog :=
    v.groupedLog
  rw [hgl] at hi_at
  have hmem_i : (Exchange.parse (Exchange.keyAt u v.offers i), v.calls i) ∈ glog := by
    obtain ⟨nw, hnw⟩ := hi_at
    exact Eq.mp (congrArg ((Exchange.parse (Exchange.keyAt u v.offers i), v.calls i) ∈ ·) hnw.symm)
      (List.mem_append_right nw List.mem_cons_self)
  have hmem_j : (Exchange.parse (Exchange.keyAt u v.offers j), v.calls j) ∈ glog := by
    obtain ⟨nw, hnw⟩ := hj_at
    exact Eq.mp (congrArg ((Exchange.parse (Exchange.keyAt u v.offers j), v.calls j) ∈ ·) hnw.symm)
      (List.mem_append_right nw List.mem_cons_self)
  have hkey_eq : Exchange.parse (Exchange.keyAt u v.offers i) =
      Exchange.parse (Exchange.keyAt u v.offers j) :=
    RO.binding ok hmem_i hmem_j (hi_call.trans hj_call.symm)
  have hx_eq : Exchange.keyAt u v.offers i = Exchange.keyAt u v.offers j :=
    Exchange.distinct hkey_eq
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hx_eq (hj_init i hlt)
    · rfl
    · exact absurd hx_eq.symm (hinit j hgt)
  subst hij
  rw [hlook, ← hj_val, ← hj_k]

private theorem logAt_suffix {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) {n m : ℕ} (hnm : n ≤ m) (hmQ : m ≤ Q) :
    ∃ nw, Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls m =
      nw ++ Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls n := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨[], rfl⟩
  | succ m hnm ih =>
    obtain ⟨nw, hnw⟩ := ih (by omega)
    rw [Exchange.logAt, dite_eq_left_of_eq_true (eq_true (by omega : m < Q))]
    unfold RO.next
    split_ifs
    · exact ⟨nw, hnw⟩
    · exact ⟨_ :: nw, by rw [hnw]; rfl⟩

private theorem mem_logAt_iff_lt {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog)
    {c : ℕ} (hc : c ≤ Q) {x : Exchange.Bytes} {d : Digest} {ans : Raw (RO.v2 e)}
    (h36 : 36 ≤ x.length)
    (hmem : (Exchange.parse x, (d, ans)) ∈
      Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls c) :
    ∃ (i : Fin Q), i.val < c ∧ Exchange.Initial u v.offers i ∧
      Exchange.keyAt u v.offers i = x ∧ v.offers i = d := by
  have hex_j : ∃ j : Fin Q, j.val < c ∧ Exchange.keyAt u v.offers j = x := by
    induction c with
    | zero => simp [Exchange.logAt] at hmem
    | succ c ih =>
      rw [Exchange.logAt, dite_eq_left_of_eq_true (eq_true (by omega : c < Q))] at hmem
      unfold RO.next at hmem
      split_ifs at hmem
      · obtain ⟨j, hj, hkj⟩ := ih (by omega) hmem
        exact ⟨j, by omega, hkj⟩
      · rcases List.mem_cons.mp hmem with heq | htail
        · have hpk : Exchange.parse (Exchange.keyAt u v.offers ⟨c, by omega⟩) = Exchange.parse x :=
            (Prod.mk.inj heq).1.symm
          exact ⟨⟨c, by omega⟩, Nat.lt_succ_self _, Exchange.distinct hpk⟩
        · obtain ⟨j, hj, hkj⟩ := ih (by omega) htail
          exact ⟨j, by omega, hkj⟩
  let S : Finset (Fin Q) := Finset.univ.filter fun j => Exchange.keyAt u v.offers j = x
  obtain ⟨j0, hj0_lt, hj0_eq⟩ := hex_j
  have hSne : S.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_eq⟩⟩
  let i := S.min' hSne
  have hi_mem := Finset.mem_filter.mp (S.min'_mem hSne)
  have hi_le : i ≤ j0 := S.min'_le j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_eq⟩)
  have hi_lt : i.val < c := lt_of_le_of_lt hi_le hj0_lt
  have hi_init : Exchange.Initial u v.offers i := by
    intro m hm hmx
    have hm_in : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmx.trans hi_mem.2⟩
    exact not_lt_of_ge (S.min'_le m hm_in) hm
  have hi_at := Exchange.first (fun _ m => Exchange.parse (Exchange.keyAt u v.offers m)) v.calls i
    (fun m hm h => hi_init m hm (Exchange.distinct h))
  obtain ⟨nw, hnw⟩ := logAt_suffix v hc le_rfl
  have hmem_g : (Exchange.parse x, (d, ans)) ∈
      Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls Q := by
    rw [hnw]; exact List.mem_append_right _ hmem
  have hmem_i : (Exchange.parse x, v.calls i) ∈
      Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls Q := by
    rw [hi_mem.2] at hi_at
    obtain ⟨nw', hnw'⟩ := hi_at; rw [hnw']; simp
  have hkey_unique : ∀ (t : ℕ) {k0 : Key Exchange.Bytes} {a1 a2 : Answer (Raw (RO.v2 e))},
      (k0, a1) ∈ Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls t →
      (k0, a2) ∈ Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls t →
      a1 = a2 := by
    intro t k0 a1 a2 h1 h2
    induction t with
    | zero => simp [Exchange.logAt] at h1
    | succ t iht =>
      rw [Exchange.logAt] at h1 h2
      split_ifs at h1 h2
      · unfold RO.next at h1 h2
        split_ifs at h1 h2 with hdup
        · exact iht h1 h2
        · rcases List.mem_cons.mp h1 with he1 | ht1 <;> rcases List.mem_cons.mp h2 with he2 | ht2
          · exact (Prod.mk.inj (he1.trans he2.symm)).2
          · cases he1; exact absurd ⟨a2, ht2⟩ hdup
          · cases he2; exact absurd ⟨a1, ht1⟩ hdup
          · exact iht ht1 ht2
      · exact iht h1 h2
  have ha_eq : (d, ans) = v.calls i := hkey_unique Q hmem_g hmem_i
  have hd_eq : v.offers i = d :=
    (Exchange.plain v i (by rw [hi_mem.2]; exact h36)).trans (congrArg Prod.fst ha_eq).symm
  exact ⟨i, hi_lt, hi_init, hi_mem.2, hd_eq⟩

private theorem logAt_keys_parsed {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) (t : ℕ) {k0 : Key Exchange.Bytes}
    {a0 : Answer (Raw (RO.v2 e))}
    (h0 : (k0, a0) ∈ Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls t) :
    ∃ x', Exchange.parse x' = k0 := by
  induction t with
  | zero => simp [Exchange.logAt] at h0
  | succ t iht =>
    rw [Exchange.logAt] at h0
    split_ifs at h0
    · unfold RO.next at h0
      split_ifs at h0
      · exact iht h0
      · rcases List.mem_cons.mp h0 with heq | ht
        · exact ⟨_, (Prod.mk.inj heq).1.symm⟩
        · exact iht ht
    · exact iht h0

private theorem logAt_leaf_is_leaf {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) (t : ℕ) {x : Exchange.Bytes} {a0 : Answer (Raw (RO.v2 e))}
    (h0 : (Key.leaf x, a0) ∈
      Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls t) :
    Exchange.leaf x := by
  obtain ⟨x', hx'⟩ := logAt_keys_parsed v t h0
  have hx_eq : x' = x := by
    have hr := Exchange.roundtrip x'
    rw [hx'] at hr
    exact hr.symm
  subst hx_eq
  unfold Exchange.parse at hx'
  split_ifs at hx' with h1 h2
  exact h2

private theorem mem_logAt_of_initial_lt {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) {c : ℕ} (hc : c ≤ Q) {i : Fin Q}
    (hi_init : Exchange.Initial u v.offers i) (hlt : i.val < c) :
    (Exchange.parse (Exchange.keyAt u v.offers i), v.calls i) ∈
      Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls c := by
  obtain ⟨nw_c, hnw_c⟩ := logAt_suffix v (show i.val + 1 ≤ c by omega) hc
  rw [hnw_c]
  have hstep : (Exchange.parse (Exchange.keyAt u v.offers i), v.calls i) ∈
      Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls (i.val + 1) := by
    rw [Exchange.logAt, dite_eq_left_of_eq_true (eq_true i.isLt)]
    unfold RO.next
    split_ifs with hdup
    · obtain ⟨b0, hb0⟩ := hdup
      have hall : ∀ (t : ℕ), t ≤ i.val →
          ¬∃ b0, (Exchange.parse (Exchange.keyAt u v.offers i), b0) ∈
            Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls t := by
        intro t ht
        induction t with
        | zero => simp [Exchange.logAt]
        | succ t iht =>
          rw [Exchange.logAt, dite_eq_left_of_eq_true (eq_true (by omega : t < Q))]
          unfold RO.next
          split_ifs
          · exact iht (by omega)
          · rintro ⟨b1, hb1⟩
            rcases List.mem_cons.mp hb1 with heq | htl
            · exact hi_init ⟨t, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
                (Exchange.distinct (Prod.mk.inj heq).1.symm)
            · exact iht (by omega) ⟨b1, htl⟩
      exact absurd ⟨b0, hb0⟩ (hall i.val le_rfl)
    · exact List.mem_cons_self
  exact List.mem_append_right _ hstep

/-- Core Merkle descent equivalence on `indexByteTraceM z`: descending `(indexByteTraceM z).val.merkle`
with cutoff `c ≤ Q` (matching `pre = logAt ... c`) agrees identically with `(RO.descend pre r bs).1`
on every path `bs`. -/
theorem indexByteTraceM_descend_eq {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    {bad : Fault Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) (ok : Clean bad glog)
    {c : ℕ} (hc : c ≤ Q) (r : Digest) (bs : List Bool) :
    let pre := Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls c
    (trieDescendM (indexByteTraceM z).val.merkle c r bs).val = (RO.descend pre r bs).1 := by
  intro pre
  have hgl : Exchange.logAt (fun _ j => Exchange.parse (Exchange.keyAt u v.offers j)) v.calls Q = glog :=
    v.groupedLog
  have ok_pre : Clean bad pre := by
    obtain ⟨nw_g, hnw_g⟩ := logAt_suffix v hc le_rfl
    rw [hgl] at hnw_g
    have haux : ∀ (l₁ l₂ : Log Exchange.Bytes (Raw (RO.v2 e))),
        Clean bad (l₁ ++ l₂) → Clean bad l₂ := by
      intro l₁ l₂ h
      induction l₁ with
      | nil => exact h
      | cons _ _ ih => exact ih h.1
    exact haux nw_g pre (hnw_g ▸ ok)
  induction bs generalizing r with
  | nil =>
    simp only [trieDescendM, lookupBeforeM, bind_val, tickCmp, RO.descend]
    cases hlook : (Trie.lookupM r (indexByteTraceM z).val.merkle).val with
    | none =>
      cases hseek : (RO.seek r pre).1 with
      | none => rfl
      | some k =>
        cases k with
        | leaf x =>
          obtain ⟨a, ha⟩ := (RO.seek_spec ok_pre r (Key.leaf x)).mp hseek
          have hleaf_x := logAt_leaf_is_leaf v c ha
          obtain ⟨hparse, h36⟩ := Exchange.leafParsed x hleaf_x
          rw [← hparse] at ha
          obtain ⟨i, _, hi_init, hi_key, hi_off⟩ := mem_logAt_iff_lt v hc h36 ha
          have hl2 := merkle_lookup_of_at_log v ok hi_init (by rw [hi_key]; exact h36)
          rw [hi_off, hlook] at hl2
          contradiction
        | parent _ _ | ask _ _ _ _ _ | other _ => rfl
    | some p0 =>
      rcases p0 with ⟨idx, k⟩
      obtain ⟨i, hival, hi_init, _, _, hi_call, hi_k, _⟩ := merkle_lookup_exact v hlook
      by_cases hlt : idx < c
      · simp only [hlt, ↓reduceIte]
        have hmem_pre := mem_logAt_of_initial_lt v hc hi_init (by omega)
        have hseek : (RO.seek r pre).1 = some (Exchange.parse (Exchange.keyAt u v.offers i)) :=
          (RO.seek_spec ok_pre r _).mpr ⟨(v.calls i).2, hi_call.symm ▸ hmem_pre⟩
        rw [hseek]
        cases hk_eq : k with
        | leaf x =>
          rw [(parseMerkleKeyM_eq_leaf _ _).mp (hi_k.symm.trans hk_eq)]; rfl
        | parent l0 r0 =>
          rw [(parseMerkleKeyM_eq_parent _ _ _).mp (hi_k.symm.trans hk_eq)]; rfl
        | ask _ _ _ _ _ | other _ =>
          cases hp_eq : Exchange.parse (Exchange.keyAt u v.offers i) with
          | leaf x =>
            have := (parseMerkleKeyM_eq_leaf _ _).mpr hp_eq
            rw [← hi_k, hk_eq] at this; contradiction
          | parent _ _ | ask _ _ _ _ _ | other _ => rfl
      · simp only [hlt, ↓reduceIte]
        cases hseek : (RO.seek r pre).1 with
        | none => rfl
        | some k0 =>
          cases k0 with
          | leaf x =>
            obtain ⟨a, ha⟩ := (RO.seek_spec ok_pre r (Key.leaf x)).mp hseek
            have hleaf_x := logAt_leaf_is_leaf v c ha
            obtain ⟨hparse, h36⟩ := Exchange.leafParsed x hleaf_x
            rw [← hparse] at ha
            obtain ⟨j, hj_lt, hj_init, hj_key, hj_off⟩ := mem_logAt_iff_lt v hc h36 ha
            have hl2 := merkle_lookup_of_at_log v ok hj_init (by rw [hj_key]; exact h36)
            rw [hj_off, hlook] at hl2
            have heq := (Prod.mk.inj (Option.some.inj hl2)).1
            omega
          | parent _ _ | ask _ _ _ _ _ | other _ => rfl
  | cons b bs ih =>
    simp only [trieDescendM, lookupBeforeM, bind_val, tickCmp, RO.descend]
    cases hlook : (Trie.lookupM r (indexByteTraceM z).val.merkle).val with
    | none =>
      cases hseek : (RO.seek r pre).1 with
      | none => rfl
      | some k =>
        cases k with
        | parent l0 r0 =>
          obtain ⟨a, ha⟩ := (RO.seek_spec ok_pre r (Key.parent l0 r0)).mp hseek
          have hbr_parse : Exchange.parse (Exchange.branch l0 r0) = .parent l0 r0 := by
            rw [Exchange.parse, (Exchange.pieces l0 r0).1, (Exchange.pieces l0 r0).2, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          have h36 : 36 ≤ (Exchange.branch l0 r0).length := by simp [Exchange.branch, Exchange.octets]
          rw [← hbr_parse] at ha
          obtain ⟨i, _, hi_init, hi_key, hi_off⟩ := mem_logAt_iff_lt v hc h36 ha
          have hl2 := merkle_lookup_of_at_log v ok hi_init (by rw [hi_key]; exact h36)
          rw [hi_off, hlook] at hl2
          contradiction
        | leaf _ | ask _ _ _ _ _ | other _ => rfl
    | some p0 =>
      rcases p0 with ⟨idx, k⟩
      obtain ⟨i, hival, hi_init, _, _, hi_call, hi_k, _⟩ := merkle_lookup_exact v hlook
      by_cases hlt : idx < c
      · simp only [hlt, ↓reduceIte]
        have hmem_pre := mem_logAt_of_initial_lt v hc hi_init (by omega)
        have hseek : (RO.seek r pre).1 = some (Exchange.parse (Exchange.keyAt u v.offers i)) :=
          (RO.seek_spec ok_pre r _).mpr ⟨(v.calls i).2, hi_call.symm ▸ hmem_pre⟩
        rw [hseek]
        cases hk_eq : k with
        | parent l0 r0 =>
          rw [(parseMerkleKeyM_eq_parent _ _ _).mp (hi_k.symm.trans hk_eq)]
          exact ih (if b then r0 else l0)
        | leaf x =>
          rw [(parseMerkleKeyM_eq_leaf _ _).mp (hi_k.symm.trans hk_eq)]; rfl
        | ask _ _ _ _ _ | other _ =>
          cases hp_eq : Exchange.parse (Exchange.keyAt u v.offers i) with
          | parent l0 r0 =>
            have := (parseMerkleKeyM_eq_parent _ _ _).mpr hp_eq
            rw [← hi_k, hk_eq] at this; contradiction
          | leaf _ | ask _ _ _ _ _ | other _ => rfl
      · simp only [hlt, ↓reduceIte]
        cases hseek : (RO.seek r pre).1 with
        | none => rfl
        | some k0 =>
          cases k0 with
          | parent l0 r0 =>
            obtain ⟨a, ha⟩ := (RO.seek_spec ok_pre r (Key.parent l0 r0)).mp hseek
            have hbr_parse : Exchange.parse (Exchange.branch l0 r0) = .parent l0 r0 := by
              rw [Exchange.parse, (Exchange.pieces l0 r0).1, (Exchange.pieces l0 r0).2, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
            have h36 : 36 ≤ (Exchange.branch l0 r0).length := by simp [Exchange.branch, Exchange.octets]
            rw [← hbr_parse] at ha
            obtain ⟨j, hj_lt, hj_init, hj_key, hj_off⟩ := mem_logAt_iff_lt v hc h36 ha
            have hl2 := merkle_lookup_of_at_log v ok hj_init (by rw [hj_key]; exact h36)
            rw [hj_off, hlook] at hl2
            have heq := (Prod.mk.inj (Option.some.inj hl2)).1
            omega
          | leaf _ | ask _ _ _ _ _ | other _ => rfl

private theorem trieLeafIdxM_val' {P : Type} (t : Trie (ℕ × Key P)) (cutoff : ℕ)
    (rootDigest : Digest) (fallback : P) (leafIdx : ℕ) :
    (trieLeafIdxM t cutoff rootDigest fallback leafIdx).val =
      (trieDescendM t cutoff rootDigest (Exchange.Strict.Run.path leafIdx 21)).val.getD fallback := by
  rw [trieLeafIdxM, bind_val, bind_val, mk_pure_val, pathBitsM_val]

private theorem recoverLeavesV2M_val' (t : Trie (ℕ × Key Exchange.Bytes)) (rd : RootDigests) :
    (recoverLeavesV2M t rd).val =
      ⟨fun i => (trieLeafIdxM t (rootCutoffM t rd.firstAns).val rd.firstDigest []
          (4 * i.1.val + i.2.val)).val,
       fun i => (trieLeafIdxM t (rootCutoffM t rd.secondAns).val rd.secondDigest []
          (4 * i.1.val + i.2.val)).val,
       fun i => (trieLeafIdxM t (rootCutoffM t rd.foldedAns).val rd.foldedDigest [] i.val).val⟩ := by
  rw [recoverLeavesV2M, bind_val, bind_val, bind_val, bind_val, gridM_val, bind_val, gridM_val,
    bind_val, tabM_val, mk_pure_val]

/-- Exact recovery of `complete v2ScaledLayout.pathsLayout sub.roots` from `(indexByteTraceM z).val.merkle`
directly on the raw byte-oracle trace `z` (no lifted `glog` passed to the extractor). -/
theorem indexByteTraceM_recoverLeaves_eq_complete {Q : ℕ} {u : Exchange.User}
    {e : Fin RO.orderF ≃ F} {z : Exchange.Trace}
    {glog : Log Exchange.Bytes (Raw (RO.v2 e))} {bad : Fault Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) (ok : Clean bad glog)
    (b : Exchange.Strict.Script Q)
    (h1_prod : Exchange.Strict.producerAt e z (b .copy 0).pos)
    (h2_prod : Exchange.Strict.producerAt e z (b .theta 0).pos)
    (h3_prod : Exchange.Strict.producerAt e z (b .fold₁ 0).pos)
    (h1_36 : 36 ≤ (Exchange.Strict.input z (b .copy 0).pos).length)
    (h2_36 : 36 ≤ (Exchange.Strict.input z (b .theta 0).pos).length)
    (h3_36 : 36 ≤ (Exchange.Strict.input z (b .fold₁ 0).pos).length)
    (w : Coins v2Geometry Record.excluded) (leaves : Leaves Exchange.Bytes)
    (auth : Paths v2Geometry Record.excluded w v2ScaledLayout.pathsLayout
      ⟨Exchange.Strict.tree v (b .copy 0), Exchange.Strict.tree v (b .theta 0),
       Exchange.Strict.tree v (b .fold₁ 0)⟩ leaves glog) :
    let roots : Roots Exchange.Bytes (Raw (RO.v2 e)) :=
      ⟨Exchange.Strict.tree v (b .copy 0), Exchange.Strict.tree v (b .theta 0),
       Exchange.Strict.tree v (b .fold₁ 0)⟩
    (recoverLeavesV2M (indexByteTraceM z).val.merkle (RootDigests.ofRoots roots)).val =
      complete v2ScaledLayout.pathsLayout roots := by
  intro roots
  have hcut : ∀ (a : Exchange.Strict.SlotRecord Q),
      Exchange.Strict.producerAt e z a.pos →
      36 ≤ (Exchange.Strict.input z a.pos).length →
      (rootCutoffM (indexByteTraceM z).val.merkle (Exchange.Strict.tree v a).answer.1).val =
        a.pos.val := by
    intro a hprod h36
    have hinit : Exchange.Initial u v.offers a.pos := by
      intro j hj
      have hne := hprod.1 j hj
      rw [Exchange.Strict.requestAt v j, Exchange.Strict.requestAt v a.pos] at hne
      exact hne
    have h36' : 36 ≤ (Exchange.keyAt u v.offers a.pos).length := by
      rwa [← Exchange.Strict.requestAt v a.pos]
    have hlook := merkle_lookup_of_at_log v ok hinit h36'
    have hoff : v.offers a.pos = (v.calls a.pos).1 := Exchange.plain v a.pos h36'
    rw [hoff] at hlook
    change (rootCutoffM (indexByteTraceM z).val.merkle (v.calls a.pos).1).val = a.pos.val
    rw [rootCutoffM, bind_val, mk_pure_val, hlook]
  have hc1 := hcut (b .copy 0) h1_prod h1_36
  have hc2 := hcut (b .theta 0) h2_prod h2_36
  have hc3 := hcut (b .fold₁ 0) h3_prod h3_36
  have hline : ∀ i : Line₁, 4 * i.1.val + i.2.val = (Exchange.line i).val :=
    fun i => (fibreIdx_eq i.1 i.2).symm
  rw [recoverLeavesV2M_val']
  unfold complete
  congr 1
  · funext i
    rw [trieLeafIdxM_val', RootDigests.ofRoots, hc1, hline i]
    change (trieDescendM (indexByteTraceM z).val.merkle (b .copy 0).pos.val
        (Exchange.Strict.tree v (b .copy 0)).digest
        (v2ScaledLayout.pathsLayout.path i)).val.getD v2ScaledLayout.pathsLayout.zero = _
    rw [indexByteTraceM_descend_eq v ok (b .copy 0).pos.isLt.le]
    exact RO.lookup (RO.prior_clean ok auth.first).1 _ _ _
  · funext i
    rw [trieLeafIdxM_val', RootDigests.ofRoots, hc2, hline i]
    change (trieDescendM (indexByteTraceM z).val.merkle (b .theta 0).pos.val
        (Exchange.Strict.tree v (b .theta 0)).digest
        (v2ScaledLayout.pathsLayout.path i)).val.getD v2ScaledLayout.pathsLayout.zero = _
    rw [indexByteTraceM_descend_eq v ok (b .theta 0).pos.isLt.le]
    exact RO.lookup (RO.prior_clean ok auth.second).1 _ _ _
  · funext i
    rw [trieLeafIdxM_val', RootDigests.ofRoots, hc3]
    change (trieDescendM (indexByteTraceM z).val.merkle (b .fold₁ 0).pos.val
        (Exchange.Strict.tree v (b .fold₁ 0)).digest
        (v2ScaledLayout.pathsLayout.foldedPath i)).val.getD v2ScaledLayout.pathsLayout.zero = _
    rw [indexByteTraceM_descend_eq v ok (b .fold₁ 0).pos.isLt.le]
    exact RO.lookup (RO.prior_clean ok auth.folded).1 _ _ _

#print axioms ByteTrie.lookupM_cost_le
#print axioms ByteTrie.insertM_cost
#print axioms ByteTrie.lookupM_insertM
#print axioms TrieIfAbsent.insertM_cost
#print axioms TrieIfAbsent.lookupM_insertM_same
#print axioms TrieIfAbsent.lookupM_insertM_ne
#print axioms digestM_cost
#print axioms digestM_val
#print axioms octetsM_cost
#print axioms parseMerkleKeyM_cost_le
#print axioms parseMerkleKeyM_eq_parent
#print axioms parseMerkleKeyM_eq_leaf
#print axioms byteTraceEntryCost_exact
#print axioms indexByteTraceM_cost_le
#print axioms indexByteTraceM_fwd_eq_lookup
#print axioms indexByteTraceM_descend_eq
#print axioms indexByteTraceM_recoverLeaves_eq_complete

end V2.Cost3
