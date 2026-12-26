import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# KEYSPROOF: the V2 wallet key tree (key-tree version 1) as a Lean model

Source modelled: `v2-browser-wallet/src/keys_v2.rs` (`KeyTree`, `OwnerTable`, `spent_tag_bytes`,
`encode_ivk`) and `v2-browser-wallet/src/scan_resolve_v2.rs` (`resolve_decoded`) at the key release
(client R10 candidate, `pin_check16.sh`).

What is modelled.  HKDF-SHA256 is `ext` (Extract, `HMAC(salt, ikm)`) and `exp` (Expand with a single
32-byte block, `HMAC(prk, info || 0x01)`); `H` is an arbitrary function standing for HMAC-SHA256.  Every
domain string is the ASCII text of the Rust constant.  `dk` stands for `derive_identity_key_24` and `own`
for `derive_owner_key_24`; both are arbitrary functions here.

What is not modelled.  The bit-level content of HMAC, `dk` and `own` (they are arguments), the byte
encodings of the viewing-key string, the master seed modes (every mode ends in a 32-byte master), and the
legacy scheme.  The cryptographic statements about this model are in `KeyTreePrf.lean`.
-/

namespace V2.KeysProof

abbrev Bytes := List Nat
/-- A 32-byte HKDF output or key. -/
abbrev B32 := Fin 32 → Fin 256

def toBytes (k : B32) : Bytes := List.ofFn fun i => (k i).val
def ascii (s : String) : Bytes := s.toList.map Char.toNat
def u32le (d : ℕ) : Bytes := [d % 256, d / 256 % 256, d / 65536 % 256, d / 16777216 % 256]

section Hkdf
variable (H : Bytes → Bytes → B32)

/-- `HKDF-Extract(salt, ikm) = HMAC(salt, ikm)`; the salt is the HMAC key. -/
def ext (salt : Bytes) (ikm : B32) : B32 := H salt (toBytes ikm)
/-- `HKDF-Expand(prk, info, 32) = T(1) = HMAC(prk, info || 0x01)`; the PRK is the HMAC key. -/
def exp (prk : B32) (info : Bytes) : B32 := H (toBytes prk) (info ++ [1])
/-- `spent_tag_bytes`: `HKDF-Expand(tag_key, "aspis:v2:spent-tag" || commitment, 24)` is the first 24 bytes of
`T(1)`. -/
def tagInfo (cm : Bytes) : Bytes := ascii "aspis:v2:spent-tag" ++ cm
def tag24 (tk : B32) (cm : Bytes) : Fin 24 → Fin 256 :=
  fun i => exp H tk (tagInfo cm) ⟨i.val, by omega⟩
end Hkdf

/-! ## Domain strings (`keys_v2.rs` lines 46-54) -/
def sKey : Bytes := ascii "aspis:v2:keytree:v1"
def sView : Bytes := ascii "aspis:v2:keytree:v1:view-salt"
def iSpend : Bytes := ascii "aspis:v2:keytree:v1:spend"
def iView : Bytes := ascii "aspis:v2:keytree:v1:view"
def iXwing : Bytes := ascii "aspis:v2:keytree:v1:xwing"
def iChange : Bytes := ascii "aspis:v2:keytree:v1:change-envelope"
def iNkAddr : Bytes := ascii "aspis:v2:keytree:v1:nk-addr"
def iNkChg : Bytes := ascii "aspis:v2:keytree:v1:nk-chg"
def iTag : Bytes := ascii "aspis:v2:keytree:v1:spent-tag"

/-- `ISSUE_BASE` (`keys_v2.rs:68`), `GAP_LIMIT` (`:98`), `MAX_ADDRESS_INDEX` (`:100`). -/
def issueBase : ℕ := 65536
def gapLimit : ℕ := 20
def maxAddress : ℕ := 1048576

section Tree
variable (H : Bytes → Bytes → B32)

/-- `spend_root = Expand(Extract("aspis:v2:keytree:v1", master), "…:spend")`. -/
def spendRoot (m : B32) : B32 := exp H (ext H sKey m) iSpend
/-- `PRK_s = Extract("aspis:v2:keytree:v1", spend_root)` (`prk_spend`). -/
def prkS (r : B32) : B32 := ext H sKey r
/-- `PRK_v = Extract("…:view-salt", spend_root)`. -/
def prkV (r : B32) : B32 := ext H sView r
/-- `view_root = Expand(PRK_v, "…:view")`. -/
def viewRoot (pv : B32) : B32 := exp H pv iView
/-- `PRK_vv = Extract("…:view-salt", view_root)` (`prk_view`). -/
def prkVV (vr : B32) : B32 := ext H sView vr
def xwingSeed (pvv : B32) : B32 := exp H pvv iXwing
def changeKey (pvv : B32) : B32 := exp H pvv iChange
/-- the viewing branch as a function of `PRK_v` alone -/
def viewBranch (pv : B32) : B32 × B32 :=
  (xwingSeed H (prkVV H (viewRoot H pv)), changeKey H (prkVV H (viewRoot H pv)))

/-- seed of `nk_addr(d)` (before `derive_identity_key_24`) -/
def nkSeedAddr (ps : B32) (d : ℕ) : B32 := exp H ps (iNkAddr ++ u32le d)
/-- seed of `nk_chg(salt)` -/
def nkSeedChg (ps : B32) (salt : Bytes) : B32 := exp H ps (iNkChg ++ salt)
def tagKey (ps : B32) : B32 := exp H ps iTag
end Tree

section Resolver
variable (H : Bytes → Bytes → B32) {Key Owner : Type} [DecidableEq Owner]
  (dk : B32 → Key) (own : Key → Owner)

/-- owner key of receiving address `d` (`owner_addr`): `owner(dk(seed_d))`. -/
def ownerAddr (ps : B32) (d : ℕ) : Owner := own (dk (nkSeedAddr H ps d))
/-- owner key of issued address `k` (`owner_issue`): address `ISSUE_BASE + k`. -/
def ownerIssue (ps : B32) (k : ℕ) : Owner := ownerAddr H dk own ps (issueBase + k)

/-- The part of a decrypted opening the resolver reads. -/
structure Opening (Owner : Type) where
  owner : Owner
  salt : Bytes

inductive Ref
  | addr (d : ℕ)
  | issue (k : ℕ)
  | change

/-- Owner table: the first `w` deposit-range owners and the first `wi` issue-range owners
(`OwnerTable.owners`, `.issue`); entry `i` is `ownerAddr i`. -/
structure Table where
  w : ℕ
  wi : ℕ

/-- `KeyTree::resolve` for the tree scheme (`keys_v2.rs:461-481`), including the order of the three
branches: deposit table, issue table, change key. -/
def resolve (ps : B32) (tb : Table) (o : Opening Owner) : Option (Ref × Key) :=
  match (List.range tb.w).find? (fun d => decide (ownerAddr H dk own ps d = o.owner)) with
  | some d => some (Ref.addr d, dk (nkSeedAddr H ps d))
  | none =>
    match (List.range tb.wi).find? (fun k => decide (ownerIssue H dk own ps k = o.owner)) with
    | some k => some (Ref.issue k, dk (nkSeedAddr H ps (issueBase + k)))
    | none =>
      let nk := dk (nkSeedChg H ps o.salt)
      if own nk = o.owner then some (Ref.change, nk) else none

theorem find_addr {ps : B32} {w d : ℕ} {o : Opening Owner}
    (h : (List.range w).find? (fun d => decide (ownerAddr H dk own ps d = o.owner)) = some d) :
    ownerAddr H dk own ps d = o.owner := by
  have := List.find?_some h
  simpa using this

theorem find_issue {ps : B32} {w k : ℕ} {o : Opening Owner}
    (h : (List.range w).find? (fun k => decide (ownerIssue H dk own ps k = o.owner)) = some k) :
    ownerIssue H dk own ps k = o.owner := by
  have := List.find?_some h
  simpa using this

/-- The key `resolve` returns is a spending key for the opening: its owner image is the note's owner key. -/
theorem resolve_sound (ps : B32) (tb : Table) (o : Opening Owner) {r : Ref} {nk : Key}
    (h : resolve H dk own ps tb o = some (r, nk)) : own nk = o.owner := by
  unfold resolve at h
  cases h1 : (List.range tb.w).find? (fun d => decide (ownerAddr H dk own ps d = o.owner)) with
  | some d =>
    rw [h1] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact find_addr H dk own h1
  | none =>
    rw [h1] at h
    cases h2 : (List.range tb.wi).find? (fun k => decide (ownerIssue H dk own ps k = o.owner)) with
    | some k =>
      rw [h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact find_issue H dk own h2
    | none =>
      rw [h2] at h
      dsimp only at h
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact hc

/-- A note paid to a receiving address inside the window resolves, to the first index with that owner key. -/
theorem resolve_address_complete (ps : B32) (tb : Table) (o : Opening Owner) {d : ℕ}
    (hd : d < tb.w) (ho : ownerAddr H dk own ps d = o.owner) :
    ∃ d', d' < tb.w ∧ ownerAddr H dk own ps d' = o.owner ∧
      resolve H dk own ps tb o = some (Ref.addr d', dk (nkSeedAddr H ps d')) := by
  have hs : ((List.range tb.w).find? (fun d => decide (ownerAddr H dk own ps d = o.owner))).isSome := by
    rw [List.find?_isSome]
    exact ⟨d, List.mem_range.mpr hd, by simpa using ho⟩
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨d', List.mem_range.mp (List.mem_of_find?_eq_some hd'), ?_, ?_⟩
  · exact find_addr H dk own hd'
  · simp only [resolve, hd']

/-- A note paid to an issued address inside the issue window resolves (as an issued address, or as an
earlier deposit-range address with the same owner key); the key returned is a spending key for it. -/
theorem resolve_issue_complete (ps : B32) (tb : Table) (o : Opening Owner) {k : ℕ}
    (hk : k < tb.wi) (ho : ownerIssue H dk own ps k = o.owner) :
    ∃ r nk, resolve H dk own ps tb o = some (r, nk) ∧ own nk = o.owner := by
  by_cases hs : ((List.range tb.w).find? (fun d => decide (ownerAddr H dk own ps d = o.owner))).isSome
  · obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨Ref.addr d', dk (nkSeedAddr H ps d'), by simp only [resolve, hd'],
      find_addr H dk own hd'⟩
  · have hn : (List.range tb.w).find? (fun d => decide (ownerAddr H dk own ps d = o.owner)) = none := by
      simpa using hs
    have hs2 : ((List.range tb.wi).find? (fun k => decide (ownerIssue H dk own ps k = o.owner))).isSome := by
      rw [List.find?_isSome]
      exact ⟨k, List.mem_range.mpr hk, by simpa using ho⟩
    obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hs2
    exact ⟨Ref.issue k', dk (nkSeedAddr H ps (issueBase + k')), by simp only [resolve, hn, hk'],
      find_issue H dk own hk'⟩

/-- A change note whose owner key is `owner(nk_chg(salt))` always resolves to a spending key, whatever the
table holds. -/
theorem resolve_change_complete (ps : B32) (tb : Table) (o : Opening Owner)
    (ho : own (dk (nkSeedChg H ps o.salt)) = o.owner) :
    ∃ r nk, resolve H dk own ps tb o = some (r, nk) ∧ own nk = o.owner := by
  by_cases h1 : ((List.range tb.w).find? (fun d => decide (ownerAddr H dk own ps d = o.owner))).isSome
  · obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp h1
    exact ⟨Ref.addr d', dk (nkSeedAddr H ps d'), by simp only [resolve, hd'],
      find_addr H dk own hd'⟩
  · have hn : (List.range tb.w).find? (fun d => decide (ownerAddr H dk own ps d = o.owner)) = none := by
      simpa using h1
    by_cases h2 : ((List.range tb.wi).find? (fun k => decide (ownerIssue H dk own ps k = o.owner))).isSome
    · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp h2
      exact ⟨Ref.issue k', dk (nkSeedAddr H ps (issueBase + k')), by simp only [resolve, hn, hk'],
        find_issue H dk own hk'⟩
    · have hn2 : (List.range tb.wi).find? (fun k => decide (ownerIssue H dk own ps k = o.owner)) = none := by
        simpa using h2
      refine ⟨Ref.change, dk (nkSeedChg H ps o.salt), ?_, ho⟩
      simp only [resolve, hn, hn2, ho, ite_true]

omit [DecidableEq Owner] in
/-- Issued addresses are deposit-range addresses of index at least `ISSUE_BASE`; the table `[0, 2^20)` of
deposit addresses overlaps the issue range, and the two give the same spending key at the overlap. -/
theorem issue_is_address (ps : B32) (k : ℕ) :
    ownerIssue H dk own ps k = ownerAddr H dk own ps (issueBase + k) := rfl

end Resolver

/-! ## The gap-limit window

`OwnerTable::extend_for(d)` makes `d + GAP_LIMIT + 1` deposit-range owners present (capped at `cap`); the
resolver repeats its pass until the table stops growing.  `S` is the set of address indices of the notes of
the scan that resolve to a deposit-range address. -/
section Window

/-- One pass: every note whose index lies in the window extends it. -/
def stepWin (S : Finset ℕ) (cap w : ℕ) : ℕ :=
  max w ((S.filter (fun e => e < w)).sup (fun e => min (e + gapLimit + 1) cap))

theorem le_stepWin (S : Finset ℕ) (cap w : ℕ) : w ≤ stepWin S cap w := le_max_left _ _

theorem stepWin_ge (S : Finset ℕ) (cap w : ℕ) {e : ℕ} (he : e ∈ S) (hw : e < w) :
    min (e + gapLimit + 1) cap ≤ stepWin S cap w := by
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup (f := fun e => min (e + gapLimit + 1) cap) (Finset.mem_filter.mpr ⟨he, hw⟩)

/-- The window after `n` passes, starting from `w0 = high_water + GAP_LIMIT + 1`. -/
def iterWin (S : Finset ℕ) (cap w0 : ℕ) : ℕ → ℕ
  | 0 => w0
  | n + 1 => stepWin S cap (iterWin S cap w0 n)

/-- Gap-limit theorem.  If notes sit at indices `e 0, e 1, …, e k`, all resolvable (in `S`), `e 0` inside the
starting window, and each next index at most `GAP_LIMIT` above the previous one (and below the cap), then
the window after `k` passes contains `e k`: the note is found, however late it appears in the history. -/
theorem chain_found (S : Finset ℕ) (cap w0 : ℕ) (e : ℕ → ℕ) (k : ℕ)
    (hS : ∀ j, j ≤ k → e j ∈ S) (h0 : e 0 < w0)
    (hstep : ∀ j, j < k → e (j + 1) ≤ e j + gapLimit ∧ e (j + 1) < cap) :
    e k < iterWin S cap w0 k := by
  induction k with
  | zero => simpa [iterWin] using h0
  | succ k ih =>
    have ih' := ih (fun j hj => hS j (by omega)) (fun j hj => hstep j (by omega))
    have h1 := stepWin_ge S cap _ (hS k (by omega)) ih'
    have h2 := hstep k (by omega)
    show e (k + 1) < stepWin S cap (iterWin S cap w0 k)
    have : e (k + 1) < min (e k + gapLimit + 1) cap := by
      refine lt_min ?_ h2.2
      have := h2.1
      omega
    omega

/-- A stable window is closed: every note inside it has its whole gap inside it (or the cap is reached). -/
theorem stable_closed (S : Finset ℕ) (cap w : ℕ) (hst : stepWin S cap w = w) {e : ℕ}
    (he : e ∈ S) (hw : e < w) : min (e + gapLimit + 1) cap ≤ w := by
  have := stepWin_ge S cap w he hw
  omega

/-- The window never exceeds the larger of its start and the cap, so the repeated pass terminates. -/
theorem stepWin_le (S : Finset ℕ) (cap w : ℕ) (hw : w ≤ max w cap) :
    stepWin S cap w ≤ max w cap := by
  unfold stepWin
  refine max_le hw ?_
  refine Finset.sup_le fun e _ => ?_
  exact le_trans (min_le_right _ _) (le_max_right _ _)

end Window

/-! ## Domain separation: the HMAC inputs of the tree are pairwise distinct -/
section Labels

theorem u32le_inj {a b : ℕ} (ha : a < 4294967296) (hb : b < 4294967296) (h : u32le a = u32le b) : a = b := by
  simp only [u32le, List.cons.injEq, and_true] at h
  omega

/-- Two lists that differ at an index inside both prefixes cannot have those prefixes in front. -/
theorem append_ne_of_get {a b x y : Bytes} (k : ℕ) (ha : k < a.length) (hb : k < b.length)
    (h : a[k] ≠ b[k]) : a ++ x ≠ b ++ y := by
  intro heq
  have := congrArg (fun l => l[k]?) heq
  simp only [List.getElem?_append_left ha, List.getElem?_append_left hb, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb, Option.some.injEq] at this
  exact h this

theorem sKey_ne_sView : sKey ≠ sView := by decide
theorem iXwing_ne_iChange : iXwing ≠ iChange := by decide

theorem addr_ne_chg (d : ℕ) (s : Bytes) : iNkAddr ++ u32le d ≠ iNkChg ++ s :=
  append_ne_of_get (x := u32le d) (y := s) 23 (by decide) (by decide) (by decide)
theorem addr_ne_tag (d : ℕ) : iNkAddr ++ u32le d ≠ iTag :=
  by simpa using append_ne_of_get (x := u32le d) (y := []) (a := iNkAddr) (b := iTag) 23 (by decide) (by decide) (by decide)
theorem chg_ne_tag (s : Bytes) : iNkChg ++ s ≠ iTag :=
  by simpa using append_ne_of_get (x := s) (y := []) (a := iNkChg) (b := iTag) 23 (by decide) (by decide) (by decide)

end Labels

/-! ## Viewing keys -/
section View
variable (H : Bytes → Bytes → B32) {Key Owner : Type} [DecidableEq Owner]
  (dk : B32 → Key) (own : Key → Owner)

/-- Incoming viewing key contents (`ViewKeys`): X-Wing seed, change-envelope key, the owner keys of the
first `n` deposit addresses and of the first `m` issue addresses. -/
structure Ivk (Owner : Type) where
  xwing : B32
  change : B32
  owners : List Owner
  issue : List Owner

/-- Full viewing key: an incoming viewing key plus the spend-visibility key `tag_key`. -/
structure Fvk (Owner : Type) where
  ivk : Ivk Owner
  tag : B32

/-- Export from a spend root's PRKs: the viewing material is `viewBranch (prkV root)`, the owner lists are
images of seeds derived from `prkS root`, the tag key is a child of `prkS root`. -/
def ivkOf (pv ps : B32) (n m : ℕ) : Ivk Owner :=
  { xwing := (viewBranch H pv).1, change := (viewBranch H pv).2,
    owners := (List.range n).map (ownerAddr H dk own ps),
    issue := (List.range m).map (ownerIssue H dk own ps) }

def fvkOf (pv ps : B32) (n m : ℕ) : Fvk Owner := ⟨ivkOf H dk own pv ps n m, tagKey H ps⟩

end View

#print axioms resolve_sound
#print axioms resolve_address_complete
#print axioms resolve_issue_complete
#print axioms resolve_change_complete
#print axioms issue_is_address
#print axioms chain_found
#print axioms stable_closed
#print axioms u32le_inj
#print axioms addr_ne_chg
#print axioms addr_ne_tag
#print axioms chg_ne_tag

end V2.KeysProof
