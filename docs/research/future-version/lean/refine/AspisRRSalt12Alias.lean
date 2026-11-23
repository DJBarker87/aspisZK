import AspisRRSalt11Node
import AspisRR206AliasL

/-! RR-SALT round 12, item 1 (part b): the in-tree alias of one stage at every node tag.

Round 206 bounds, for node tag `0x12`, the mass of "an address occurs twice in the tree log" by the
mass of `Bad` (two vertex values coincide, or a vertex value equals an installed leaf value),
under three structural premises on the leaf addresses `a` (distinct leaves, injective on the
leaves, no leaf address of 65 bytes). Here the same link is proved for the log `logT τ` of any node
tag `τ`, with a weaker third premise that needs no length fact:

* `StructOK τ T a`: `a` is injective on the leaves of `T`, and no leaf address is a node address
  `nodeAddrT τ l r` (at any tag, so a leaf tag equal to the node tag is covered).
* `mem_log_keysT`, `keys_casesT`, `dup_vallT`, `alias_badT`: round 205's `mem_log_keys` and
  round 206's `keys_cases`, `dup_vall`, `alias_bad` for `logT τ` and `StructOK`.
* `alias_stage_mass`: for the perfect tree `TT3` with nothing installed and `StructOK τ TT3 a`, the
  mass of the alias event `ALe` over the independent tree cells is at most
  `PalT / 2^256`, `PalT = 524287 * 524286 / 2` (the pairs of the 524287 vertices; every vertex
  carries a fresh cell). No term depends on `a`, on the tag or on the cache.
* `alias_stage_mass_free`: for every `a` (no premise) the mass is at most the indicator that
  `StructOK` fails plus the same term. This is the corrected form: when `a` is not injective on
  the leaves the alias occurs with mass 1, whatever the cells, so a bound without the premise
  must carry the indicator. In `genR3` that indicator is an event of the salts, not of the tree
  cells.
* `not_fresh_decompT`: with nothing installed, a tree log that is not `PartialFresh` at the cache of
  a log `vlog` has a node address of the tree that is a key of `vlog`, or a leaf address that is a
  key of `vlog`, or an alias.
No program, table or adversary is restricted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt12
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The alias event: an address occurs twice in the tree log. -/
def ALe (τ : Fin 256) (a : Nat → Bytes) (t : Table Bytes State) (T : Round176.HashTree)
    (s : PartialTree.Samples a t T) : Prop :=
  ∃ (L1 : List (Bytes × State)) (e : Bytes × State) (L2 : List (Bytes × State)),
    logT τ a t T s = L1 ++ e :: L2 ∧ e.1 ∈ L1.map Prod.fst

/-- The structural condition on the leaf addresses of a tree. -/
def StructOK (τ : Fin 256) (T : Round176.HashTree) (a : Nat → Bytes) : Prop :=
  (∀ p ∈ T.leaves, ∀ q ∈ T.leaves, a p = a q → p = q) ∧
  (∀ p ∈ T.leaves, ∀ l r : State, a p ≠ nodeAddrT τ l r)

theorem mem_log_keysT (τ : Fin 256) (a : Nat → Bytes) (t : Table Bytes State) :
    ∀ (T : Round176.HashTree) (s : PartialTree.Samples a t T) (e : Bytes × State),
      e ∈ logT τ a t T s →
        (∃ p ∈ T.leaves, e.1 = a p) ∨ e.1 ∈ nodeInputsPT τ a t T s
  | .leaf i, s, e, h => by
      left
      simp only [logT, List.mem_singleton] at h
      exact ⟨i, by simp [Round176.HashTree.leaves], by rw [h]⟩
  | .node l r, s, e, h => by
      simp only [logT, List.mem_append, List.mem_singleton] at h
      simp only [nodeInputsPT, List.mem_append, List.mem_singleton, Round176.HashTree.leaves]
      rcases h with (h | h) | h
      · rcases mem_log_keysT τ a t l s.1 e h with ⟨p, hp, ep⟩ | hn
        · exact Or.inl ⟨p, Or.inl hp, ep⟩
        · exact Or.inr (Or.inl (Or.inl hn))
      · rcases mem_log_keysT τ a t r s.2.1 e h with ⟨p, hp, ep⟩ | hn
        · exact Or.inl ⟨p, Or.inr hp, ep⟩
        · exact Or.inr (Or.inl (Or.inr hn))
      · exact Or.inr (Or.inr (by rw [h]))

section Link
variable (τ : Fin 256) (a : Nat → Bytes) (st : Table Bytes State)

theorem keys_casesT : ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a st tree) (x : Bytes),
    x ∈ (logT τ a st tree s).map Prod.fst →
      (∃ p ∈ tree.leaves, x = a p) ∨
      (∃ vl vr : State, x = nodeAddrT τ vl vr ∧ vr ∈ vinit a st tree s)
  | .leaf i, s, x, hx => by
    simp only [logT, List.map_cons, List.map_nil, List.mem_singleton] at hx
    exact Or.inl ⟨i, by simp [Round176.HashTree.leaves], hx⟩
  | .node l r, s, x, hx => by
    simp only [logT, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · rcases keys_casesT l s.1 x hx with ⟨p, hp, e⟩ | ⟨vl, vr, e, hv⟩
      · exact Or.inl ⟨p, by simp only [Round176.HashTree.leaves]; exact List.mem_append_left _ hp, e⟩
      · exact Or.inr ⟨vl, vr, e, List.mem_append_left _ (vinit_sub a st l s.1 vr hv)⟩
    · rcases keys_casesT r s.2.1 x hx with ⟨p, hp, e⟩ | ⟨vl, vr, e, hv⟩
      · exact Or.inl ⟨p, by simp only [Round176.HashTree.leaves]; exact List.mem_append_right _ hp, e⟩
      · exact Or.inr ⟨vl, vr, e, List.mem_append_right _ (vinit_sub a st r s.2.1 vr hv)⟩
    · exact Or.inr ⟨_, _, hx, List.mem_append_right _ (root_mem a st r s.2.1)⟩

theorem nodeAddrT_snd_inj (l r l' r' : State)
    (h : nodeAddrT τ l r = nodeAddrT τ l' r') : r = r' := (nodeAddrT_inj τ l r l' r' h).2

theorem dup_vallT : ∀ (tree : Round176.HashTree),
    tree.leaves.Nodup → (∀ p ∈ tree.leaves, ∀ q ∈ tree.leaves, a p = a q → p = q) →
    (∀ p ∈ tree.leaves, ∀ l r : State, a p ≠ nodeAddrT τ l r) →
    ∀ s : PartialTree.Samples a st tree,
      ¬ ((logT τ a st tree s).map Prod.fst).Nodup → ¬ (vall a st tree s).Nodup
  | .leaf i, _, _, _, s, hd => by
    exfalso
    apply hd
    simp [logT]
  | .node l r, hnd, hinj, hnode, s, hd => by
    intro hv
    apply hd
    have hl : l.leaves.Nodup := (List.nodup_append.mp hnd).1
    have hr : r.leaves.Nodup := (List.nodup_append.mp hnd).2.1
    have hlr : ∀ p ∈ l.leaves, ∀ q ∈ r.leaves, p ≠ q := (List.nodup_append.mp hnd).2.2
    have hinjl : ∀ p ∈ l.leaves, ∀ q ∈ l.leaves, a p = a q → p = q :=
      fun p hp q hq => hinj p (List.mem_append_left _ hp) q (List.mem_append_left _ hq)
    have hinjr : ∀ p ∈ r.leaves, ∀ q ∈ r.leaves, a p = a q → p = q :=
      fun p hp q hq => hinj p (List.mem_append_right _ hp) q (List.mem_append_right _ hq)
    have hnl : ∀ p ∈ l.leaves, ∀ l' r' : State, a p ≠ nodeAddrT τ l' r' :=
      fun p hp => hnode p (List.mem_append_left _ hp)
    have hnr : ∀ p ∈ r.leaves, ∀ l' r' : State, a p ≠ nodeAddrT τ l' r' :=
      fun p hp => hnode p (List.mem_append_right _ hp)
    have hv' : (vall a st l s.1 ++ vall a st r s.2.1 ++ [s.2.2]).Nodup := hv
    obtain ⟨hv1, -, -⟩ := List.nodup_append.mp hv'
    obtain ⟨hvl, hvr, hvlr⟩ := List.nodup_append.mp hv1
    have nl : ((logT τ a st l s.1).map Prod.fst).Nodup := by
      by_contra h
      exact (dup_vallT l hl hinjl hnl s.1 h) hvl
    have nr : ((logT τ a st r s.2.1).map Prod.fst).Nodup := by
      by_contra h
      exact (dup_vallT r hr hinjr hnr s.2.1 h) hvr
    have root_not_init : PartialTree.root a st r s.2.1 ∉ vinit a st r s.2.1 := by
      intro hin
      have := hvr
      rw [vall_eq] at this
      exact (List.nodup_append.mp this).2.2 _ hin _ (List.mem_singleton_self _) rfl
    have disj : ∀ x ∈ (logT τ a st l s.1).map Prod.fst,
        ∀ y ∈ (logT τ a st r s.2.1).map Prod.fst, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      rcases keys_casesT τ a st l s.1 x hx with ⟨p, hp, e⟩ | ⟨vl, vr, e, hv1'⟩
      · rcases keys_casesT τ a st r s.2.1 x hy with ⟨q, hq, e'⟩ | ⟨vl', vr', e', hv2'⟩
        · exact hlr p hp q hq (hinj p (List.mem_append_left _ hp) q (List.mem_append_right _ hq)
            (e.symm.trans e'))
        · exact hnl p hp vl' vr' (e.symm.trans e')
      · rcases keys_casesT τ a st r s.2.1 x hy with ⟨q, hq, e'⟩ | ⟨vl', vr', e', hv2'⟩
        · exact hnr q hq vl vr (e'.symm.trans e)
        · have := nodeAddrT_snd_inj τ _ _ _ _ (e.symm.trans e')
          exact hvlr _ (vinit_sub a st l s.1 vr hv1') _ (vinit_sub a st r s.2.1 vr' hv2') this
    have top : nodeAddrT τ (PartialTree.root a st l s.1) (PartialTree.root a st r s.2.1) ∉
        (logT τ a st l s.1).map Prod.fst ++ (logT τ a st r s.2.1).map Prod.fst := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases keys_casesT τ a st l s.1 _ hm with ⟨p, hp, e⟩ | ⟨vl, vr, e, hv1'⟩
        · exact hnl p hp _ _ e.symm
        · have := nodeAddrT_snd_inj τ _ _ _ _ e
          exact hvlr _ (vinit_sub a st l s.1 vr hv1') _ (root_mem a st r s.2.1) (by rw [this])
      · rcases keys_casesT τ a st r s.2.1 _ hm with ⟨q, hq, e⟩ | ⟨vl, vr, e, hv2'⟩
        · exact hnr q hq _ _ e.symm
        · have := nodeAddrT_snd_inj τ _ _ _ _ e
          exact root_not_init (by rw [this]; exact hv2')
    simp only [logT, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨nl, nr, disj⟩, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy
    subst hy
    exact top (by rw [← hxy]; exact List.mem_append.mpr (by simpa using hx))

theorem ale_not_nodupT (tree : Round176.HashTree) (s : PartialTree.Samples a st tree)
    (h : ALe τ a st tree s) : ¬ ((logT τ a st tree s).map Prod.fst).Nodup := by
  obtain ⟨L1, e, L2, hL, hm⟩ := h
  intro hnd
  rw [hL] at hnd
  simp only [List.map_append, List.map_cons] at hnd
  exact (List.nodup_append.mp hnd).2.2 e.1 hm e.1 List.mem_cons_self rfl

/-- An address occurring twice in the tree log forces a repeated installed leaf value, a repeated
non-installed vertex value, or a non-installed vertex value equal to an installed one. -/
theorem alias_badT (tree : Round176.HashTree) (hnd : tree.leaves.Nodup)
    (hinj : ∀ p ∈ tree.leaves, ∀ q ∈ tree.leaves, a p = a q → p = q)
    (hnode : ∀ p ∈ tree.leaves, ∀ l r : State, a p ≠ nodeAddrT τ l r)
    (s : PartialTree.Samples a st tree) (h : ALe τ a st tree s) :
    ¬ (vi a st tree).Nodup ∨ Bad a st tree s := by
  have h1 := dup_vallT τ a st tree hnd hinj hnode s (ale_not_nodupT τ a st tree s h)
  rw [(vall_perm a st tree s).nodup_iff] at h1
  by_contra hc
  push_neg at hc
  obtain ⟨hvi, hb⟩ := hc
  unfold Bad at hb
  push_neg at hb
  obtain ⟨hvn, hdisj⟩ := hb
  exact h1 (List.nodup_append.mpr ⟨hvn, hvi, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩)

end Link

/-! ### The perfect tree with nothing installed -/

theorem perfect_leaves_length (n i : Nat) : (Round176.HashTree.perfect n i).leaves.length = 2 ^ n := by
  induction n generalizing i with
  | zero => simp [Round176.HashTree.perfect, Round176.HashTree.leaves]
  | succ n ih =>
    simp only [Round176.HashTree.perfect, Round176.HashTree.leaves, List.length_append, ih]
    rw [pow_succ]
    omega

theorem TT3_leaves_length : TT3.leaves.length = 262144 := by
  have := perfect_leaves_length 18 0
  unfold TT3
  norm_num at this ⊢
  omega

theorem TT3_leaves_nodup : TT3.leaves.Nodup := Round176.HashTree.perfect_leaves_nodup 18 0

/-- The pairs of the `524287` vertices of the tree, each vertex carrying a fresh cell. -/
def PalT : ℚ := (524287 : ℚ) * ((524287 : ℚ) - 1) / 2

theorem emptyT_vi (a : Nat → Bytes) : ∀ T : Round176.HashTree, vi a emptyT T = []
  | .leaf i => by simp [vi, leafI, emptyT]
  | .node l r => by simp [vi, emptyT_vi a l, emptyT_vi a r]

theorem emptyT_fc (a : Nat → Bytes) : fc a emptyT TT3 = 524287 := by
  rw [fc_eq]
  have h : TT3.leaves.filter (fun p => (emptyT (a p)).isNone) = TT3.leaves := by
    apply List.filter_eq_self.mpr
    intro p _
    simp [emptyT]
  rw [h, TT3_leaves_length, TT3_internal]

theorem emptyT_ic (a : Nat → Bytes) : ic a emptyT TT3 = 0 := by
  rw [ic_eq]
  have h : TT3.leaves.filter (fun p => (emptyT (a p)).isSome) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p _
    simp [emptyT]
  rw [h]
  rfl

/-- The in-tree alias of one stage: for leaf addresses with `StructOK`, the mass over the
independent cells of the perfect tree that an address occurs twice in its log is at most
`PalT / 2^256`, at every node tag. -/
theorem alias_stage_mass (τ : Fin 256) (a : Nat → Bytes) (hS : StructOK τ TT3 a) :
    mean (fun s : PartialTree.Samples a emptyT TT3 => if ALe τ a emptyT TT3 s then (1 : ℚ) else 0) ≤
      PalT / (2 : ℚ)^256 := by
  have hb := bad_mass a emptyT TT3
  rw [emptyT_fc, emptyT_ic] at hb
  have hle : mean (fun s : PartialTree.Samples a emptyT TT3 =>
      if ALe τ a emptyT TT3 s then (1 : ℚ) else 0) ≤
      mean (fun s : PartialTree.Samples a emptyT TT3 => if Bad a emptyT TT3 s then (1 : ℚ) else 0) := by
    apply AspisRR.LazyContext.mean_mono
    intro s
    by_cases h : ALe τ a emptyT TT3 s
    · rw [if_pos h]
      have := alias_badT τ a emptyT TT3 TT3_leaves_nodup hS.1 hS.2 s h
      rw [emptyT_vi a TT3] at this
      rcases this with h1 | h1
      · exact absurd List.nodup_nil h1
      · rw [if_pos h1]
    · rw [if_neg h]
      split <;> norm_num
  refine le_trans hle (le_trans hb (le_of_eq ?_))
  unfold PalT
  push_cast
  ring

/-- Without any premise on `a`: the indicator that `StructOK` fails (the alias then occurs with
mass 1 whatever the cells) plus the same term. -/
theorem alias_stage_mass_free (τ : Fin 256) (a : Nat → Bytes) :
    mean (fun s : PartialTree.Samples a emptyT TT3 => if ALe τ a emptyT TT3 s then (1 : ℚ) else 0) ≤
      (if StructOK τ TT3 a then (0 : ℚ) else 1) + PalT / (2 : ℚ)^256 := by
  by_cases hS : StructOK τ TT3 a
  · rw [if_pos hS]
    have := alias_stage_mass τ a hS
    linarith
  · rw [if_neg hS]
    have h1 : mean (fun s : PartialTree.Samples a emptyT TT3 =>
        if ALe τ a emptyT TT3 s then (1 : ℚ) else 0) ≤ mean (fun _ : PartialTree.Samples a emptyT TT3 => (1 : ℚ)) := by
      apply AspisRR.LazyContext.mean_mono
      intro s
      split <;> norm_num
    rw [mean_const] at h1
    have : (0 : ℚ) ≤ PalT / (2 : ℚ)^256 := by unfold PalT; norm_num
    linarith

/-! ### The structure of a failed freshness check -/

theorem not_fresh_decompT (τ : Fin 256) (T : Round176.HashTree) (a : Nat → Bytes)
    (vlog : List (Bytes × State)) (s : PartialTree.Samples a emptyT T)
    (h : ¬ PartialFresh emptyT (Round167.cacheWrites vlog emptyT) (logT τ a emptyT T s)) :
    (∃ x ∈ vlog.map Prod.fst, x ∈ nodeInputsPT τ a emptyT T s) ∨
    (∃ x ∈ vlog.map Prod.fst, ∃ p ∈ T.leaves, x = a p) ∨ ALe τ a emptyT T s := by
  obtain ⟨L1, e, L2, hL, hc⟩ := not_fresh_cases emptyT _ _ h
  have he : e ∈ logT τ a emptyT T s := by rw [hL]; simp
  rcases hc with ⟨w, hw, _⟩ | ⟨hn, hc⟩
  · simp [emptyT] at hw
  · rcases hc with hc | hc
    · have hk := cacheWrites_key vlog emptyT e.1 hn hc
      rcases mem_log_keysT τ a emptyT T s e he with ⟨p, hp, ep⟩ | hnode
      · exact Or.inr (Or.inl ⟨e.1, hk, p, hp, ep⟩)
      · exact Or.inl ⟨e.1, hk, hnode⟩
    · exact Or.inr (Or.inr ⟨L1, e, L2, hL, hc⟩)

#print axioms mem_log_keysT
#print axioms keys_casesT
#print axioms dup_vallT
#print axioms alias_badT
#print axioms TT3_leaves_length
#print axioms emptyT_fc
#print axioms alias_stage_mass
#print axioms alias_stage_mass_free
#print axioms not_fresh_decompT
end AspisRR.RoundSalt12
end
