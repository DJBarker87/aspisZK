import AspisRR205Ref
import AspisRR201NodeHit

/-! Round 205, item 2 (generic part): the structure of a stage failure.

For a sample `s` of the tree cells (`PartialTree.Samples a inst T`) at an installed table with no
entry at a node address, and the cache `cacheWrites vlog inst` of a view log `vlog`:

* `mem_log_keys`: every entry of the tree log is at a leaf address `a p`, `p` a leaf of `T`, or at
  a node address of `nodeInputsP`.
* `log_installed_value`: an entry at an installed address carries the installed value (so the
  value-mismatch branch of round 201's `not_fresh_cases` does not occur).
* `cacheWrites_key`: a key of the cache that the installed table does not have is a key of the
  log.
* `not_fresh_decomp`: if the tree log is not `PartialFresh` at that cache, then one of three
  things holds: a node address of the tree is a key of `vlog`; a non-installed leaf address of
  the tree is a key of `vlog`; or an address occurs twice in the tree log (alias).
No program, table, tree or sample is restricted beyond `noParents`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round205
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round201 AspisRR.Round204
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

theorem mem_log_keys (a : Nat → Bytes) (t : Table Bytes State) :
    ∀ (T : Round176.HashTree) (s : PartialTree.Samples a t T) (e : Bytes × State),
      e ∈ PartialTree.log a t T s →
        (∃ p ∈ T.leaves, e.1 = a p) ∨ e.1 ∈ nodeInputsP a t T s
  | .leaf i, s, e, h => by
      left
      simp only [PartialTree.log, List.mem_singleton] at h
      exact ⟨i, by simp [Round176.HashTree.leaves], by rw [h]⟩
  | .node l r, s, e, h => by
      simp only [PartialTree.log, List.mem_append, List.mem_singleton] at h
      simp only [nodeInputsP, List.mem_append, List.mem_singleton, Round176.HashTree.leaves]
      rcases h with (h | h) | h
      · rcases mem_log_keys a t l s.1 e h with ⟨p, hp, ep⟩ | hn
        · exact Or.inl ⟨p, Or.inl hp, ep⟩
        · exact Or.inr (Or.inl (Or.inl hn))
      · rcases mem_log_keys a t r s.2.1 e h with ⟨p, hp, ep⟩ | hn
        · exact Or.inl ⟨p, Or.inr hp, ep⟩
        · exact Or.inr (Or.inl (Or.inr hn))
      · exact Or.inr (Or.inr (by rw [h]))

theorem answer_some (v : Option State) (s : PartialTree.Cell v) (w : State) (h : v = some w) :
    PartialTree.answer v s = w := by
  subst h
  rfl

theorem log_installed_value (a : Nat → Bytes) (t : Table Bytes State)
    (noParents : ∀ l r, t (Fixed.nodeAddress l r) = none) :
    ∀ (T : Round176.HashTree) (s : PartialTree.Samples a t T) (e : Bytes × State),
      e ∈ PartialTree.log a t T s → ∀ w, t e.1 = some w → e.2 = w
  | .leaf i, s, e, h, w, hw => by
      simp only [PartialTree.log, List.mem_singleton] at h
      subst h
      exact answer_some (t (a i)) s w hw
  | .node l r, s, e, h, w, hw => by
      simp only [PartialTree.log, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact log_installed_value a t noParents l s.1 e h w hw
      · exact log_installed_value a t noParents r s.2.1 e h w hw
      · subst h
        simp only [noParents] at hw
        exact absurd hw (by simp)

theorem cacheWrites_key (L : List (Bytes × State)) (t : Table Bytes State) (x : Bytes)
    (hx : t x = none) (hc : Round167.cacheWrites L t x ≠ none) : x ∈ L.map Prod.fst := by
  induction L generalizing t with
  | nil => exact absurd hx hc
  | cons e L ih =>
    unfold Round167.cacheWrites at hc
    simp only [List.foldl_cons] at hc
    by_cases hxe : x = e.1
    · simp [hxe]
    · have hx' : put t e.1 e.2 x = none := by simp only [put, if_neg hxe]; exact hx
      have := ih (put t e.1 e.2) hx' hc
      simp only [List.map_cons, List.mem_cons]
      exact Or.inr this

theorem not_fresh_decomp (a : Nat → Bytes) (inst : Table Bytes State)
    (noParents : ∀ l r, inst (Fixed.nodeAddress l r) = none)
    (T : Round176.HashTree) (vlog : List (Bytes × State)) (s : PartialTree.Samples a inst T)
    (h : ¬ PartialFresh inst (Round167.cacheWrites vlog inst) (PartialTree.log a inst T s)) :
    (∃ x ∈ vlog.map Prod.fst, x ∈ nodeInputsP a inst T s) ∨
    (∃ x ∈ vlog.map Prod.fst, ∃ p ∈ T.leaves, inst (a p) = none ∧ x = a p) ∨
    (∃ (L1 : List (Bytes × State)) (e : Bytes × State) (L2 : List (Bytes × State)),
      PartialTree.log a inst T s = L1 ++ e :: L2 ∧ e.1 ∈ L1.map Prod.fst) := by
  obtain ⟨L1, e, L2, hL, hc⟩ := not_fresh_cases inst _ _ h
  have he : e ∈ PartialTree.log a inst T s := by rw [hL]; simp
  rcases hc with ⟨w, hw, hne⟩ | ⟨hn, hc⟩
  · exact absurd (log_installed_value a inst noParents T s e he w hw) hne
  · rcases hc with hc | hc
    · have hk := cacheWrites_key vlog inst e.1 hn hc
      rcases mem_log_keys a inst T s e he with ⟨p, hp, ep⟩ | hnode
      · exact Or.inr (Or.inl ⟨e.1, hk, p, hp, by rw [← ep]; exact hn, ep⟩)
      · exact Or.inl ⟨e.1, hk, hnode⟩
    · exact Or.inr (Or.inr ⟨L1, e, L2, hL, hc⟩)

#print axioms mem_log_keys
#print axioms log_installed_value
#print axioms cacheWrites_key
#print axioms not_fresh_decomp
end AspisRR.Round205
end
