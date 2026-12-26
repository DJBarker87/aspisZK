import Intercept
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO V2.Sound.RO.Exchange
noncomputable section

def fromDigest (d : Digest) : Block :=
  Array.from ((octets d).map fun b => U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega))
    (by simp [octets])

theorem fromDigest_value (d : Digest) : value (fromDigest d) = d := by
  have hd : bytes (fromDigest d).val = octets d := by
    unfold fromDigest bytes
    rw [Array.from_val,List.map_map]
    suffices byte ∘ (fun b : UInt8 => U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega)) = id by rw [this,List.map_id]
    funext b
    apply UInt8.toNat_inj.mp
    rw [Function.comp_apply,byte_val]
    simp
  apply (finFunctionFinEquiv (m := 256) (n := 32)).symm.injective
  rw [value,hd,digest,Equiv.symm_apply_apply]
  funext i
  apply Fin.ext
  simp only [octets,Nat.zero_add,List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]
  exact Nat.mod_eq_of_lt (Fin.isLt _)

/-- Use the most recent answer at every key, extending unasked keys by zero. -/
def completion (log : Trace) (k : Bytes) : Block :=
  fromDigest ((log.lookup k).getD 0)

theorem completion_consistent (log : Trace) : Consistent (completion log) log := by
  intro k d h
  rw [completion,fromDigest_value,h]
  rfl

theorem preserve_lookup (u : User) (n : ℕ) (base : Trace) (w : Words n)
    (k : Bytes) (d : Digest) (seen : base.lookup k = some d) :
    (byteRun u n base w).lookup k = some d := by
  induction n generalizing base with
  | zero => exact seen
  | succ n ih =>
    rw [byteRun]
    apply ih
    by_cases eq : k = u n base
    · subst k
      simp [seen]
    · simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using seen

theorem recorded_length (u : User) (n : ℕ) (base : Trace) (w : Words n) :
    (byteRun u n base w).drop n = base := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [byteRun,← List.drop_drop,ih]
    rfl

variable {α : Type} {H : Bytes → Block} {p : Plan α} {ks : List Bytes} {r : Result α}

def Sees (p : Plan α) (H : Bytes → Block) (ks : List Bytes) (r : Result α) :=
  ∃ n, ∀ m ≥ n, (p.view m).read H = some (ks,r)

theorem Sees.next (seen : Sees p H ks r) (base : Trace) (pre post : List Bytes)
    (k : Bytes) (n : ℕ) (eq : ks = pre ++ k::post) :
    onlineUser p base.length n (history H pre ++ base) = k := by
  obtain ⟨m,h⟩ := seen
  apply settled_eq m
  intro j hj
  have step := h j hj
  rw [eq] at step
  simpa [history,← List.map_reverse,event,Function.comp_def] using
    next_key (p.view j) H pre post k _ step

theorem Sees.prefix (seen : Sees p H ks r) (base : Trace) (pre rest : List Bytes)
    (eq : ks = pre ++ rest) (n : ℕ) (w : Words n)
    (known : Consistent H (byteRun (onlineUser p base.length) n (history H pre ++ base) w)) :
    (byteRun (onlineUser p base.length) n (history H pre ++ base) w).drop (n-rest.length) =
      history H (pre ++ rest.take n) ++ base := by
  induction n generalizing pre rest with
  | zero => simp [byteRun]
  | succ n ih =>
    cases rest with
    | nil => simp [recorded_length]
    | cons k rest =>
      have issued := seen.next base pre rest k n eq
      rw [byteRun,issued] at known ⊢
      let l := history H pre ++ base
      let a := (l.lookup k).getD (w 0)
      have ans : a = value (H k) := known k a
        (preserve_lookup _ _ ((k,a)::l) _ k a (by simp))
      have grow : history H (pre ++ [k]) ++ base = (k,a)::l := by
        rw [ans]
        simp [history,l,event]
      change Consistent H (byteRun _ _ ((k,a)::l) _) at known
      rw [← grow] at known
      have tail := ih (pre ++ [k]) rest (by simpa using eq) (Fin.tail w) known
      rw [grow] at tail
      simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub,List.take_succ_cons,
        List.append_assoc,List.singleton_append] using tail

#print axioms fromDigest_value
#print axioms completion_consistent
#print axioms preserve_lookup
#print axioms recorded_length
#print axioms Sees.next
#print axioms Sees.prefix
end
end V2.Refine
