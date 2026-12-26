import Priv.P8.Pin

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical

abbrev PairLt := {c : Fin 8 × Fin 8 // c.1 < c.2}
abbrev Bad (a : ℕ) := (Fin 2 × PairLt) ⊕ (Slot × Fin a)

def atAttempt (x : Tape) (j : Fin 2) (i : Fin 8) := x (order (i,⟨j.val,by omega⟩))

variable {a : ℕ} (h : History Bytes radix a)

def hit (e : Bad a) (x : Tape) :=
  match e with
  | .inl (j,c) => atAttempt x j c.val.1 = atAttempt x j c.val.2
  | .inr (i,k) => x (source i) = digest (h.prior k) (positionInKey i.2)

theorem small (e : Bad a) :
    avg (uniformOfFintype Tape) (fun x => if hit h e x then 1 else 0) ≤ 1 / (radix : ℝ) := by
  rcases e with ⟨j,c⟩|⟨i,k⟩
  · let l : Fin 10 := ⟨j.val,by omega⟩
    apply guess (order (c.val.1,l)) (fun x => x (order (c.val.2,l))) _ _ (fun _ ht => ht)
    exact fun _ _ eq => eq _ (fun g => c.property.ne
      (congrArg Prod.fst (order.injective g.symm)))
  · exact guess (source i) (fun _ => digest (h.prior k) (positionInKey i.2))
      (fun _ _ _ => rfl) _ (fun _ ht => ht)

variable (p : Public) (d : Digest) (x : Tape)

theorem retryKey (i : Fin 8) (k : Bytes) (r : request p d x (i,0) = some k) :
    k.getLast? = some i.val.toUInt8 := by
  simp only [request,Fin.val_zero] at r
  split at r
  · contradiction
  obtain rfl := Option.some.inj r
  simp

theorem uniqueRequest (good : ∀ j, Function.Injective (atAttempt x j))
    (i j : Slot) (k : Bytes) (hi : request p d x i = some k)
    (hj : request p d x j = some k) : i = j := by
  obtain ⟨i,b⟩ := i
  obtain ⟨j,c⟩ := j
  have e : b = c := sameKind p d x _ _ k hi hj
  subst c
  by_cases hz : b = 0
  · subst b
    have eq := Option.some.inj ((retryKey p d x i k hi).symm.trans (retryKey p d x j k hj))
    have inj : ∀ u v : Fin 8, u.val.toUInt8 = v.val.toUInt8 → u = v := by decide
    rw [inj i j eq]
  have same := (protects p d x _ k hi).symm.trans (protects p d x (j,b) k hj)
  simp only [source,hz,if_false] at same
  split at same
  · rw [good 0 same]
  · rw [good 1 same]

include h in
theorem fresh (good : ∀ e, ¬hit h e x) : Fresh h (program p d) x := by
  have inj (j) : Function.Injective (atAttempt x j) := by
    intro u v eq
    rcases lt_trichotomy u v with l|l|l
    · exact False.elim (good (.inl (j,⟨(u,v),l⟩)) eq)
    · exact l
    · exact False.elim (good (.inl (j,⟨(v,u),l⟩)) eq.symm)
  constructor
  · intro i j k hi hj
    exact order.symm.injective (uniqueRequest p d x inj _ _ k hi hj)
  · intro i j hi
    exact good (.inr (order.symm i,j)) (protects p d x _ _ hi).symm

/-- Every observation of the resulting tape has the independent law
up to two sets of 28 pairs and the prior cache hits. The observer can
inspect all salts, error flags and intermediate words together. -/
theorem cached {V : Type} (k : Tape → PMF V) :
    Close (experiment (fun w : Tape => k (derive p h w).1))
      (experiment k) ((56 + 80 * ((a : ℝ)+1)) / radix) := by
  let z := prefetch h (List.ofFn p.bytes)
  have hc : Fintype.card (Bad (a+1)) = 56 + 80*(a+1) := by
    have pairs : Fintype.card PairLt = 28 := by decide
    simp only [Bad,Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pairs]
  have ht := sites (uniformOfFintype Tape) (fun w => k (derive p h w).1) k
    (hit z.2) (fun w good => congrArg k (replay z.2 (program p z.1) w
      (fresh z.2 p z.1 w good)).1) (small z.2)
  rw [hc] at ht
  push_cast at ht
  exact ht

#print axioms small
#print axioms uniqueRequest
#print axioms fresh
#print axioms cached
end V2.ZK.Hybrid.Lazy.Forest.Derivation
