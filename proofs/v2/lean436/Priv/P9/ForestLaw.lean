import Priv.P9.Forest

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical

def guardAt : Call → Fin m
  | .inl i => old (source (order.symm i))
  | .inr (.inl j) => old (order (j.1,1))
  | .inr (.inr j) => wire (pin j)

def project (k : Bytes) : Call → Digest
  | .inl i => digest k (positionInKey (order.symm i).2)
  | .inr (.inl _) => digest k (domain.length+32)
  | .inr (.inr _) => field k

variable (p : Public) (d : Digest) (b : Payload)
theorem recovered (x : Words) (i : Call) (k : Bytes) (e : read p d b x i = some k) :
    x (guardAt i) = project k i := by
  rcases i with i|j|j
  · exact (protects p d (x ∘ old) _ _ e).symm
  · obtain rfl := Option.some.inj e
    exact (recoverExtra p d (x ∘ old) j).symm
  · obtain rfl := Option.some.inj e
    exact (Forest.protects (x ∘ wire) b j).symm

variable {a : ℕ} (h : History Bytes radix a)
abbrev BadKey (a : ℕ) := Fin m × (Fin m ⊕ Fin a)

def clash (i : BadKey a) (x : Words) :=
  match i.2 with
  | .inl j => i.1 ≠ j ∧ x i.1 = x j
  | .inr j => x (guardAt (clock.symm i.1)) = project (h.prior j) (clock.symm i.1)

theorem rareKey (i : BadKey a) :
    avg (uniformOfFintype Words) (fun x => if clash h i x then 1 else 0) ≤ 1 / (radix : ℝ) := by
  rcases i with ⟨i,j|j⟩
  · by_cases e : i = j
    · exact guess i (fun _ => 0) (fun _ _ _ => rfl) _ (fun _ ht => False.elim (ht.1 e))
    exact guess i (fun x => x j) (fun _ _ he => he j (Ne.symm e)) _ (fun _ ht => ht.2)
  · exact guess (guardAt (clock.symm i)) (fun _ => project (h.prior j) (clock.symm i))
      (fun _ _ _ => rfl) _ (fun _ ht => ht)

include h in
theorem freshRead (x : Words) (good : ∀ i, ¬clash h i x) : Fresh h (circuit p d b) x := by
  have hx : Function.Injective x := fun i j eq =>
    by_contra fun ne => good (i,.inl j) ⟨ne,eq⟩
  constructor
  · intro i j k hi hj
    exact clock.symm.injective (distinct p d b x hx (hi.trans hj.symm))
  · intro i j hi
    exact good (i,.inr j) (recovered p d b x _ _ hi)

def compute (w : Words) :=
  let z := prefetch h (List.ofFn p.bytes)
  run z.2 (circuit p z.1 b) w m

theorem coupledWords {V : Type} (k : Words → PMF V) :
    Close (experiment (fun w : Words => k (compute p b h w).1)) (experiment k)
      ((m : ℝ) * (m + ((a : ℝ)+1)) / radix) := by
  let z := prefetch h (List.ofFn p.bytes)
  have size : Fintype.card (BadKey (a+1)) = m * (m + (a+1)) := by
    simp only [BadKey,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have r := sites (uniformOfFintype Words) (fun w => k (compute p b h w).1) k
    (clash z.2) (fun w good => congrArg k (replay z.2 (circuit p z.1 b) w
      (freshRead p z.1 b z.2 w good)).1) (rareKey z.2)
  rw [size] at r
  push_cast at r
  exact r

#print axioms recovered
#print axioms rareKey
#print axioms freshRead
#print axioms coupledWords
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
