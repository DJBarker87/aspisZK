import Sound.Opening
open Finset Polynomial
open scoped Classical
noncomputable section
namespace V2.Sound

instance : Fintype Test := ⟨tests, all_tests⟩

structure Stage where
  coins : Type
  [finite : Fintype coins]
  [inhabitedCoins : Nonempty coins]
  message : Type
  bad : message → coins → Prop

attribute [instance] Stage.finite Stage.inhabitedCoins

variable {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]
  (m : Finset E) [Nonempty (Outside m)] (z : E → K) (x : Nodes K)

def stage : Test → Stage
  | .copy => ⟨(E × E) × E × E, Copies E, both⟩
  | .theta => ⟨E, Polys E 469 32, cancel⟩
  | .equality => ⟨Fin 10 → E, Sequence E E 10 469 1, erased id⟩
  | .mu => ⟨E, Polys E 469 4, cancel⟩
  | .eta => ⟨E, Polys E 469 1, cancel⟩
  | .masked => ⟨Fin 10 → E, Rounds E, wrong⟩
  | .ood => ⟨Triple (Outside m), Candidates E,
      fun t => ambiguous t Subtype.val⟩
  | .affineBatch => ⟨Coeff K, Batch K,
      fun t w => exceptional x t w ∨ projected t w⟩
  | .kappa => ⟨E, Polys K 469 7, fun t w => cancel t (z w)⟩
  | .fold₀ => ⟨K, Fold Line₁ K,
      fun t w => ¬ lifts x.y 255 25488 t.channels w ∨ cancel t.discrepancy w⟩
  | .fold₁ => ⟨K, Fold Line₂ K,
      fun t w => ¬ lifts x.z 63 6372 t.channels w ∨ cancel t.discrepancy w⟩
  | .queries => ⟨Sample, Finset Line₁,
      fun S w => S.card ≤ 25487 ∧ w.val ⊆ S⟩
  | .residual => ⟨E, Polys K 2 20, fun t w => cancel t (z w)⟩
  | .finalBatch => ⟨E, Polys K 1 1, fun t w => cancel t (z w)⟩
  | .finalRounds => ⟨Fin 6 → E, Sequence E K 6 1 2, erased z⟩

theorem local_bound (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z)
    (i : Test) (t : (stage m z x i).message) :
    prob (event ((stage m z x i).bad t)) ≤ cost i := by
  have a := field_atom hf
  have b := extension_atom hg hf
  have len : Fintype.card Line₁ = N := by
    simp only [Line₁, Line₂, Fintype.card_prod, Fintype.card_fin, N]
  cases i <;> dsimp only [stage] at t ⊢
  · exact copies_bound t a
  · exact cancels t atom_nonneg id Function.injective_id a
  · exact (sequence_bound id Function.injective_id atom_nonneg a t).trans_eq
      (show _ = 10*469*atom by push_cast; rw [mul_one])
  · exact cancels t atom_nonneg id Function.injective_id a
  · exact (cancels t atom_nonneg id Function.injective_id a).trans_eq
      (show _ = 469 * atom by simp)
  · exact rounds_bound t a
  · exact triple_bound t Subtype.val Subtype.val_injective (outside_atom m hm hf)
  · exact batch_bound bch25_theorem_4_6 hg x t b
  · exact cancels t atom_nonneg z inj a
  · exact fold_bound bch25_theorem_4_6 hg Row.first len x.y x.iy t b
  · exact fold_bound bch25_theorem_4_6 hg Row.second (Fintype.card_fin _) x.z x.iz t b
  · exact sample_bound len t
  · exact (cancels t atom_nonneg z inj a).trans_eq (show _ = 40*atom by push_cast; ring)
  · exact (cancels t atom_nonneg z inj a).trans_eq (show _ = atom by simp)
  · exact (sequence_bound z inj atom_nonneg a t).trans_eq
      (show _ = 12*atom by push_cast; ring)

section Tape
variable (s : Test → Stage)
abbrev Tape := ∀ i, (s i).coins
abbrev History (i : Test) := ∀ j : {j : Test // j.ctorIdx < i.ctorIdx}, (s j).coins
abbrev Strategy := ∀ i, History s i → (s i).message

def before (i : Test) (w : Tape s) : History s i := fun j => w j

def play (p : Strategy s) (i : Test) (w : Tape s) := p i (before s i w)

def rowEvent (p : Strategy s) (i : Test) :=
  event fun w : Tape s => (s i).bad (play s p i w) (w i)

/-- Only coordinates strictly before i are available to the prover.
Integrate the bound for fixed messages over all other coordinates. -/
theorem integrate (p : Strategy s) (i : Test)
    (h : ∀ t, prob (event ((s i).bad t)) ≤ cost i) :
    prob (rowEvent s p i) ≤ cost i := by
  let e := Equiv.piSplitAt i (fun j => (s j).coins)
  let past := fun r : (∀ j : {j : Test // j ≠ i}, (s j).coins) =>
    fun j : {j : Test // j.ctorIdx < i.ctorIdx} =>
      r ⟨j.val,fun he => j.property.ne (congrArg Test.ctorIdx he)⟩
  apply le_trans _ (sections e (fun r => event ((s i).bad (p i (past r))))
    (fun r => h _))
  apply prob_mono
  intro w hw
  simp only [rowEvent, occurs] at hw ⊢
  exact hw
end Tape

theorem transcript_rows (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z)
    (p : Strategy (stage m z x)) (i : Test) :
    prob (rowEvent (stage m z x) p i) ≤ cost i :=
  integrate _ p i (local_bound m z x bch25_theorem_4_6 hf hg hm inj i)

#print axioms local_bound
#print axioms transcript_rows
end V2.Sound
