import P7.Final
import P7.Direction
import P6.Copy

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

variable {K I : Type} [Field K] [Nonempty I] {d : ℕ}

def pick (f : I → K[X]) : I :=
  if h : ∃ j, f j ≠ 0 then h.choose else Classical.arbitrary _

def singleTest (f : I → K[X]) (h : ∀ i, (f i).natDegree ≤ d) : Short K d :=
  ⟨f (pick f),h _⟩

theorem selectedTest (f : I → K[X]) (h : ∀ i, (f i).natDegree ≤ d)
    (t : Polys K 469 d) (j : Fin 469) (e : t j = singleTest f h) : ChecksRow t f := by
  intro ne
  refine ⟨pick f,by rw [pick,dif_pos ne]; exact ne.choose_spec,j,?_⟩
  rw [e]
  rfl

theorem contractPrefix (f : Bits → K) (r s : Fin 10 → K) (n : ℕ)
    (h : ∀ j : Fin 10, j.val < n → r j = s j) :
    contract r f n = contract s f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [contract,ih (fun j hj => h j (by omega))]
    split
    · rename_i lt
      rw [h ⟨n,lt⟩ (Nat.lt_succ_self _)]
    · rfl

theorem erasePrefix (f : Bits → K) (r : Fin 10 → K) (i : Fin 10) :
    erasePoly (prefixAt i r) f i = erasePoly r f i := by
  have h : contract (prefixAt i r) f i.val = contract r f i.val := by
    apply contractPrefix
    intro j hj
    rw [prefixAt,earlier,dif_pos (show j < i from hj)]
    rfl
  funext x; simp only [erasePoly,h]

variable (D : Geometry M F G) (s : Statement) (C₀ : Codes D)
  (T : Messages M F G) (bits : Bits ≃ Row)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "A" => completeAir s D
local notation "f" => Classical.choose (candidates D C₀ T)

def extend (i : Test) (h : History S i) : Coins D m :=
  fun j => if lt : j.ctorIdx < i.ctorIdx then h ⟨j,lt⟩ else Classical.arbitrary _

abbrev Truth := History S .masked → Fin 10 → Fin 469 → (Fin 10 → F) → Short F 27

/-- Register a fixed transcript against all possible verifier coins. The
oracle components are overwritten by IOP.register. -/
def fixedStrategy (truth : Truth D) : Strategy S
  | .copy => fun _ => copies s D C₀ T.base
  | .theta => fun h j => singleTest (rowPoly D A m (extend D .theta h) (f j))
      (fun _ => Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 33) (by decide) _))
  | .equality => fun h i r j => singleTest
      (erasePoly r (table D A m (extend D .equality h) bits (f j)) i) (fun _ => Cube.linear _ _)
  | .mu => fun h j => ⟨helperPoly D A m (extend D .mu h) bits (f j),
      Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 5) (by decide) _)⟩
  | .eta => fun h j => ⟨totalError D A m T (extend D .eta h) bits (f j), Cube.linear _ _⟩
  | .masked => fun h => (⟨fun i _ => T.semantic i,truth h⟩ : Rounds F)
  | .ood => fun _ => (circle_candidates _ (D.b.injective.comp (distinctNodes D C₀)) (word D T)).choose
  | .affineBatch => fun h => tests D T A (extend D .affineBatch h) f
  | .kappa => fun h => kappaTests D T A (extend D .kappa h) f
  | .fold₀ => fun h => firstTests D T A (extend D .fold₀ h) f
  | .fold₁ => fun h => secondTests D T A (extend D .fold₁ h) f
  | .queries => fun h => support D m T (extend D .queries h)
  | .residual => fun h => residualTests D T (extend D .residual h)
  | .finalBatch => fun h => pairTest D s T (extend D .finalBatch h)
  | .finalRounds => fun h => quadratics D s T (extend D .finalRounds h)

variable (truth : Truth D) (w : Coins D m)
local notation "P" => fixedStrategy D s C₀ T bits truth

set_option maxRecDepth 4096 in
theorem firstTable (j : Fin 469) :
    ((msg D m w P .fold₀ : Fold Line₁ G).discrepancy j).val =
    firstError D A m T w (f j) := by
  change firstError D A m T (extend D .fold₀ (before S .fold₀ w)) (f j) = _
  unfold firstError
  apply congrArg (T.first.val - ·)
  congr 1

set_option maxRecDepth 2048 in
theorem tables
    (semanticChain : ∀ v, listed D T v → InCode D v → ∃ j,
      Chain (fun i => (truth (before S .masked w) i j (prefixAt i (w .masked))).val)
        (w .masked) (trueTotal D A m w bits v) (terminal D A m w (trueAnswers D A m w v))) :
    Tables D A m T w P bits (links s) := by
  refine ⟨finalTests D s T w P rfl rfl rfl,?_,?_,?_,?_,?_,fun _ _ => endpoint s D w,?_,
    copyTests s D A w C₀ T P rfl⟩
  · exact fun v h => (directions D C₀ T A w v h).1
  · exact fun v h _ => (directions D C₀ T A w v h).2
  · intro v h _
    obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v h
    exact ⟨j,rfl⟩
  · intro v h _
    obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v h
    exact ⟨j,firstTable D s C₀ T bits truth w j⟩
  · intro v h _
    obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v h
    exact ⟨j,rfl⟩
  · intro v hv code
    obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v hv
    refine ⟨selectedTest _ (fun _ => Nat.le_of_lt_succ
      (ofFn_natDegree_lt (n := 33) (by decide) _)) _ j rfl,?_,⟨j,rfl⟩,⟨j,rfl⟩,
      fun _ => rfl,semanticChain _ hv code⟩
    intro i
    rw [← erasePrefix _ (w .equality) i]
    exact selectedTest _ (fun _ => Cube.linear _ _) _ j rfl

#print axioms selectedTest
#print axioms contractPrefix
#print axioms erasePrefix
#print axioms firstTable
#print axioms tables
end V2.Sound.IOP.Payment
