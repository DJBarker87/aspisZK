import P9.Packet
import P8.Strategy

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
variable (D : Geometry M F G) (layout : Layout M F G Bytes)
  (s : Statement) (C₀ : Codes D) (a : Packet D)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "T" => messages D layout a

def actualTruth : Truth D := fun _ i j _ =>
  let v := (candidates D C₀ T).choose j
  partialPoly (individual s (data D v) (a.w .copy) (a.w .theta) (a.w .equality)
    (a.w .mu) (a.w .eta)) i (prefixAt i (a.w .masked))

def full := fixedStrategy D s C₀ T booleanRows (actualTruth D layout s C₀ a)

/-- The prefix available at a byte read already contains the previous
challenges, so later arguments of the pinned functions can be ignored. -/
def guide : ∀ i, (S i).message
  | .finalRounds => (fun j _ => quadratics D s T a.w j
      (prefixAt j (a.w .finalRounds)) : Sequence F G 6 1 2)
  | i => play S (full D layout s C₀ a) i a.w

theorem truthChain (v : Tuple F) (h : listed D T v) :
    ∃ j, Chain (fun i => (actualTruth D layout s C₀ a (before S .masked a.w) i j
      (prefixAt i (a.w .masked))).val) (a.w .masked) (trueTotal D (completeAir s D) m a.w booleanRows v)
      (terminal D (completeAir s D) m a.w (trueAnswers D (completeAir s D) m a.w v)) := by
  obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v h
  refine ⟨j,?_⟩
  rw [answersAt,← booleanTotal]
  exact partialChain (individual s (data D ((candidates D C₀ T).choose j)) (a.w .copy)
    (a.w .theta) (a.w .equality) (a.w .mu) (a.w .eta)) (a.w .masked)

variable {D a} {b : Packet D}

theorem sameHistory {i k} (h : Agrees D a i k b) :
    before S i a.w = before S i b.w :=
  funext fun j => h.past j j.property

/-- Erase all fields not available at a single absorption. The two
sequences are compared separately, one polynomial at a time. -/
def cut (i : Test) (z : Messages M F G) : Messages M F G where
  base := z.base
  mask := z.mask
  helpers := if Test.theta.ctorIdx ≤ i.ctorIdx then z.helpers else 0
  total := if Test.eta.ctorIdx ≤ i.ctorIdx then z.total else 0
  semantic _ := zeroPoly _ _
  answers := if Test.affineBatch.ctorIdx ≤ i.ctorIdx then z.answers else 0
  inactive := if Test.kappa.ctorIdx ≤ i.ctorIdx then z.inactive else 0
  first := if Test.fold₀.ctorIdx ≤ i.ctorIdx then z.first else zeroPoly _ _
  V := if Test.fold₁.ctorIdx ≤ i.ctorIdx then z.V else 0
  second := if Test.fold₁.ctorIdx ≤ i.ctorIdx then z.second else zeroPoly _ _
  final := if Test.queries.ctorIdx ≤ i.ctorIdx then z.final else 0
  certificate _ := zeroPoly _ _

theorem cutFixed (z : Messages M F G) (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    (f g : Truth D) (q : History S i) :
    fixedStrategy D s C₀ z booleanRows f i q =
      fixedStrategy D s C₀ (cut i z) booleanRows g i q := by
  cases i <;> first | contradiction | rfl

theorem cutEq {i k} (h : Agrees D a i k b) :
    cut i (messages D layout a) = cut i (messages D layout b) := by
  have body (j : Test) (le : j.ctorIdx ≤ i.ctorIdx) : a.body j 0 = b.body j 0 := by
    apply h.body
    rcases lt_or_eq_of_le le with l | e
    · exact .inl l
    · have inj : ∀ x y : Test, x.ctorIdx = y.ctorIdx → x = y := by decide
      exact .inr ⟨inj j i e,Nat.zero_le _⟩
  have first (le : Test.fold₀.ctorIdx ≤ i.ctorIdx) : firstPoly D a = firstPoly D b := by
    simp only [firstPoly,firstClaim,body _ le,body .ood (le_trans (by decide) le),
      body .affineBatch (le_trans (by decide) le),body .kappa (le_trans (by decide) le),
      h.past .kappa (lt_of_lt_of_le (by decide) le),
      h.past .affineBatch (lt_of_lt_of_le (by decide) le)]
  unfold cut
  rw [Messages.mk.injEq]
  refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [messages,h.first]
  · simp only [messages,h.first]
  all_goals (split; rotate_left; rfl)
  · rename_i le; simp only [messages,h.second le]
  · rename_i le; simp only [messages,body _ le]
  · rename_i le; simp only [messages,body _ le,body .ood (le_trans (by decide) le)]
  · rename_i le; simp only [messages,body _ le]
  · rename_i le; exact first le
  · rename_i le; simp only [messages,h.folded le]
  · rename_i le
    simp only [messages,secondPoly,body _ le,first (le_trans (by decide) le),
      h.past .fold₀ (lt_of_lt_of_le (by decide) le)]
  · rename_i le; simp only [messages,body _ le]

theorem sameListAt (i : Fin 10) (h : Agrees D a .masked i.val b) :
    (candidates D C₀ (messages D layout a)).choose = (candidates D C₀ (messages D layout b)).choose := by
  have eq := congrArg (fun z => (candidates D C₀ z).choose) (cutEq layout h)
  exact eq

theorem blockGuide (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    (h : Agrees D a i 0 b) :
    guide D layout s C₀ a i = play S (full D layout s C₀ b) i b.w := by
  have hx : guide D layout s C₀ a i = play S (full D layout s C₀ a) i a.w := by
    cases i <;> first | contradiction | rfl
  rw [hx,play,play,sameHistory h]
  unfold full
  rw [cutFixed s C₀ _ i hm hf _ (actualTruth D layout s C₀ b),cutEq layout h]
  exact (cutFixed s C₀ _ i hm hf _ _ _).symm

theorem maskedGuide (i : Fin 10) (h : Agrees D a .masked i.val b) :
    (guide D layout s C₀ a .masked : Rounds F).sent i 0 = (messages D layout b).semantic i ∧
    ∀ j, (guide D layout s C₀ a .masked : Rounds F).truth i j 0 =
      actualTruth D layout s C₀ b (before S .masked b.w) i j 0 := by
  refine ⟨semPrefix layout i h,?_⟩
  intro j
  have eq := prefixEq i _ _ (h.masked rfl)
  change actualTruth D layout s C₀ a (before S .masked a.w) i j 0 = _
  simp (disch := decide) only [actualTruth,sameListAt layout C₀ i h,h.past,eq]

theorem endGuide (i : Fin 6) (h : Agrees D a .finalRounds i.val b) :
    (guide D layout s C₀ a .finalRounds : Sequence F G 6 1 2) i 0 =
    (play S (full D layout s C₀ b) .finalRounds b.w : Sequence F G 6 1 2)
      i (prefixAt i (b.w .finalRounds)) := by
  have eq := prefixEq i _ _ (h.last rfl)
  have hw : lastWeight D (completeAir s D) m a.w =
      lastWeight D (completeAir s D) m (extend D .finalRounds (before S .finalRounds b.w)) := by
    have hlw : ∀ (A' : Air F G) (w₁ w₂ : Coins D m),
        (∀ j : Test, j.ctorIdx < Test.finalRounds.ctorIdx → w₁ j = w₂ j) →
        lastWeight D A' m w₁ = lastWeight D A' m w₂ := by
      intro A' w₁ w₂ hp
      have h1 : w₁ .masked = w₂ .masked := hp .masked (by decide)
      have h2 : w₁ .ood = w₂ .ood := hp .ood (by decide)
      have h3 : w₁ .kappa = w₂ .kappa := hp .kappa (by decide)
      have h4 : w₁ .fold₀ = w₂ .fold₀ := hp .fold₀ (by decide)
      have h5 : w₁ .fold₁ = w₂ .fold₁ := hp .fold₁ (by decide)
      have h6 : w₁ .queries = w₂ .queries := hp .queries (by decide)
      have h7 : w₁ .residual = w₂ .residual := hp .residual (by decide)
      have h8 : w₁ .finalBatch = w₂ .finalBatch := hp .finalBatch (by decide)
      have hpts : points D m w₁ = points D m w₂ := by unfold points; rw [h2]
      have hwts : weights D A' m w₁ = weights D A' m w₂ := by
        funext r; unfold weights; rw [h1, hpts, h3]
      have hfold : IOP.folded D A' m w₁ = IOP.folded D A' m w₂ := by
        unfold IOP.folded; rw [hwts, h4, h5]
      have hix : IOP.index D m w₁ = IOP.index D m w₂ := by
        funext k; unfold IOP.index; rw [h6]
      have hrho : rho D m w₁ = rho D m w₂ := by
        unfold rho; exact congrArg D.e h7
      have hq : query D A' m w₁ = query D A' m w₂ := by
        funext r; unfold query IOP.residual; rw [hrho, hix]
      unfold lastWeight; rw [hfold, hq, h8]
    exact hlw (completeAir s D) _ _ fun j hj =>
      (h.past j hj).trans (earlierCoin D b.w j .finalRounds hj).symm
  have fy : (messages D layout a).final = (messages D layout b).final :=
    congrArg Payload.decode (h.body .queries 0 (.inl (by decide)))
  funext j
  apply Subtype.ext
  unfold guide play full fixedStrategy quadratics
  dsimp only
  simp only [eq, fy, lastPrefix layout i h, hw]

#print axioms truthChain
#print axioms blockGuide
#print axioms maskedGuide
#print axioms endGuide
end V2.Sound.RO.Exchange.Strict.Sequential
