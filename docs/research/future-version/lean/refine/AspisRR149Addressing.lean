import AspisRR149Graphs

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round149
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A C K O R : Type} [DecidableEq I] [DecidableEq C]

abbrev Space (I A C K : Type) (n : Nat) := (C → K) × ((I → A) × (Fin n → A))
abbrev AnswerGraph (I A C K : Type) (n : Nat) := Fin n × (Space I A C K n → A)
abbrev CoinGraph (I A C K : Type) (n : Nat) := C × (Space I A C K n → K)

def answerEq {n : Nat} (g : AnswerGraph I A C K n) (x : Space I A C K n) : Prop :=
  x.2.2 g.1 = g.2 x
def coinEq {n : Nat} (g : CoinGraph I A C K n) (x : Space I A C K n) : Prop :=
  x.1 g.1 = g.2 x

def AnswerErased {n : Nat} (g : AnswerGraph I A C K n) : Prop :=
  ∀ c H, Erased g.1 (fun u => g.2 (c,H,u))
def CoinErased {n : Nat} (g : CoinGraph I A C K n) : Prop :=
  ∀ H u, Erased g.1 (fun c => g.2 (c,H,u))

/-- Finite structural graph-cover certificate, checked against the unchanged
code events on ALL inputs. Indices are the explicit collidable-pair and
prefix-incidence lists; omitted pairs/incidences must be impossible by the
cover clauses. Graph targets are arbitrary code functions of the OTHER
coordinates, checked by Erased, never probability premises. Prefix evaluation
uses H alone, so its entire log, state and cache survive coordinate updates.
A shared honest answer is H(i), not a tape carrier. -/
def Addressing {n : Nat} {PA QA PK QK : Type}
    (S : I → Prop) (default : A) (pre : Program I A R)
    (p : (C → K) → Round146.Code I A O)
    (aa : PA → AnswerGraph I A C K n) (ap : QA → AnswerGraph I A C K n)
    (ka : PK → CoinGraph I A C K n) (kp : QK → CoinGraph I A C K n) : Prop :=
  (∀ t, AnswerErased (aa t)) ∧ (∀ t, AnswerErased (ap t)) ∧
  (∀ t, CoinErased (ka t)) ∧ (∀ t, CoinErased (kp t)) ∧
  (∀ x : Space I A C K n,
    Round146.Alias S x.2.1 (Round141.extend default x.2.2) (p x.1) →
    (∃ t, answerEq (aa t) x) ∨ (∃ t, coinEq (ka t) x)) ∧
  (∀ x : Space I A C K n,
    Round146.PreAny (Round139.cache (eval x.2.1 pre).1) S x.2.1
      (Round141.extend default x.2.2) (p x.1) →
    (∃ t, answerEq (ap t) x) ∨ (∃ t, coinEq (kp t) x))

variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]

def mass {n : Nat} (E : Space I A C K n → Prop) : ℚ :=
  mean (fun c => mean (fun H => mean (fun u => if E (c,H,u) then (1:ℚ) else 0)))

theorem mass_flat {n : Nat} (E : Space I A C K n → Prop) :
    mass E = mean (fun x => if E x then (1:ℚ) else 0) := by
  unfold mass
  symm
  exact (mean_prod (fun c q => if E (c,q) then (1:ℚ) else 0)).trans
    (mean_congr (fun c => mean_prod (fun H u => if E (c,H,u) then (1:ℚ) else 0)))

theorem answer_mass {n : Nat} (g : AnswerGraph I A C K n) (h : AnswerErased g) :
    mass (answerEq g) = 1 / Fintype.card A := by
  unfold mass answerEq
  have cell (c : C → K) (H : I → A) := graph_mass g.1 (fun u => g.2 (c,H,u)) (h c H)
  convert (mean_congr (fun c => (mean_congr (fun H => cell c H)).trans (mean_const _))).trans (mean_const _) using 1
  congr 1; funext c; congr 1; funext H; congr 1; funext u
  split_ifs <;> rfl

theorem coin_mass {n : Nat} (g : CoinGraph I A C K n) (h : CoinErased g) :
    mass (coinEq g) = 1 / Fintype.card K := by
  unfold mass coinEq
  rw [mean_comm]
  have inner (H : I → A) : mean (fun c : C → K => mean (fun u : Fin n → A =>
      if c g.1 = g.2 (c,H,u) then (1:ℚ) else 0)) = 1 / Fintype.card K := by
    rw [mean_comm]
    have cell (u : Fin n → A) := graph_mass g.1 (fun c => g.2 (c,H,u)) (h H u)
    simp only [cell,mean_const]
  convert (mean_congr inner).trans (mean_const _) using 1
  congr 1; funext H; congr 1; funext c; congr 1; funext u
  split_ifs <;> rfl

/-- Alias and PreAny share ONE union bound, with four exact counts. The
original tape and coins are sampled once. No posterior law is asserted. -/
theorem bad_bound {n : Nat} {PA QA PK QK : Type}
    [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    (S : I → Prop) (default : A) (pre : Program I A R)
    (p : (C → K) → Round146.Code I A O)
    (aa : PA → AnswerGraph I A C K n) (ap : QA → AnswerGraph I A C K n)
    (ka : PK → CoinGraph I A C K n) (kp : QK → CoinGraph I A C K n)
    (h : Addressing S default pre p aa ap ka kp) :
    mass (fun x : Space I A C K n =>
      Round146.Bad S x.2.1 (Round141.extend default x.2.2) pre (p x.1)) ≤
      (Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A +
      (Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K := by
  let cells : (PA ⊕ QA) ⊕ (PK ⊕ QK) → Space I A C K n → Prop :=
    Sum.elim (Sum.elim (fun t => answerEq (aa t)) (fun t => answerEq (ap t)))
      (Sum.elim (fun t => coinEq (ka t)) (fun t => coinEq (kp t)))
  have cover (x : Space I A C K n) (hx : Round146.Bad S x.2.1
      (Round141.extend default x.2.2) pre (p x.1)) : ∃ t, cells t x := by
    rcases hx with ha | hp
    · rcases h.2.2.2.2.1 x ha with ⟨t,ht⟩ | ⟨t,ht⟩
      · exact ⟨.inl (.inl t),ht⟩
      · exact ⟨.inr (.inl t),ht⟩
    · rcases h.2.2.2.2.2 x hp with ⟨t,ht⟩ | ⟨t,ht⟩
      · exact ⟨.inl (.inr t),ht⟩
      · exact ⟨.inr (.inr t),ht⟩
  rw [mass_flat]
  have b := cover_mass _ cells cover
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,cells] at b
  have ha (t : PA) : mean (fun x : Space I A C K n =>
      if answerEq (aa t) x then (1:ℚ) else 0) = 1 / Fintype.card A := by
    convert (mass_flat (answerEq (aa t))).symm.trans (answer_mass (aa t) (h.1 t)) using 1
  have hp (t : QA) : mean (fun x : Space I A C K n =>
      if answerEq (ap t) x then (1:ℚ) else 0) = 1 / Fintype.card A := by
    convert (mass_flat (answerEq (ap t))).symm.trans (answer_mass (ap t) (h.2.1 t)) using 1
  have hka (t : PK) : mean (fun x : Space I A C K n =>
      if coinEq (ka t) x then (1:ℚ) else 0) = 1 / Fintype.card K := by
    convert (mass_flat (coinEq (ka t))).symm.trans (coin_mass (ka t) (h.2.2.1 t)) using 1
  have hkp (t : QK) : mean (fun x : Space I A C K n =>
      if coinEq (kp t) x then (1:ℚ) else 0) = 1 / Fintype.card K := by
    convert (mass_flat (coinEq (kp t))).symm.trans (coin_mass (kp t) (h.2.2.2.1 t)) using 1
  have sa : (∑ t : PA, mean (fun x : Space I A C K n => if answerEq (aa t) x then (1:ℚ) else 0)) =
      (Fintype.card PA:ℚ)/Fintype.card A := by simp only [ha]; simp [div_eq_mul_inv]
  have sp : (∑ t : QA, mean (fun x : Space I A C K n => if answerEq (ap t) x then (1:ℚ) else 0)) =
      (Fintype.card QA:ℚ)/Fintype.card A := by simp only [hp]; simp [div_eq_mul_inv]
  have ska : (∑ t : PK, mean (fun x : Space I A C K n => if coinEq (ka t) x then (1:ℚ) else 0)) =
      (Fintype.card PK:ℚ)/Fintype.card K := by simp only [hka]; simp [div_eq_mul_inv]
  have skp : (∑ t : QK, mean (fun x : Space I A C K n => if coinEq (kp t) x then (1:ℚ) else 0)) =
      (Fintype.card QK:ℚ)/Fintype.card K := by simp only [hkp]; simp [div_eq_mul_inv]
  have b' : mean (fun x : Space I A C K n => if Round146.Bad S x.2.1
      (Round141.extend default x.2.2) pre (p x.1) then (1:ℚ) else 0) ≤
      ((Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A) +
      ((Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K) := by
    rw [← sa,← sp,← ska,← skp]
    convert b using 1
    congr 2 <;> (apply Finset.sum_congr rfl; intro t _; congr 1; funext x; split_ifs <;> rfl)
  simpa only [add_assoc] using b' 

#print axioms mass_flat
#print axioms answer_mass
#print axioms coin_mass
#print axioms bad_bound
end AspisRR.Round149
