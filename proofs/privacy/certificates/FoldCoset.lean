import ProtocolRecords

/-! Authored public affine constraints for the fold records. -/
noncomputable section
open scoped BigOperators
namespace PTOP.FoldCoset
attribute [local instance] Classical.propDecidable
open ProtocolRecords
variable {E : Type*} [Field E]

def cheb (x : E) : E := 2*x*x-1

theorem basis_even (i : ℕ) (x : E) :
    lineBasis (2*i) x = lineBasis i (cheb x) := by
  by_cases hi : i = 0
  · subst i; simp [lineBasis]
  · rw [lineBasis]
    simp [hi, cheb]

theorem basis_odd (i : ℕ) (x : E) :
    lineBasis (2*i+1) x = x * lineBasis i (cheb x) := by
  rw [lineBasis]
  have hd : (2*i+1)/2=i := by omega
  simp [cheb, hd]

def lineChannel (s : Fin 4) (x : E) : E := ![1,x,cheb x,x*cheb x] s

theorem basis_four (i : ℕ) (s : Fin 4) (x : E) :
    lineBasis (4*i+s.val) x = lineChannel s x * lineBasis i (cheb (cheb x)) := by
  fin_cases s
  · rw [show 4*i+0 = 2*(2*i) by omega, basis_even, basis_even]
    simp [lineChannel]
  · rw [show 4*i+1 = 2*(2*i)+1 by omega, basis_odd, basis_even]
    simp [lineChannel]
  · rw [show 4*i+2 = 2*(2*i+1) by omega, basis_even, basis_odd]
    simp [lineChannel]
  · rw [show 4*i+3 = 2*(2*i+1)+1 by omega, basis_odd, basis_odd]
    simp [lineChannel, mul_assoc]

theorem line_split {n : ℕ} (q : Vec E (4*n)) (x : E) :
    lineEval q x = ∑ s : Fin 4, lineChannel s x *
      lineEval (fun d : Fin n => q (wire d s)) (cheb (cheb x)) := by
  unfold lineEval
  rw [sum_wire, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [show (wire d s).val = 4*d.val+s.val from rfl, basis_four]
  ring

/-- The actual inverse line transform; its channel order is 1,x,z,xz.
The four stored nodes are x,-x,-y,y, with z=2x²-1=-(2y²-1). -/
def psiInverse (x y z : E) (h : Vec E 4) : Vec E 4 :=
  ![h 0+x*h 1+z*h 2+x*z*h 3, h 0-x*h 1+z*h 2-x*z*h 3,
    h 0-y*h 1-z*h 2+y*z*h 3, h 0+y*h 1-z*h 2-y*z*h 3]

def psi (x y z : E) (v : Vec E 4) : Vec E 4 :=
  let c0 := (v 0-v 1)/2/x
  let c1 := (v 3-v 2)/2/y
  ![(v 0+v 1+v 2+v 3)/4, (c0+c1)/2,
    (v 0+v 1-v 2-v 3)/4/z, (c0-c1)/2/z]

theorem psi_inverse (x y z : E) (h : Vec E 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h2 : (2:E) ≠ 0)
    (h4 : (4:E) ≠ 0) : psi x y z (psiInverse x y z h) = h := by
  ext i
  fin_cases i <;> simp [psi, psiInverse] <;> field_simp <;> ring

def lineFibre {n : ℕ} (q : Vec E (4*n)) (x y : E) : Vec E 4 :=
  ![lineEval q x, lineEval q (-x), lineEval q (-y), lineEval q y]

theorem line_fibre_values {n : ℕ} (q : Vec E (4*n)) (x y : E)
    (hxy : x*x+y*y=1) :
    lineFibre q x y = psiInverse x y (cheb x)
      (fun s => lineEval (fun d : Fin n => q (wire d s)) (cheb (cheb x))) := by
  have hc : cheb y = -cheb x := by unfold cheb; linear_combination 2*hxy
  have hn (t : E) : cheb (-t) = cheb t := by unfold cheb; ring
  have hcc : cheb (cheb y) = cheb (cheb x) := by rw [hc, hn]
  ext s
  fin_cases s
  · change lineEval q x = _
    rw [line_split]
    simp [lineChannel, Fin.sum_univ_succ, psiInverse]
    ring
  · change lineEval q (-x) = _
    rw [line_split]
    simp [lineChannel, Fin.sum_univ_succ, psiInverse, hn]
    ring
  · change lineEval q (-y) = _
    rw [line_split]
    simp [lineChannel, Fin.sum_univ_succ, psiInverse, hn, hc]
    ring
  · change lineEval q y = _
    rw [line_split]
    simp [lineChannel, Fin.sum_univ_succ, psiInverse, hn, hc]
    ring

/-- INDIVIDUAL honest second-fold wire equation, before rho aggregation. -/
theorem second_wire {n : ℕ} (q : Vec E (4*n)) (alpha x y : E)
    (hxy : x*x+y*y=1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : cheb x ≠ 0) (h2 : (2:E) ≠ 0) (h4 : (4:E) ≠ 0) :
    lineEval (fold alpha q) (cheb (cheb x)) =
      ∑ s : Fin 4, alpha^s.val * psi x y (cheb x) (lineFibre q x y) s := by
  rw [line_fibre_values q x y hxy, psi_inverse x y (cheb x) _ hx hy hz h2 h4]
  exact fold_line_coherence q alpha _

/-- Public equations for row29/30, and the final dot equation. -/
def boundaryV : Vec E 7 →ₗ[E] E where
  toFun c := c 0+c 4
  map_add' c d := by simp; ring
  map_smul' a c := by simp; ring

def finalV {n : ℕ} (w : Vec E n) : Vec E n →ₗ[E] E where
  toFun v := ∑ i, v i*w i
  map_add' v u := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum, mul_assoc]

/-- A prepared claim uses only the seven published earlier scalar parts. -/
def preparedClaim (kappa : E) (parts : Fin 7 → E) : E :=
  ∑ i, kappa^i.val * parts i

theorem prepared_dot {r : ℕ} (raw : Fin 7 → Vec E r) (kappa : E)
    (q : Vec E r) (parts : Fin 7 → E)
    (earlier : ∀ i, ∑ j, q j*raw i j = parts i) :
    ∑ j, q j*(∑ i : Fin 7, kappa^i.val*raw i j) = preparedClaim kappa parts := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold preparedClaim
  apply Finset.sum_congr rfl
  intro i _
  rw [← earlier i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Only an earlier evaluation identity is needed. No witness-relation premise
is consumed at the folds: validity is needed upstream for the semantic claim. -/
theorem honest_rows {n : ℕ} (q weights : Vec E (4*(4*n)))
    (alpha0 alpha1 claim : E)
    (earlier : ∑ j, q j*weights j = claim) :
    boundaryV (row29 weights q) = (4:E)⁻¹*claim ∧
    boundaryV (row30 weights q alpha0) = (4:E)⁻¹*poly (row29 weights q) alpha0 ∧
    finalV (dual alpha1 (dual alpha0 weights)) (row31 q alpha0 alpha1) =
      poly (row30 weights q alpha0) alpha1 := by
  refine ⟨?_, row30_boundary weights q alpha0, (second_round_consistency weights q alpha0 alpha1).symm⟩
  change round weights q 0+round weights q 4 = _
  rw [round_boundary]
  have he := sum_wire (fun j => q j*weights j)
  rw [← he, earlier]

abbrev Opening (E : Type*) (nq : ℕ) := Fin nq → Fin 4 → E
abbrev Address (nq : ℕ) := Fin nq × Fin 4

def address {nq : ℕ} (queries : Fin nq → ℕ) (p : Address nq) : ℕ :=
  4*(queries p.1/4)+p.2.val

/-- All INDIVIDUAL second-wire equations, selected first-wire coordinates,
and equality of repeated wire addresses. The rhs contains earlier records. -/
def openingV {nq : ℕ} (queries : Fin nq → ℕ) (alpha1 : E)
    (x y : Fin nq → E) : Opening E nq →ₗ[E]
      ((Fin nq → E) × ((Fin nq → E) × (Address nq → Address nq → E))) where
  toFun v := (fun i => v i ⟨queries i%4, Nat.mod_lt _ (by omega)⟩,
    (fun i => ∑ s : Fin 4, alpha1^s.val * psi (x i) (y i) (cheb (x i)) (v i) s,
     fun p q => if address queries p=address queries q then v p.1 p.2-v q.1 q.2 else 0))
  map_add' a b := by
    ext i : 3
    · rfl
    · simp [psi, Fin.sum_univ_succ, add_div, mul_add]; ring
    · funext j
      change (if address queries i = address queries j then
        (a i.1 i.2+b i.1 i.2)-(a j.1 j.2+b j.1 j.2) else 0) =
        (if address queries i = address queries j then a i.1 i.2-a j.1 j.2 else 0)+
        (if address queries i = address queries j then b i.1 i.2-b j.1 j.2 else 0)
      split_ifs <;> ring
  map_smul' a b := by
    ext i : 3
    · rfl
    · simp [psi, Fin.sum_univ_succ, mul_add]; ring
    · funext j
      change (if address queries i=address queries j then
        a*b i.1 i.2-a*b j.1 j.2 else 0) =
        a*(if address queries i=address queries j then b i.1 i.2-b j.1 j.2 else 0)
      split_ifs <;> ring

def openingRhs {n nq : ℕ} (alpha0 : E) (circleX circleY lineX : Fin nq → E)
    (original : Opening E nq) (final : Vec E n) :
    (Fin nq → E) × ((Fin nq → E) × (Address nq → Address nq → E)) :=
  (fun i => ∑ s : Fin 4, alpha0^s.val * phi (circleX i) (circleY i) (original i) s,
   (fun i => lineEval final (cheb (cheb (lineX i))), 0))

theorem honest_openings {n nq : ℕ} (q : Vec E (4*(4*n)))
    (node : ℕ → E) (queries : Fin nq → ℕ) (alpha0 alpha1 : E)
    (cx cy lx ly : Fin nq → E)
    (geometry : ∀ i s, node (4*(queries i/4)+s.val) =
      (![lx i,-lx i,-ly i,ly i] : Vec E 4) s)
    (circleNode : ∀ i, cheb (cx i) = node (queries i))
    (lineCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (hcx : ∀ i, cx i ≠ 0) (hcy : ∀ i, cy i ≠ 0)
    (hlx : ∀ i, lx i ≠ 0) (hly : ∀ i, ly i ≠ 0)
    (hlz : ∀ i, cheb (lx i) ≠ 0) (h2 : (2:E) ≠ 0) (h4 : (4:E) ≠ 0) :
    openingV queries alpha1 lx ly (foldedOpenings node queries (q1 alpha0 q)) =
      openingRhs alpha0 cx cy lx (fun i => circleFibre q (cx i) (cy i))
        (row31 q alpha0 alpha1) := by
  have hf (i : Fin nq) : foldedOpenings node queries (q1 alpha0 q) i =
      lineFibre (q1 alpha0 q) (lx i) (ly i) := by
    ext s
    rw [foldedOpenings, geometry]
    fin_cases s <;> rfl
  apply Prod.ext
  · funext i
    change lineEval (q1 alpha0 q)
      (node (4*(queries i/4)+queries i%4)) = _
    rw [show 4*(queries i/4)+queries i%4 = queries i by omega, ← circleNode i]
    exact circle_opening_fold q alpha0 (cx i) (cy i) (hcx i) (hcy i) h4
  · apply Prod.ext
    · funext i
      change (∑ s : Fin 4, alpha1^s.val *
        psi (lx i) (ly i) (cheb (lx i))
          (foldedOpenings node queries (q1 alpha0 q) i) s) = _
      rw [hf]
      exact (second_wire (q1 alpha0 q) alpha1 (lx i) (ly i)
        (lineCircle i) (hlx i) (hly i) (hlz i) h2 h4).symm
    · funext p r
      change (if address queries p=address queries r then
        lineEval (q1 alpha0 q) (node (address queries p))-
          lineEval (q1 alpha0 q) (node (address queries r)) else 0) = 0
      split_ifs with h
      · rw [h, sub_self]
      · rfl

section PublicCoset
variable {X C A H : Type*} [AddCommGroup X] [AddCommGroup C]
  [AddCommGroup A] [AddCommGroup H]

/-- This is a function of the PUBLIC equation and rhs, never of T or b.
No assertion is made on unreachable, inconsistent histories. -/
def publicPoint (V : X →+ C) (rhs : C) : X :=
  if h : ∃ x, V x=rhs then Classical.choose h else 0

theorem publicPoint_spec (V : X →+ C) (rhs : C) (reachable : ∃ x, V x=rhs) :
    V (publicPoint V rhs)=rhs := by
  simp only [publicPoint, dite_eq_left reachable]
  exact Classical.choose_spec reachable

/-- Common coset from PUBLIC equations; nonemptiness is required only for a
reachable history and can be supplied by any honest execution. -/
theorem common_coset (V : X →+ C) (rhs : C) (x : X) (honest : V x=rhs) :
    x-publicPoint V rhs ∈ V.ker := by
  change V (x-publicPoint V rhs)=0
  rw [map_sub, honest, publicPoint_spec V rhs ⟨x,honest⟩, sub_self]

/-- The actual image predicate, rather than a balance assertion. -/
def Guard (earlier : A →+ H) (later : A →+ X) (V : X →+ C) : Prop :=
  earlier.ker.map later = V.ker

/-- Fixing public earlier coordinates gives precisely the zero-earlier section
of the joint public equation, including its O-kernel restriction. -/
def jointV (V : X →+ C) (rhsMap : H →+ C) : (H × X) →+ C :=
  (V.comp (AddMonoidHom.snd H X))-(rhsMap.comp (AddMonoidHom.fst H X))

def laterIn : X →+ (H × X) := (0 : X →+ H).prod (AddMonoidHom.id X)

theorem direction_is_fixed_history (V : X →+ C) (rhsMap : H →+ C) :
    V.ker.map (laterIn (H := H)) =
      (jointV V rhsMap).ker ⊓ (AddMonoidHom.fst H X).ker := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by simpa [jointV, laterIn] using hx, by change (0:H)=0; rfl⟩
  · rintro ⟨hv,ho⟩
    have hp : p.1=0 := ho
    refine ⟨p.2, ?_, ?_⟩
    · simpa [jointV, hp] using hv
    · ext <;> simp [laterIn, hp]

/-- The exact chronological image statement for the FOUR concrete fold maps.
W must be their public joint image; a projected marginal rank is insufficient. -/
def foldStack {n nq : ℕ} (weights : Vec E (4*(4*n))) (alpha0 alpha1 : E)
    (node : ℕ → E) (queries : Fin nq → ℕ) : Vec E (4*(4*n)) →+
      (Vec E 7 × (Vec E 7 × (Vec E n × Opening E nq))) :=
  (roundMap weights).prod ((row30Map weights alpha0).prod
    ((row31Map alpha0 alpha1).prod (foldedRecordMap node queries alpha0)))

end PublicCoset

section Compensation
variable {K : Type*} [Field K]

/-- Coefficient columns are already balanced and S2-converted here. -/
def aggregate {r : ℕ} (k : K →+* E) (gamma : E)
    (c : Fin 29 → Vec K r) : Vec E r :=
  fun j => ∑ l : Fin 29, gamma^l.val * k (c l j)

def compensate {r : ℕ} (x : Fin 29 → K) (c : Fin 29 → Vec K r) : Vec K r :=
  fun j => ∑ l : Fin 29, x l*c l j

/-- The nontrivial physical horizontal-compensation calculation. Public
coefficients x,y are a field-coordinate decomposition; no private inverse is
used. Earlier own functionals must use the SAME common column map. -/
theorem aggregate_compensation {r : ℕ} (k : K →+* E) (gamma : E)
    (x y : Fin 29 → K)
    (coordinates : ∀ l, gamma^l.val = gamma^27*k (x l)+gamma^28*k (y l))
    (c : Fin 29 → Vec K r) :
    aggregate k gamma c = fun j =>
      gamma^27*k (compensate x c j)+gamma^28*k (compensate y c j) := by
  ext j
  simp only [aggregate, compensate, map_sum, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [coordinates l]
  ring

/-- Public earlier per-column records determine the compensation's earlier
records. This is why the b-dependent compensation can preserve an OLD prefix.
It does not yet identify that prefix with DESIGN's complete O restriction. -/
theorem compensation_history {r m : ℕ} (P : Vec K r →ₗ[K] Vec K m)
    (x : Fin 29 → K) (c : Fin 29 → Vec K r) (h : Fin 29 → Vec K m)
    (earlier : ∀ l, P (c l)=h l) :
    P (compensate x c) = fun j => ∑ l : Fin 29, x l*h l j := by
  have hc : compensate x c = ∑ l : Fin 29, x l • c l := by
    ext j
    simp [compensate, Finset.sum_apply]
  rw [hc, map_sum]
  simp_rw [map_smul, earlier]
  ext j
  simp [Finset.sum_apply]
end Compensation

#print axioms basis_four
#print axioms line_fibre_values
#print axioms second_wire
#print axioms prepared_dot
#print axioms honest_rows
#print axioms honest_openings
#print axioms common_coset
#print axioms aggregate_compensation
#print axioms compensation_history
#print axioms direction_is_fixed_history
end PTOP.FoldCoset
