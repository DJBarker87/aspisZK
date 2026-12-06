import FoldCoset

/-! End-of-history FIELD model. Product law is an explicit ideal-experiment
hypothesis, not a consequence asserted here of adaptive hash-query freshness.
No source refinement, sampler, hash, or retry theorem is asserted. -/
noncomputable section
open scoped BigOperators
namespace PTOP.EndRecord
open Triangular FoldCoset
attribute [local instance] Classical.propDecidable
section Generic
variable {A B U V Q T : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup Q]

/-- Completeness supplies the containment omitted by a rank-only block lemma. -/
theorem complete_direction (L : A →+ V) (N : B → V) (Vv : V →+ Q)
    (rhs : B → Q) (complete : ∀ a b, Vv (L a + N b) = rhs b) :
    (⊤ : AddSubgroup A).map L ≤ Vv.ker := by
  rintro _ ⟨a, _, rfl⟩
  change Vv (L a) = 0
  have h := complete a 0
  have h0 := complete 0 0
  simp only [map_zero, zero_add] at h0
  rw [map_add, h0] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

omit [AddCommGroup B] in
/-- P2: the whole a-coset is exactly the public equation fibre. -/
theorem end_support (L : A →+ V) (N : B → V) (Vv : V →+ Q)
    (rhs : B → Q) (complete : ∀ a b, Vv (L a + N b) = rhs b)
    (guard : Vv.ker ≤ (⊤ : AddSubgroup A).map L) (b : B) (v : V) :
    (∃ a, L a + N b = v) ↔ Vv v = rhs b := by
  constructor
  · rintro ⟨a, rfl⟩; exact complete a b
  · intro hv
    have h0 := complete 0 b
    simp only [map_zero, zero_add] at h0
    have hd : v - N b ∈ Vv.ker := by
      change Vv (v - N b) = 0
      rw [map_sub, hv, h0, sub_self]
    obtain ⟨a, _, ha⟩ := guard hd
    exact ⟨a, (eq_sub_iff_add_eq).mp ha⟩

/-- The zero-early section plus containment and onto E cover the whole Dir.
Containment is essential: over Q, (E,Lz)=(id,-id) and Dir=diagonal are a
counterexample to the version without it. -/
theorem block_guard {H X : Type*} [AddCommGroup H] [AddCommGroup X]
    (E : A →+ H) (Lz : A →+ X) (Dir : AddSubgroup (H × X))
    (onto : Function.Surjective E)
    (contained : (⊤ : AddSubgroup A).map (E.prod Lz) ≤ Dir)
    (horizontal : E.ker.map Lz = Dir.comap (laterIn (H := H))) :
    Dir ≤ (⊤ : AddSubgroup A).map (E.prod Lz) := by
  intro p hp
  obtain ⟨a, ha⟩ := onto p.1
  have hd := Dir.sub_mem hp (contained ⟨a, trivial, rfl⟩)
  have hx : p.2 - Lz a ∈ Dir.comap (laterIn (H := H)) := by
    change (0, p.2 - Lz a) ∈ Dir
    simpa only [Prod.sub_def, AddMonoidHom.prod_apply, ha, sub_self] using hd
  rw [← horizontal] at hx
  obtain ⟨d, hd, he⟩ := hx
  refine ⟨a+d, trivial, ?_⟩
  apply Prod.ext
  · change E (a+d) = p.1
    rw [map_add, show E d = 0 from hd, ha, add_zero]
  · change Lz (a+d) = p.2
    rw [map_add, he, add_sub_cancel]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- P1 permits a proper common b-coset. P2 is discharged from C and G.
The support is public; off-support fibres have cardinality zero. -/
theorem end_count (M : B →+ U) (L : A →+ V) (kappa : U) (N : B → V)
    (u0 : U) (Vv : V →+ Q) (rhs : U → Q)
    (P1 : kappa-u0 ∈ (⊤ : AddSubgroup B).map M)
    (complete : ∀ a b, Vv (L a+N b) = rhs (M b+kappa))
    (guard : Vv.ker ≤ (⊤ : AddSubgroup A).map L) (u : U) (v : V) :
    ((Finset.univ : Finset (A × B)).filter
      (fun p => (M p.2+kappa, L p.1+N p.2) = (u,v))).card =
    if u-u0 ∈ (⊤ : AddSubgroup B).map M ∧ Vv v = rhs u then
      (coset M.ker 0).card * (coset L.ker 0).card else 0 := by
  let DU := (⊤ : AddSubgroup B).map M
  let s := Finset.univ.filter (fun p : U × V => p.1-u0 ∈ DU ∧ Vv p.2 = rhs p.1)
  have bd (b : B) : M b+kappa-u0 ∈ DU := by
    convert DU.add_mem (show M b ∈ DU from ⟨b,trivial,rfl⟩) P1 using 1; abel
  have reachable (u : U) (hu : u-u0 ∈ DU) : ∃ v, Vv v=rhs u := by
    obtain ⟨b, _, hb⟩ := DU.sub_mem hu P1
    have he : M b+kappa=u := by rw [hb]; abel
    exact ⟨N b, by simpa [he] using complete 0 b⟩
  let r : Record (Finset.univ : Finset (A × B)) ⊤ ⊤ s :=
    { M := M, L := L, c := kappa, N := N, u₀ := u0
      v₀ := fun u => publicPoint Vv (rhs u), DU := DU, DV := Vv.ker
      support := by
        intro u v
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hu,hv⟩
          exact ⟨hu, common_coset Vv (rhs u) v hv⟩
        · rintro ⟨hu,hv⟩
          refine ⟨hu, ?_⟩
          have hh := publicPoint_spec Vv (rhs u) (reachable u hu)
          change Vv (v-publicPoint Vv (rhs u))=0 at hv
          rw [map_sub, hh, sub_eq_zero] at hv
          exact hv
      bdir := rfl
      adir := le_antisymm (complete_direction L N Vv _ complete) guard
      complete := by
        intro a b _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, bd b, complete a b⟩ }
  by_cases h : u-u0 ∈ DU ∧ Vv v=rhs u
  · rw [ite_eq_left h]
    have hh := triangular_count initial r (u,v) (by simpa [s] using h)
    simpa [r, Record.value] using hh
  · rw [ite_eq_right h]
    apply Finset.card_eq_zero.mpr
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have he := (Finset.mem_filter.mp hp).2
    have hc := (r.complete p.1 p.2 (Finset.mem_univ _))
    apply h
    change (M p.2+kappa, L p.1+N p.2) ∈ s at hc
    rw [he] at hc
    exact (Finset.mem_filter.mp hc).2

/-- Witness dependence occurs only in kappa, N, and validity. -/
theorem end_count_independent (valid : T → Prop) (M : B →+ U) (L : A →+ V)
    (kappa : T → U) (N : T → B → V) (u0 : U) (Vv : V →+ Q) (rhs : U → Q)
    (P1 : ∀ t, valid t → kappa t-u0 ∈ (⊤ : AddSubgroup B).map M)
    (complete : ∀ t, valid t → ∀ a b, Vv (L a+N t b)=rhs (M b+kappa t))
    (guard : Vv.ker ≤ (⊤ : AddSubgroup A).map L)
    (t0 t1 : T) (h0 : valid t0) (h1 : valid t1) (y : U × V) :
    ((Finset.univ : Finset (A × B)).filter
      (fun p => (M p.2+kappa t0,L p.1+N t0 p.2)=y)).card =
    ((Finset.univ : Finset (A × B)).filter
      (fun p => (M p.2+kappa t1,L p.1+N t1 p.2)=y)).card := by
  cases y with
  | mk u v => rw [end_count M L _ _ u0 Vv rhs (P1 t0 h0) (complete t0 h0) guard,
      end_count M L _ _ u0 Vv rhs (P1 t1 h1) (complete t1 h1) guard]

section Attempt
variable {C : Type*} [Fintype C] [DecidableEq C]

def observe (pass : C → Prop) (M : C → B →+ U) (L : C → A →+ V)
    (kappa : C → T → U) (N : C → T → B → V) (t : T) (c : C) (p : A × B) :
    Option (C × (U × V)) :=
  if pass c then some (c, (M c p.2+kappa c t, L c p.1+N c t p.2)) else none

def attemptMass (joint : T → C → A × B → ℚ) (pass : C → Prop)
    (M : C → B →+ U) (L : C → A →+ V)
    (kappa : C → T → U) (N : C → T → B → V)
    (t : T) (o : Option (C × (U × V))) : ℚ :=
  ∑ c, ∑ p, if observe pass M L kappa N t c p = o then joint t c p else 0

/-- The rational input product has total mass one on nonempty challenge
carriers. Thus the product-law hypothesis has its usual probability meaning. -/
theorem uniform_product_total [Nonempty C] :
    (∑ _c : C, ∑ _p : A × B,
      (1 / (Fintype.card C : ℚ)) * (1 / (Fintype.card A : ℚ)) *
        (1 / (Fintype.card B : ℚ))) = 1 := by
  have hc : (Fintype.card C : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul]
  field_simp

/-- ONE explicit product-law hypothesis for the joint input law. No conditioning
on acceptance and no chronological balance assumption. Refusal retains one symbol. -/
theorem end_attempt (valid : T → Prop) (pass : C → Prop)
    (M : C → B →+ U) (L : C → A →+ V)
    (kappa : C → T → U) (N : C → T → B → V)
    (u0 : C → U) (Vv : C → V →+ Q) (rhs : C → U → Q)
    (P1 : ∀ c, pass c → ∀ t, valid t →
      kappa c t-u0 c ∈ (⊤ : AddSubgroup B).map (M c))
    (complete : ∀ c, pass c → ∀ t, valid t → ∀ a b,
      Vv c (L c a+N c t b)=rhs c (M c b+kappa c t))
    (guard : ∀ c, pass c → (Vv c).ker ≤ (⊤ : AddSubgroup A).map (L c))
    (joint : T → C → A × B → ℚ)
    (productLaw : ∀ t, valid t → ∀ c p, joint t c p =
      (1 / (Fintype.card C : ℚ)) *
      (1 / (Fintype.card A : ℚ)) * (1 / (Fintype.card B : ℚ)))
    (t0 t1 : T) (h0 : valid t0) (h1 : valid t1) (o : Option (C × (U × V))) :
    attemptMass joint pass M L kappa N t0 o = attemptMass joint pass M L kappa N t1 o := by
  unfold attemptMass
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [productLaw t0 h0, productLaw t1 h1]
  by_cases hp : pass c
  · cases o with
    | none => simp [observe, hp]
    | some y =>
      by_cases hc : c=y.1
      · subst c
        rcases y with ⟨c,y⟩
        simp only [observe, hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
          true_and]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [end_count_independent valid (M c) (L c) (kappa c) (N c)
          (u0 c) (Vv c) (rhs c) (P1 c hp) (complete c hp)
          (guard c hp) t0 t1 h0 h1 y]
      · simp [observe, hp, hc, Prod.ext_iff]
  · simp [observe, hp]
end Attempt
end Generic

section Concrete
open ProtocolRecords
variable {F : Type*} [Field F]

abbrev FoldSlots (F : Type*) (n nq : ℕ) :=
  Vec F 7 × (Vec F 7 × (Vec F 7 × (Vec F n × (Opening F nq × Opening F nq))))
abbrev OpeningEquations (F : Type*) (nq : ℕ) :=
  (Fin nq → F) × ((Fin nq → F) × (Address nq → Address nq → F))
abbrev FoldEquations (F : Type*) (nq : ℕ) :=
  F × (F × (F × OpeningEquations F nq))

def partsP {n nq : ℕ} : FoldSlots F n nq →ₗ[F] Vec F 7 := LinearMap.fst _ _ _
def row29P {n nq : ℕ} : FoldSlots F n nq →ₗ[F] Vec F 7 :=
  (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
def row30P {n nq : ℕ} : FoldSlots F n nq →ₗ[F] Vec F 7 :=
  (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
def finalP {n nq : ℕ} : FoldSlots F n nq →ₗ[F] Vec F n :=
  (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp
    ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)))
def originalP {n nq : ℕ} : FoldSlots F n nq →ₗ[F] Opening F nq :=
  (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp
    ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))))
def foldedP {n nq : ℕ} : FoldSlots F n nq →ₗ[F] Opening F nq :=
  (LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp
    ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))))

def preparedV (kappa : F) : Vec F 7 →ₗ[F] F where
  toFun := preparedClaim kappa
  map_add' a b := by simp [preparedClaim, mul_add, Finset.sum_add_distrib]
  map_smul' a b := by simp [preparedClaim, Finset.mul_sum, mul_left_comm]

def evalV (x : F) : Vec F 7 →ₗ[F] F := finalV (fun i => x^i.val)

def openingRhsV {n nq : ℕ} (alpha0 : F) (cx cy lx : Fin nq → F) :
    (Opening F nq × Vec F n) →ₗ[F] OpeningEquations F nq where
  toFun p := openingRhs alpha0 cx cy lx p.1 p.2
  map_add' a b := by
    apply Prod.ext
    · funext i
      simp [openingRhs, phi, mul_add, add_div, Fin.sum_univ_succ]
      ring
    · apply Prod.ext
      · funext i; simp [openingRhs, lineEval, add_mul, Finset.sum_add_distrib]
      · simp [openingRhs]
  map_smul' a b := by
    apply Prod.ext
    · funext i
      simp [openingRhs, phi, Fin.sum_univ_succ]
      ring
    · apply Prod.ext
      · funext i; simp [openingRhs, lineEval, Finset.mul_sum, mul_assoc]
      · simp [openingRhs]

/-- Explicit joint linear equations, INCLUDING dependence on other a-slots.
In particular row30's rhs and preparedClaim are moved to the left-hand map. -/
def foldV {n nq : ℕ} (weights : Vec F (4*(4*n))) (alpha0 alpha1 kappa : F)
    (queries : Fin nq → ℕ) (cx cy lx ly : Fin nq → F) :
    FoldSlots F n nq →ₗ[F] FoldEquations F nq :=
  ((boundaryV.comp row29P) - (4:F)⁻¹ • (preparedV kappa).comp partsP).prod
  (((boundaryV.comp row30P) - (4:F)⁻¹ • (evalV alpha0).comp row29P).prod
  (((finalV (dual alpha1 (dual alpha0 weights))).comp finalP -
    (evalV alpha1).comp row30P).prod
  (((openingV queries alpha1 lx ly).comp foldedP) -
    (openingRhsV alpha0 cx cy lx).comp (originalP.prod finalP))))

/-- These are projections/derived linear combinations of published slots, not
additional observations. Both u and v contributions to parts/original are kept. -/
def honestSlots {n nq : ℕ} (q weights : Vec F (4*(4*n)))
    (alpha0 alpha1 : F) (parts : Vec F 7) (cx cy : Fin nq → F)
    (node : ℕ → F) (queries : Fin nq → ℕ) : FoldSlots F n nq :=
  (parts, row29 weights q, row30 weights q alpha0, row31 q alpha0 alpha1,
    (fun i => circleFibre q (cx i) (cy i)), foldedOpenings node queries (q1 alpha0 q))

/-- C for all four concrete later families, using the earlier raw-part identity.
The individual second-wire equations are used through honest_openings. -/
theorem fold_complete {n nq : ℕ} (q : Vec F (4*(4*n)))
    (raw : Fin 7 → Vec F (4*(4*n))) (kappa alpha0 alpha1 : F)
    (parts : Vec F 7) (earlier : ∀ i, ∑ j, q j*raw i j=parts i)
    (node : ℕ → F) (queries : Fin nq → ℕ) (cx cy lx ly : Fin nq → F)
    (geometry : ∀ i s, node (4*(queries i/4)+s.val) =
      (![lx i,-lx i,-ly i,ly i] : Vec F 4) s)
    (circleNode : ∀ i, cheb (cx i)=node (queries i))
    (lineCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (hcx : ∀ i, cx i ≠ 0) (hcy : ∀ i, cy i ≠ 0)
    (hlx : ∀ i, lx i ≠ 0) (hly : ∀ i, ly i ≠ 0)
    (hlz : ∀ i, cheb (lx i) ≠ 0) (h2 : (2:F) ≠ 0) (h4 : (4:F) ≠ 0) :
    foldV (fun j => ∑ i, kappa^i.val*raw i j) alpha0 alpha1 kappa queries cx cy lx ly
      (honestSlots q (fun j => ∑ i, kappa^i.val*raw i j)
        alpha0 alpha1 parts cx cy node queries) = 0 := by
  have hr := honest_rows q (fun j => ∑ i, kappa^i.val*raw i j) alpha0 alpha1
    (preparedClaim kappa parts) (prepared_dot raw kappa q parts earlier)
  have ho := honest_openings q node queries alpha0 alpha1 cx cy lx ly geometry circleNode
    lineCircle hcx hcy hlx hly hlz h2 h4
  change (_ - _, (_ - _, (_ - _, _ - _))) = (0 : FoldEquations F nq)
  simp only [Prod.mk_eq_zero, sub_eq_zero]
  exact ⟨hr.1, hr.2.1, hr.2.2, ho⟩

/-- End-equations on the WHOLE a-record. Vrest carries rows14--28/C1/C2;
slots selects the concrete later slots and derived earlier linear combinations.
The public u-contribution is offset into the rhs, never silently dropped. -/
def wholeV {X R : Type*} [AddCommGroup X] [AddCommGroup R] {n nq : ℕ}
    (Vrest : X →+ R) (slots : X →+ FoldSlots F n nq)
    (weights : Vec F (4*(4*n))) (alpha0 alpha1 kappa : F)
    (queries : Fin nq → ℕ) (cx cy lx ly : Fin nq → F) :
    X →+ (R × FoldEquations F nq) :=
  Vrest.prod ((foldV weights alpha0 alpha1 kappa queries cx cy lx ly).toAddMonoidHom.comp slots)

/-- Concrete guard(i) in invariant form: zero u is already enforced by choosing
only the a-record type H×X. DESIGN's H1 selector O must additionally be zero
when embedding X into its mixed later carrier. -/
def endGuard {A H X Q : Type*} [AddCommGroup A] [AddCommGroup H]
    [AddCommGroup X] [AddCommGroup Q] (E : A →+ H) (Lz : A →+ X)
    (Vpub : (H × X) →+ Q) : Prop :=
  E.ker.map Lz = Vpub.ker.comap (laterIn (H := H))

/-- The explicit zero-u section. In a mixed later carrier O is the first
projection; in DESIGN this is the H1-own subblock, since trace-own is absent. -/
theorem zero_u_kernel {U X Q : Type*} [AddCommGroup U] [AddCommGroup X]
    [AddCommGroup Q] (Vv : X →+ Q) :
    Vv.ker.map (laterIn (H := U)) =
      (Vv.comp (AddMonoidHom.snd U X)).ker ⊓ (AddMonoidHom.fst U X).ker := by
  simpa only [jointV, AddMonoidHom.zero_comp, sub_zero] using
    direction_is_fixed_history (H := U) Vv (0 : U →+ Q)

/-- Whole-record P2 from the exact guard and completeness, with no prefix law. -/
theorem whole_support {A B H X U Q : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup H] [AddCommGroup X] [AddCommGroup U] [AddCommGroup Q]
    (E : A →+ H) (Lz : A →+ X) (M : B →+ U) (kappa : U)
    (N : B → H × X) (Vpub : (H × X) →+ Q) (rhs : U → Q)
    (ontoE : Function.Surjective E) (guard : endGuard E Lz Vpub)
    (complete : ∀ a b, Vpub ((E.prod Lz) a+N b)=rhs (M b+kappa))
    (b : B) (v : H × X) :
    (∃ a, (E.prod Lz) a+N b=v) ↔ Vpub v=rhs (M b+kappa) := by
  exact end_support (E.prod Lz) N Vpub _ complete
    (block_guard E Lz Vpub.ker ontoE
      (complete_direction (E.prod Lz) N Vpub _ complete) guard) b v

/-- Whole-record exact count. Instantiate Vpub with wholeV; the residual C
premise is only rows14--28/C1/C2 plus association with the concrete fold slots. -/
theorem whole_count {A B H X U Q : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup H] [AddCommGroup X] [AddCommGroup U] [AddCommGroup Q]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
    [Fintype U] [DecidableEq U]
    (E : A →+ H) (Lz : A →+ X) (M : B →+ U) (kappa : U)
    (N : B → H × X) (Vpub : (H × X) →+ Q) (rhs : U → Q)
    (ontoE : Function.Surjective E) (ontoM : Function.Surjective M)
    (guard : endGuard E Lz Vpub)
    (complete : ∀ a b, Vpub ((E.prod Lz) a+N b)=rhs (M b+kappa))
    (u : U) (v : H × X) :
    ((Finset.univ : Finset (A × B)).filter
      (fun p => (M p.2+kappa, (E.prod Lz) p.1+N p.2)=(u,v))).card =
    if Vpub v=rhs u then
      (coset M.ker 0).card * (coset (E.prod Lz).ker 0).card else 0 := by
  have p1 : kappa-0 ∈ (⊤ : AddSubgroup B).map M := by
    obtain ⟨b,hb⟩ := ontoM (kappa-0)
    exact ⟨b,trivial,hb⟩
  have hu : u-0 ∈ (⊤ : AddSubgroup B).map M := by
    obtain ⟨b,hb⟩ := ontoM (u-0)
    exact ⟨b,trivial,hb⟩
  simpa only [hu, true_and] using end_count M (E.prod Lz) kappa N 0 Vpub rhs p1
    complete (block_guard E Lz Vpub.ker ontoE
      (complete_direction (E.prod Lz) N Vpub _ complete) guard) u v

section Assembly
variable {A B H X U R : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup H] [AddCommGroup X] [AddCommGroup U] [AddCommGroup R]
  {n nq : ℕ}
variable (E : A →+ H) (Lz : A →+ X) (M : B →+ U) (offset : U)
  (N : B → H × X) (Vrest : (H × X) →+ R)
  (slots : (H × X) →+ FoldSlots F n nq) (uSlots : U → FoldSlots F n nq)
  (restRhs : U → R) (raw : Fin 7 → Vec F (4*(4*n))) (k alpha0 alpha1 : F)
  (node : ℕ → F) (queries : Fin nq → ℕ) (cx cy lx ly : Fin nq → F)
  (q : A → B → Vec F (4*(4*n))) (parts : A → B → Vec F 7)
  (geometry : ∀ i s, node (4*(queries i/4)+s.val) =
    (![lx i,-lx i,-ly i,ly i] : Vec F 4) s)
  (circleNode : ∀ i, cheb (cx i)=node (queries i))
  (lineCircle : ∀ i, lx i*lx i+ly i*ly i=1)
  (hcx : ∀ i, cx i ≠ 0) (hcy : ∀ i, cy i ≠ 0)
  (hlx : ∀ i, lx i ≠ 0) (hly : ∀ i, ly i ≠ 0)
  (hlz : ∀ i, cheb (lx i) ≠ 0) (h2 : (2:F) ≠ 0) (h4 : (4:F) ≠ 0)
  (Crest : ∀ a b, Vrest ((E.prod Lz) a+N b)=restRhs (M b+offset))
  (slotValues : ∀ a b, slots ((E.prod Lz) a+N b)+uSlots (M b+offset) =
    honestSlots (q a b) (fun j => ∑ i, k^i.val*raw i j)
      alpha0 alpha1 (parts a b) cx cy node queries)
  (earlier : ∀ a b i, ∑ j, q a b j*raw i j=parts a b i)

local notation "weights" => (fun j => ∑ i : Fin 7, k^(Fin.val i)*raw i j)
local notation "VF" => foldV weights alpha0 alpha1 k queries cx cy lx ly
local notation "VP" => wholeV Vrest slots weights alpha0 alpha1 k queries cx cy lx ly
local notation "RHS" => (fun u => (restRhs u, -(VF (uSlots u))))
include geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4 Crest slotValues earlier

/-- Only earlier identities and source value association are premises for the
later families. Their completeness is derived, not repackaged as a premise. -/
theorem concrete_complete : ∀ a b, VP ((E.prod Lz) a+N b)=RHS (M b+offset) := by
  intro a b
  apply Prod.ext
  · exact Crest a b
  · have hf := fold_complete (q a b) raw k alpha0 alpha1 (parts a b) (earlier a b)
      node queries cx cy lx ly geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4
    rw [← slotValues a b, map_add] at hf
    exact eq_neg_of_add_eq_zero_left hf

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  [Fintype U] [DecidableEq U]

/-- The reported conditional whole-record theorem: three guard rank facts,
parametric earlier C, and explicit later source values/earlier raw identities.
No field-family support or count conclusion is assumed. -/
theorem concrete_end_count (ontoE : Function.Surjective E) (ontoM : Function.Surjective M)
    (guard : endGuard E Lz VP) (u : U) (v : H × X) :
    ((Finset.univ : Finset (A × B)).filter
      (fun p => (M p.2+offset, (E.prod Lz) p.1+N p.2)=(u,v))).card =
    if VP v=RHS u then
      (coset M.ker 0).card * (coset (E.prod Lz).ker 0).card else 0 := by
  have hc := concrete_complete E Lz M offset N Vrest slots uSlots restRhs raw k alpha0 alpha1
    node queries cx cy lx ly q parts geometry circleNode lineCircle
    hcx hcy hlx hly hlz h2 h4 Crest slotValues earlier
  have count := whole_count E Lz M offset N VP RHS ontoE ontoM guard hc u v
  by_cases hv : VP v=RHS u
  · simpa only [hv, ↓reduceIte] using count
  · simpa only [hv, ↓reduceIte] using count

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  [Fintype U] [DecidableEq U] in
/-- Whole-record support for precisely the same explicit public equations. -/
theorem concrete_end_support (ontoE : Function.Surjective E)
    (guard : endGuard E Lz VP) (b : B) (v : H × X) :
    (∃ a, (E.prod Lz) a+N b=v) ↔ VP v=RHS (M b+offset) := by
  apply whole_support E Lz M offset N VP RHS ontoE guard
  exact concrete_complete E Lz M offset N Vrest slots uSlots restRhs raw k alpha0 alpha1
    node queries cx cy lx ly q parts geometry circleNode lineCircle
    hcx hcy hlx hly hlz h2 h4 Crest slotValues earlier
end Assembly

end Concrete

#print axioms zero_u_kernel
#print axioms uniform_product_total
#print axioms concrete_complete
#print axioms concrete_end_count
#print axioms concrete_end_support
#print axioms fold_complete
#print axioms whole_support
#print axioms whole_count

#print axioms end_support
#print axioms block_guard
#print axioms end_count
#print axioms end_count_independent
#print axioms end_attempt
end PTOP.EndRecord
