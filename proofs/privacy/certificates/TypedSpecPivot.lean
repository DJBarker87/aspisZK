import SpecAttemptPivot

/-! Base-field carrier for the per-proof field specification. Source types and
all existing producer maps are unchanged. No implementation attachment is made. -/
noncomputable section
open scoped BigOperators
namespace PTOP.TypedSpecPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRowsPivot SpecAttemptPivot
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}

/-- Exactly trace 0..15 and M 16..25 have base-valued cells. -/
def typedColumns (base : Subfield F) : AddSubgroup (Columns F n) where
  carrier := {C | ∀ l : Fin 29, l.val < 26 → ∀ x, C l x ∈ base}
  zero_mem' := by intro l hl x; exact base.zero_mem
  add_mem' := by intro C D hC hD l hl x; exact base.add_mem (hC l hl x) (hD l hl x)
  neg_mem' := by intro C hC l hl x; exact base.neg_mem (hC l hl x)

variable (pivot : Fin n → Bool)
variable (base : Subfield F)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
variable (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
variable (c : Public F E Ch n m nq)

/-- Named public coefficients of each original-opening functional. -/
def openingWeight (i : Fin nq) (s : Fin 4) (j : Fin (4*(4*m))) : F :=
  fibreL (c.cx i) (c.cy i) (coefficient c.order (Pi.single (c.order j) 1)) s

/-- Exact public preservation condition; no source, witness or mask occurs. -/
def geoBase : Prop := ∀ i s j, openingWeight c i s j ∈ base

theorem opening_base (geometry : geoBase base c) (C : Column F n)
    (hC : ∀ x, C x ∈ base) (i : Fin nq) (s : Fin 4) :
    fibreL (c.cx i) (c.cy i) (coefficient c.order C) s ∈ base := by
  let P : Column F n →ₗ[F] F :=
    (LinearMap.proj s).comp ((fibreL (c.cx i) (c.cy i)).comp (coefficient c.order).toLinearMap)
  have h := functional_expansion c.order P C
  change P C ∈ base
  rw [← h]
  apply base.sum_mem
  intro j hj
  exact base.mul_mem (hC (c.order j)) (geometry i s j)

/-- Necessity as well as sufficiency: test the public unit columns. -/
theorem geoBase_iff : geoBase base c ↔
    ∀ C : Column F n, (∀ x, C x ∈ base) → ∀ i s,
      fibreL (c.cx i) (c.cy i) (coefficient c.order C) s ∈ base := by
  constructor
  · exact fun h C hC i s => opening_base base c h C hC i s
  · intro h i s j
    apply h (Pi.single (c.order j) 1)
    intro x
    by_cases hx : x = c.order j <;> simp [hx]

theorem balance_typed (inactive : Finset (Fin n → Bool)) (C : Columns F n)
    (hC : C ∈ typedColumns base) :
    balanceColumnsAt pivot inactive C ∈ typedColumns base := by
  intro l hl x
  unfold balanceColumnsAt balancedAt
  change (if x = pivot then -(∑ j ∈ inactive, C l j) else C l x) ∈ base
  split_ifs
  · exact base.neg_mem (base.sum_mem (fun j hj => hC l hl j))
  · exact hC l hl x

theorem aColumns_typed (C : Columns F n) (hC : C ∈ typedColumns base) :
    aColumns C ∈ typedColumns base := by
  intro l hl x
  simp only [aColumns, ite_apply, Pi.zero_apply]
  split_ifs
  · exact hC l hl x
  · exact base.zero_mem

theorem bColumns_typed (C : Columns F n) (hC : C ∈ typedColumns base) :
    bColumns C ∈ typedColumns base := by
  intro l hl x
  simp only [bColumns, ite_apply, Pi.zero_apply]
  split_ifs
  · exact base.zero_mem
  · exact hC l hl x

/-- Image of typed columns, including F-valued H1 padding. -/
def UT : AddSubgroup (URecord F nq) := (typedColumns base).map (sU pivot c)

variable (bTyped : ∀ b, bSource b ∈ typedColumns base)

def sMT : B →+ UT pivot base c where
  toFun b := ⟨sU pivot c (bSource b), ⟨bSource b, bTyped b, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    change sU pivot c (bSource 0) = 0
    rw [map_zero, map_zero]
  map_add' b d := by
    apply Subtype.ext
    change sU pivot c (bSource (b+d)) = sU pivot c (bSource b) + sU pivot c (bSource d)
    rw [map_add, map_add]

def offsetT (T : Columns F n) (hT : T ∈ typedColumns base) : UT pivot base c :=
  ⟨sU pivot c T, ⟨T,hT,rfl⟩⟩

def rangeIn : UT pivot base c →+ (sU pivot c).range where
  toFun u := ⟨u.val, by obtain ⟨C,hC,he⟩ := u.property; exact ⟨C,he⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def mLane (j : Fin 10) : Fin 29 := ⟨16+j.val, by omega⟩

def mOriginals : Full F E n m nq →+ (Fin nq → Fin 4 → Fin 10 → F) where
  toFun v i s j := v.2.2.2.1 i s (mLane j)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Classes of the ten M-lane original openings. -/
def typingA : Full F E n m nq →+
    (Fin nq → Fin 4 → Fin 10 → F ⧸ base.toAddSubgroup) where
  toFun v i s j := QuotientAddGroup.mk' base.toAddSubgroup (mOriginals v i s j)
  map_zero' := by ext i s j; exact map_zero _
  map_add' v w := by ext i s j; exact map_add _ _ _

def VPT := (sVP pivot c).prod ((typingA (E:=E) (n:=n) (m:=m) (nq:=nq) base).comp
  (AddMonoidHom.snd (Chart F n) (Full F E n m nq)))

def rhsT (u : UT pivot base c) := (sRhs pivot terminal c (rangeIn pivot base c u),
  (0 : Fin nq → Fin 4 → Fin 10 → F ⧸ base.toAddSubgroup))

def specPassT : Prop := Function.Surjective (sE pivot aSource c) ∧
  Function.Surjective (sMT pivot base bSource c bTyped) ∧
  endGuard (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c) ∧ geo pivot c ∧ geoBase base c

def valueT (T : Columns F n) (hT : T ∈ typedColumns base) (p : A × B) :
    UT pivot base c × V F E n m nq :=
  (sMT pivot base bSource c bTyped p.2 + offsetT pivot base c T hT,
    (sE pivot aSource c).prod (sL pivot aSource c) p.1 + sN pivot bSource terminal c T p.2)

theorem originals_typed (geometry : geoBase base c) (C : Columns F n)
    (hC : C ∈ typedColumns base) :
    typingA base (fullRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
      c.nodes c.w terminal c.challenge c.eta C) = 0 := by
  ext i s j
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  unfold mOriginals fullRecord lateMap
  exact opening_base base c geometry (C (mLane j))
    (hC (mLane j) (by dsimp [mLane]; omega)) i s

theorem typingA_injectU (u : URecord F nq) :
    typingA (E:=E) (n:=n) (m:=m) base (injectU u) = 0 := by
  ext i s j
  have h0 : ¬ (mLane j).val < 16 := by dsimp [mLane]; omega
  have h26 : (mLane j).val ≠ 26 := by dsimp [mLane]; omega
  simp [typingA, mOriginals, injectU, injectLane, h0, h26]

/-- T-a: existing completeness at the enlarged public equation map. -/
theorem typed_complete (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : terminalDegree terminal c) (T : Columns F n)
    (hT : T ∈ typedColumns base) (valid : boundaryValid pivot aSource bSource terminal c T)
    (geometry : geo pivot c) (geometryBase : geoBase base c) (a : A) (b : B) :
    VPT pivot base c ((valueT pivot base aSource bSource terminal c bTyped T hT (a,b)).2) =
      rhsT pivot base terminal c ((valueT pivot base aSource bSource terminal c bTyped T hT (a,b)).1) := by
  apply Prod.ext
  · rcases geometry with ⟨hz,hg,hc,hl,hcx,hcy,hlx,hly,hlz,h2,h4,hn⟩
    have hc := full_complete c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.lx c.ly
      c.nodes c.w terminal c.challenge c.eta aSource bSource T
      hz hg hc hl hcx hcy hlx hly hlz h2 h4 hn
      (fun a b => degree (sourceColumns pivot c.inactive aSource bSource T a b)) valid a b
    have hu : rangeIn pivot base c (sMT pivot base bSource c bTyped b + offsetT pivot base c T hT) =
        sM pivot bSource c b + sOffset pivot c T := by
      apply Subtype.ext
      unfold rangeIn sMT offsetT sM sOffset fullM fullOffset
      rfl
    change sVP pivot c (((sE pivot aSource c).prod (sL pivot aSource c)) a + sN pivot bSource terminal c T b) =
      sRhs pivot terminal c (rangeIn pivot base c (sMT pivot base bSource c bTyped b + offsetT pivot base c T hT))
    rw [hu]
    unfold sVP sRhs weights sE sL sN fullE
    exact hc
  · have ht : sourceColumns pivot c.inactive aSource bSource T a b ∈ typedColumns base := by
      unfold sourceColumns
      exact (typedColumns base).add_mem
        (aColumns_typed base _ (balance_typed pivot base _ _ (aTyped a)))
        (bColumns_typed base _ (balance_typed pivot base _ _
          ((typedColumns base).add_mem hT (bTyped b))))
    have hv := source_value c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
      c.nodes c.w terminal c.challenge c.eta aSource bSource T a b
    change typingA base (((sE pivot aSource c).prod (sL pivot aSource c) a +
      sN pivot bSource terminal c T b).2) = 0
    unfold sE sL sN fullE
    rw [hv]
    change typingA base (_ - injectU _) = 0
    rw [map_sub, originals_typed pivot base terminal c geometryBase _ ht,
      typingA_injectU, sub_zero]


/-- T-b support uses the generic whole-record result at the typed carrier. -/
theorem typed_support (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : terminalDegree terminal c) (T : Columns F n)
    (hT : T ∈ typedColumns base) (valid : boundaryValid pivot aSource bSource terminal c T)
    (pass : specPassT pivot base aSource bSource c bTyped) (b : B) (v : V F E n m nq) :
    (∃ a, (sE pivot aSource c).prod (sL pivot aSource c) a + sN pivot bSource terminal c T b = v) ↔
      VPT pivot base c v = rhsT pivot base terminal c
        (sMT pivot base bSource c bTyped b + offsetT pivot base c T hT) := by
  exact whole_support (sE pivot aSource c) (sL pivot aSource c) (sMT pivot base bSource c bTyped)
    (offsetT pivot base c T hT) (sN pivot bSource terminal c T) (VPT pivot base c) (rhsT pivot base terminal c)
    pass.1 pass.2.2.1
    (typed_complete pivot base aSource bSource terminal c bTyped aTyped degree T hT valid
      pass.2.2.2.1 pass.2.2.2.2) b v

variable [Fintype F] [Fintype E] [Fintype A] [Fintype B]

instance UT_fintype : Fintype (UT pivot base c) := Fintype.ofFinite _

def supportT := (Finset.univ : Finset (UT pivot base c × V F E n m nq)).filter
  (fun y => VPT pivot base c y.2 = rhsT pivot base terminal c y.1)

theorem mem_supportT (y : UT pivot base c × V F E n m nq) :
    y ∈ supportT pivot base terminal c ↔ VPT pivot base c y.2 = rhsT pivot base terminal c y.1 := by
  simp only [supportT, Finset.mem_filter, Finset.mem_univ, true_and]

/-- T-b count: LateRows' fixed fullVP wrappers do not apply; whole_count does. -/
theorem typed_count (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : terminalDegree terminal c) (T : Columns F n)
    (hT : T ∈ typedColumns base) (valid : boundaryValid pivot aSource bSource terminal c T)
    (pass : specPassT pivot base aSource bSource c bTyped) (y : UT pivot base c × V F E n m nq) :
    ((Finset.univ : Finset (A × B)).filter
      (fun p => valueT pivot base aSource bSource terminal c bTyped T hT p = y)).card =
    if y ∈ supportT pivot base terminal c then
      (Triangular.coset (sMT pivot base bSource c bTyped).ker 0).card *
      (Triangular.coset ((sE pivot aSource c).prod (sL pivot aSource c)).ker 0).card else 0 := by
  rcases y with ⟨u,v⟩
  have hc := whole_count (sE pivot aSource c) (sL pivot aSource c) (sMT pivot base bSource c bTyped)
    (offsetT pivot base c T hT) (sN pivot bSource terminal c T) (VPT pivot base c) (rhsT pivot base terminal c)
    pass.1 pass.2.1 pass.2.2.1
    (typed_complete pivot base aSource bSource terminal c bTyped aTyped degree T hT valid
      pass.2.2.2.1 pass.2.2.2.2) u v
  by_cases hy : (u,v) ∈ supportT pivot base terminal c
  · have hv := (mem_supportT pivot base terminal c (u,v)).mp hy
    simp only [hv, ↓reduceIte] at hc
    simp only [hy, ↓reduceIte]
    convert hc using 1
    congr 1
    ext p
    simp [valueT]
  · have hv : ¬ VPT pivot base c v = rhsT pivot base terminal c u :=
      fun h => hy ((mem_supportT pivot base terminal c (u,v)).mpr h)
    simp only [hv, ↓reduceIte] at hc
    simp only [hy, ↓reduceIte]
    convert hc using 1
    congr 1
    ext p
    simp [valueT]


variable {C : Type*} [Fintype C]
variable (issued : C → Public F E Ch n m nq)

abbrev Output := Option (C × (URecord F nq × V F E n m nq))

def publishT (i : C) (y : UT pivot base (issued i) × V F E n m nq) :
    Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) :=
  some (i, (y.1.val,y.2))

def obsT (T : Columns F n) (hT : T ∈ typedColumns base) (i : C) (a : A) (b : B) :
    Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) :=
  if specPassT pivot base aSource bSource (issued i) bTyped then
    publishT pivot base issued i (valueT pivot base aSource bSource terminal (issued i) bTyped T hT (a,b)) else none

def lawT (joint : Columns F n → C → A × B → ℚ) (T : Columns F n) (hT : T ∈ typedColumns base)
    (o : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) : ℚ :=
  ∑ i, ∑ p, if obsT pivot base aSource bSource terminal bTyped issued T hT i p.1 p.2 = o then joint T i p else 0

/-- Witness-free issued sampler: uniform on the issued equation support at
passing challenges; all failing challenges contribute to the one none symbol. -/
def pubLawT (o : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) : ℚ :=
  ∑ i : C, (1 / (Fintype.card C:ℚ)) *
    if specPassT pivot base aSource bSource (issued i) bTyped then
      (∑ y ∈ supportT pivot base terminal (issued i), if publishT pivot base issued i y = o then (1:ℚ) else 0) /
        (supportT pivot base terminal (issued i)).card
    else if none = o then 1 else 0

/-- None has exactly the public failure mass. -/
theorem pubLawT_none :
    pubLawT pivot base aSource bSource terminal bTyped issued none =
      ∑ i : C, if specPassT pivot base aSource bSource (issued i) bTyped then 0 else
        1 / (Fintype.card C:ℚ) := by
  unfold pubLawT
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : specPassT pivot base aSource bSource (issued i) bTyped <;> simp [hp, publishT]

set_option maxHeartbeats 800000 in
theorem typed_public_sampler
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal issued T →
      ∀ i p, joint T i p = (1/(Fintype.card C:ℚ)) *
        (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal issued T) :
    lawT pivot base aSource bSource terminal bTyped issued joint T hT = pubLawT pivot base aSource bSource terminal bTyped issued := by
  funext o
  unfold lawT pubLawT
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [productLaw T hT valid]
  by_cases hp : specPassT pivot base aSource bSource (issued i) bTyped
  · simp only [obsT, hp, ↓reduceIte]
    have hu := uniform_support (valueT pivot base aSource bSource terminal (issued i) bTyped T hT)
      (supportT pivot base terminal (issued i))
      ((Triangular.coset (sMT pivot base bSource (issued i) bTyped).ker 0).card *
        (Triangular.coset ((sE pivot aSource (issued i)).prod (sL pivot aSource (issued i))).ker 0).card)
      (fun y => by
        convert typed_count pivot base aSource bSource terminal (issued i) bTyped aTyped (degree i) T hT (valid i) hp y using 1
        · congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · by_cases hy : y ∈ supportT pivot base terminal (issued i) <;> simp only [hy, ↓reduceIte])
      (fun y => if publishT pivot base issued i y = o then 1 else 0)
    rw [Fintype.card_prod, Nat.cast_mul] at hu
    rw [← hu]
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp; ring
  · simp only [obsT, hp, ↓reduceIte]
    have ha : (Fintype.card A:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hb : (Fintype.card B:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases ho : (none : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) = o
    · simp only [ho, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      field_simp
    · simp [ho]

/-- The only experiment hypotheses are product law and the terminal wire bound.
Witness validity is the specification's input domain. -/
theorem typed_field_privacy
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal issued T →
      ∀ i p, joint T i p = (1/(Fintype.card C:ℚ)) *
        (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T T' : Columns F n) (hT : T ∈ typedColumns base) (hT' : T' ∈ typedColumns base)
    (valid : specValid pivot aSource bSource terminal issued T)
    (valid' : specValid pivot aSource bSource terminal issued T') :
    lawT pivot base aSource bSource terminal bTyped issued joint T hT = lawT pivot base aSource bSource terminal bTyped issued joint T' hT' := by
  exact (typed_public_sampler pivot base aSource bSource terminal bTyped issued aTyped degree joint productLaw T hT valid).trans
    (typed_public_sampler pivot base aSource bSource terminal bTyped issued aTyped degree joint productLaw T' hT' valid').symm




/-- T-d: the top subfield restores the original carriers and guards. -/
theorem typedColumns_top : typedColumns (n:=n) (⊤ : Subfield F) = ⊤ := by
  ext C
  simp [typedColumns]

theorem UT_top : UT pivot (⊤ : Subfield F) c = (sU pivot c).range := by
  ext u
  constructor
  · rintro ⟨C,hC,rfl⟩
    exact ⟨C,rfl⟩
  · rintro ⟨C,rfl⟩
    exact ⟨C, by rw [typedColumns_top]; trivial, rfl⟩

theorem geoBase_top : geoBase (⊤ : Subfield F) c := by
  intro i s j
  trivial

theorem typingA_top (v : Full F E n m nq) : typingA (⊤ : Subfield F) v = 0 := by
  ext i s j
  exact (QuotientAddGroup.eq_zero_iff _).mpr (by trivial)

theorem VPT_top_ker : (VPT pivot (⊤ : Subfield F) c).ker = (sVP pivot c).ker := by
  ext v
  change (sVP pivot c v, typingA (⊤ : Subfield F) v.2) = 0 ↔ sVP pivot c v = 0
  rw [typingA_top]
  simp

theorem sMT_top_onto (hB : ∀ b, bSource b ∈ typedColumns (⊤ : Subfield F)) :
    Function.Surjective (sMT pivot (⊤ : Subfield F) bSource c hB) ↔
    Function.Surjective (sM pivot bSource c) := by
  have hc (b) : rangeIn pivot (⊤ : Subfield F) c (sMT pivot (⊤ : Subfield F) bSource c hB b) =
      sM pivot bSource c b := by
    apply Subtype.ext
    unfold rangeIn sMT sM fullM
    rfl
  have hi : Function.Injective (rangeIn pivot (⊤ : Subfield F) c) := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun w : (sU pivot c).range => w.val) h
  have ho : Function.Surjective (rangeIn pivot (⊤ : Subfield F) c) := by
    intro u
    refine ⟨⟨u.val, ?_⟩, ?_⟩
    · obtain ⟨C,hC⟩ := u.property
      exact ⟨C, by rw [typedColumns_top]; trivial, hC⟩
    · rfl
  constructor
  · intro h u
    obtain ⟨v,hv⟩ := ho u
    obtain ⟨b,hb⟩ := h v
    exact ⟨b, (hc b).symm.trans ((congrArg (rangeIn pivot (⊤ : Subfield F) c) hb).trans hv)⟩
  · intro h u
    obtain ⟨b,hb⟩ := h (rangeIn pivot (⊤ : Subfield F) c u)
    exact ⟨b, hi ((hc b).trans hb)⟩

theorem specPassT_top (hB : ∀ b, bSource b ∈ typedColumns (⊤ : Subfield F)) :
    specPassT pivot (⊤ : Subfield F) aSource bSource c hB ↔ specPass pivot aSource bSource c := by
  unfold specPassT specPass endGuard
  rw [VPT_top_ker, sMT_top_onto]
  simp only [geoBase_top, and_true]



/-- T-e: a non-base M original opening is excluded by the enlarged kernel. -/
theorem nonbase_not_mem_kernel (v : V F E n m nq) (i : Fin nq) (s : Fin 4) (j : Fin 10)
    (outside : mOriginals v.2 i s j ∉ base) : v ∉ (VPT pivot base c).ker := by
  exact fun h => outside ((QuotientAddGroup.eq_zero_iff _).mp
    (congrFun (congrFun (congrFun (congrArg Prod.snd h) i) s) j))


#print axioms opening_base
#print axioms geoBase_iff
#print axioms balance_typed
#print axioms aColumns_typed
#print axioms bColumns_typed
#print axioms originals_typed
#print axioms typingA_injectU
#print axioms typed_complete
#print axioms typed_support
#print axioms mem_supportT
#print axioms typed_count
#print axioms pubLawT_none
#print axioms typed_public_sampler
#print axioms typed_field_privacy
#print axioms typedColumns_top
#print axioms UT_top
#print axioms geoBase_top
#print axioms typingA_top
#print axioms VPT_top_ker
#print axioms sMT_top_onto
#print axioms specPassT_top
#print axioms nonbase_not_mem_kernel
end PTOP.TypedSpecPivot
