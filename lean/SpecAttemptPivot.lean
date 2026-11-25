import SpecAttempt
import LateRowsPivot

/-! Per-proof field specification. Guards are specification choices, not runtime
rank-check attachment. Validity is the all-mask first sumcheck boundary. -/
noncomputable section
open scoped BigOperators
namespace PTOP.SpecAttemptPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRowsPivot
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq

variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}

/- `Public` is the existing structure `PTOP.SpecAttempt.Public` (unchanged); the pivot is a
separate parameter of every definition below, not a field. -/
variable (pivot : Fin n → Bool)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
variable (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
variable (c : Public F E Ch n m nq)

def sU := fullU c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w
def sE := fullE c.order c.first pivot c.inactive c.alpha c.nodes c.w aSource
def sL := fullL c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w aSource
def sM := fullM c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w bSource
def sOffset (T : Columns F n) := fullOffset c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w T
def sN (T : Columns F n) := fullN c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w terminal c.challenge c.eta bSource T

def weights : Vec E (4*(4*m)) := fun j => ∑ i : Fin 7,
  c.kappa^i.val * c.embedding (rawVector c.order
    (functionals c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy i) j)

def sVP := fullVP (n:=n) (m:=m) (nq:=nq) c.alpha c.w c.embedding c.gamma
  (weights pivot c) c.alpha0 c.alpha1 c.kappa c.queries c.cx c.cy c.lx c.ly

def sRhs (u : (sU pivot c).range) := fullRhs (n:=n) (m:=m) (nq:=nq) c.alpha c.w
  c.embedding c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa c.queries c.cx c.cy c.lx c.ly
  terminal c.challenge c.eta u.val

/-- All public conditions used below, explicitly enumerated. -/
def geo : Prop :=
  pivot ∉ c.inactive ∧
  (∀ i s, c.node (4*(c.queries i/4)+s.val) =
    (![c.lx i,-c.lx i,-c.ly i,c.ly i] : Vec E 4) s) ∧
  (∀ i, cheb (c.embedding (c.cx i)) = c.node (c.queries i)) ∧
  (∀ i, c.lx i*c.lx i+c.ly i*c.ly i=1) ∧
  (∀ i, c.embedding (c.cx i) ≠ 0) ∧ (∀ i, c.embedding (c.cy i) ≠ 0) ∧
  (∀ i, c.lx i ≠ 0) ∧ (∀ i, c.ly i ≠ 0) ∧
  (∀ i, cheb (c.lx i) ≠ 0) ∧ (2:E) ≠ 0 ∧ (4:E) ≠ 0 ∧
  Function.Injective c.nodes

/-- The specification defines its guards by the required concrete maps. -/
def specPass : Prop := Function.Surjective (sE pivot aSource c) ∧
  Function.Surjective (sM pivot bSource c) ∧
  endGuard (sE pivot aSource c) (sL pivot aSource c) (sVP pivot c) ∧ geo pivot c

instance specPass_decidable : Decidable (specPass pivot aSource bSource c) := Classical.propDecidable _

/-- Public factorisation: this predicate has no witness/mask argument. The
returned public function gives its truth value at every complete challenge. -/
theorem specPass_public : ∃ pass : Public F E Ch n m nq → Prop,
    ∀ c, specPass pivot aSource bSource c ↔ pass c := by
  exact ⟨fun c => Function.Surjective (sE pivot aSource c) ∧
    Function.Surjective (sM pivot bSource c) ∧
    endGuard (sE pivot aSource c) (sL pivot aSource c) (sVP pivot c) ∧ geo pivot c,
    fun _ => Iff.intro (fun h => h) (fun h => h)⟩

/-- Specification validity DEFINES the first boundary for every mask/challenge.
Compiler acceptance implies this only after separate residual/unread-cell work. -/
def boundaryValid (T : Columns F n) : Prop :=
  ∀ (a : A) (b : B), cube n (fun x => terminal
    ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
      (sourceColumns pivot c.inactive aSource bSource T a b))).1) x c.challenge) = 0

/-- All public challenges of the stated experiment, with fixed public geometry
selected by `issued`. No quantification over unrelated statement geometries. -/
def specValid {C : Type*} (issued : C → Public F E Ch n m nq)
    (T : Columns F n) : Prop := ∀ i, boundaryValid pivot aSource bSource terminal (issued i) T

/-- Wire condition is on the terminal oracle for ALL columns, not a witness. -/
def terminalDegree : Prop := ∀ (C : Columns F n),
  Degree27 n c.alpha (oracle c.w (extraCoefficients c.order c.first) c.shift
    terminal c.challenge c.eta C)

abbrev V (F E : Type*) (n m nq : ℕ) := Chart F n × Full F E n m nq

def value (T : Columns F n) (p : A × B) : (sU pivot c).range × V F E n m nq :=
  (sM pivot bSource c p.2 + sOffset pivot c T, (sE pivot aSource c).prod (sL pivot aSource c) p.1 +
    sN pivot bSource terminal c T p.2)

set_option maxHeartbeats 800000 in
theorem spec_complete (degree : terminalDegree terminal c)
    (T : Columns F n) (valid : boundaryValid pivot aSource bSource terminal c T)
    (pass : specPass pivot aSource bSource c) (a : A) (b : B) :
    sVP pivot c ((value pivot aSource bSource terminal c T (a,b)).2) =
      sRhs pivot terminal c ((value pivot aSource bSource terminal c T (a,b)).1) := by
  rcases pass.2.2.2 with ⟨hz,hg,hc,hl,hcx,hcy,hlx,hly,hlz,h2,h4,hn⟩
  exact full_complete c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.lx c.ly c.nodes c.w terminal c.challenge c.eta
    aSource bSource T hz hg hc hl hcx hcy hlx hly hlz h2 h4 hn
    (fun a b => degree (sourceColumns pivot c.inactive aSource bSource T a b))
    valid a b

variable [Fintype F] [Fintype E] [Fintype A] [Fintype B]

instance range_fintype : Fintype (sU pivot c).range := Fintype.ofFinite _

/-- Public support pivot includes the public image carrier, not an ambient product. -/
def support := (Finset.univ : Finset ((sU pivot c).range × V F E n m nq)).filter
  (fun y => sVP pivot c y.2 = sRhs pivot terminal c y.1)

theorem mem_support (y : (sU pivot c).range × V F E n m nq) :
    y ∈ support pivot terminal c ↔ sVP pivot c y.2 = sRhs pivot terminal c y.1 := by
  constructor
  · intro hy
    exact (Finset.mem_filter.mp hy).2
  · intro hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩

set_option maxHeartbeats 800000 in
theorem spec_count (degree : terminalDegree terminal c)
    (T : Columns F n) (valid : boundaryValid pivot aSource bSource terminal c T)
    (pass : specPass pivot aSource bSource c) (y : (sU pivot c).range × V F E n m nq) :
    ((Finset.univ : Finset (A × B)).filter
      (fun p => value pivot aSource bSource terminal c T p = y)).card =
    if y ∈ support pivot terminal c then
      (Triangular.coset (sM pivot bSource c).ker 0).card *
      (Triangular.coset ((sE pivot aSource c).prod (sL pivot aSource c)).ker 0).card else 0 := by
  rcases y with ⟨u,v⟩
  rcases pass.2.2.2 with ⟨hz,hg,hc,hl,hcx,hcy,hlx,hly,hlz,h2,h4,hn⟩
  have count := full_end_count c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
    c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.lx c.ly
    c.nodes c.w terminal c.challenge c.eta aSource bSource T
    hz hg hc hl hcx hcy hlx hly hlz h2 h4 hn
    (fun a b => degree (sourceColumns pivot c.inactive aSource bSource T a b)) valid
    pass.1 pass.2.1 pass.2.2.1 u v
  by_cases hy : (u,v) ∈ support pivot terminal c
  · have hv := (mem_support pivot terminal c (u,v)).mp hy
    unfold sVP sRhs weights at hv
    simp only [hv, ↓reduceIte] at count
    simp only [hy, ↓reduceIte]
    unfold value sM sOffset sE sL sN fullE
    exact count
  · have hv : ¬ sVP pivot c v = sRhs pivot terminal c u :=
      fun h => hy ((mem_support pivot terminal c (u,v)).mpr h)
    unfold sVP sRhs weights at hv
    simp only [hv, ↓reduceIte] at count
    simp only [hy, ↓reduceIte]
    unfold value sM sOffset sE sL sN fullE
    exact count

/-- Constant fibres give the uniform law pivot on the specified support. -/
theorem uniform_support {S Y : Type*} [Fintype S] [Nonempty S] [Fintype Y]
    (f : S → Y) (s : Finset Y) (k : ℕ)
    (counts : ∀ y, (Finset.univ.filter (fun x => f x=y)).card = if y ∈ s then k else 0)
    (g : Y → ℚ) :
    (∑ x, g (f x)) / Fintype.card S = (∑ y ∈ s, g y) / s.card := by
  classical
  have regroup (g : Y → ℚ) : (∑ x, g (f x)) = ∑ y ∈ s, (k:ℚ)*g y := by
    calc
      _ = ∑ y : Y, ∑ x : S, if f x=y then g y else 0 := by
        rw [Finset.sum_comm]; simp
      _ = ∑ y : Y, (if y ∈ s then (k:ℚ)*g y else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, counts]
        split_ifs <;> simp
      _ = _ := by rw [← Finset.sum_filter]; simp
  have total := regroup (fun _ => 1)
  have total' : (Fintype.card S : ℚ) = (s.card:ℚ)*(k:ℚ) := by
    simpa using total
  have hs : (s.card:ℚ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at total'
    exact (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card S:ℚ) ≠ 0) total'
  have hk : (k:ℚ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at total'
    exact (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card S:ℚ) ≠ 0) total'
  rw [regroup, ← Finset.mul_sum, total']
  field_simp

variable {C : Type*} [Fintype C]
variable (issued : C → Public F E Ch n m nq)

abbrev Output := Option (C × (URecord F nq × V F E n m nq))

def publish (i : C) (y : (sU pivot (issued i)).range × V F E n m nq) :
    Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) :=
  some (i, (y.1.val,y.2))

def obs (T : Columns F n) (i : C) (a : A) (b : B) :
    Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) :=
  if specPass pivot aSource bSource (issued i) then
    publish pivot issued i (value pivot aSource bSource terminal (issued i) T (a,b)) else none

def law (joint : Columns F n → C → A × B → ℚ) (T : Columns F n)
    (o : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) : ℚ :=
  ∑ i, ∑ p, if obs pivot aSource bSource terminal issued T i p.1 p.2 = o then joint T i p else 0

/-- Witness-free issued sampler: uniform on the issued equation support pivot at
passing challenges; all failing challenges contribute to the one none symbol. -/
def pubLaw (o : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) : ℚ :=
  ∑ i : C, (1 / (Fintype.card C:ℚ)) *
    if specPass pivot aSource bSource (issued i) then
      (∑ y ∈ support pivot terminal (issued i), if publish pivot issued i y = o then (1:ℚ) else 0) /
        (support pivot terminal (issued i)).card
    else if none = o then 1 else 0

/-- None has exactly the public failure mass. -/
theorem pubLaw_none :
    pubLaw pivot aSource bSource terminal issued none =
      ∑ i : C, if specPass pivot aSource bSource (issued i) then 0 else
        1 / (Fintype.card C:ℚ) := by
  unfold pubLaw
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : specPass pivot aSource bSource (issued i) <;> simp [hp, publish]

set_option maxHeartbeats 800000 in
theorem spec_public_sampler
    (degree : ∀ i, terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, specValid pivot aSource bSource terminal issued T →
      ∀ i p, joint T i p = (1/(Fintype.card C:ℚ)) *
        (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal issued T) :
    law pivot aSource bSource terminal issued joint T = pubLaw pivot aSource bSource terminal issued := by
  funext o
  unfold law pubLaw
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [productLaw T valid]
  by_cases hp : specPass pivot aSource bSource (issued i)
  · simp only [obs, hp, ↓reduceIte]
    have hu := uniform_support (value pivot aSource bSource terminal (issued i) T)
      (support pivot terminal (issued i))
      ((Triangular.coset (sM pivot bSource (issued i)).ker 0).card *
        (Triangular.coset ((sE pivot aSource (issued i)).prod (sL pivot aSource (issued i))).ker 0).card)
      (fun y => by
        convert spec_count pivot aSource bSource terminal (issued i) (degree i) T (valid i) hp y using 1
        · congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · by_cases hy : y ∈ support pivot terminal (issued i) <;> simp only [hy, ↓reduceIte])
      (fun y => if publish pivot issued i y = o then 1 else 0)
    rw [Fintype.card_prod, Nat.cast_mul] at hu
    rw [← hu]
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp <;> ring
  · simp only [obs, hp, ↓reduceIte]
    have ha : (Fintype.card A:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hb : (Fintype.card B:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases ho : (none : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) = o
    · simp only [ho, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      field_simp
    · simp [ho]

/-- The only experiment hypotheses are product law pivot and the terminal wire bound.
Witness validity is the specification's input domain. -/
theorem spec_field_privacy
    (degree : ∀ i, terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, specValid pivot aSource bSource terminal issued T →
      ∀ i p, joint T i p = (1/(Fintype.card C:ℚ)) *
        (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T T' : Columns F n)
    (valid : specValid pivot aSource bSource terminal issued T)
    (valid' : specValid pivot aSource bSource terminal issued T') :
    law pivot aSource bSource terminal issued joint T = law pivot aSource bSource terminal issued joint T' := by
  exact (spec_public_sampler pivot aSource bSource terminal issued degree joint productLaw T valid).trans
    (spec_public_sampler pivot aSource bSource terminal issued degree joint productLaw T' valid').symm

#check @spec_field_privacy
#check @spec_public_sampler
#print axioms pubLaw_none
#print axioms specPass_public
#print axioms spec_complete
#print axioms spec_count
#print axioms uniform_support
#print axioms spec_public_sampler
#print axioms spec_field_privacy
end PTOP.SpecAttemptPivot
