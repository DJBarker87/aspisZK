import Init.Data.List.OfFn
import Lean.Elab.Tactic.Omega

/-! Finite counting model: no rational normalization or source axioms.
An accepted alphabet A and rejected alphabet R partition the candidate
alphabet. First-success tapes decompose into a rejected prefix, one accepted
value, and an arbitrary suffix. All counts below are symbolic. -/
namespace PTOP.MaskSampler

/-- Minimal equivalence interface: two explicit mutually inverse maps.
Kept local so the standalone target needs only Lean's core library. -/
structure Equiv (X Y : Type) where
  toFun : X → Y
  invFun : Y → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

infix:25 " ≃ " => Equiv

def Equiv.symm {X Y : Type} (e : X ≃ Y) : Y ≃ X :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

def Equiv.trans {X Y Z : Type} (e : X ≃ Y) (f : Y ≃ Z) : X ≃ Z where
  toFun := fun x => f.toFun (e.toFun x)
  invFun := fun z => e.invFun (f.invFun z)
  left_inv := fun x => by rw [f.left_inv, e.left_inv]
  right_inv := fun z => by rw [e.right_inv, f.right_inv]

/-- Candidate tuple including the unused suffix after early success. -/
def Tape (A R : Type) (k : Nat) := {xs : List (Sum A R) // xs.length = k}

/-- Canonical successful tape: rejected prefix, accepted value, unused suffix. -/
def SuccessSkeleton (A R : Type) (k : Nat) :=
  {s : List R × List (Sum A R) // s.1.length + 1 + s.2.length = k}

def splitList {A R : Type} : List (Sum A R) →
    Sum (List R) (List R × A × List (Sum A R))
  | [] => .inl []
  | .inl a :: xs => .inr ([], a, xs)
  | .inr r :: xs => match splitList xs with
    | .inl rs => .inl (r :: rs)
    | .inr (rs, a, rest) => .inr (r :: rs, a, rest)

def joinList {A R : Type} :
    Sum (List R) (List R × A × List (Sum A R)) → List (Sum A R)
  | .inl rs => rs.map Sum.inr
  | .inr (rs, a, rest) => rs.map Sum.inr ++ .inl a :: rest

theorem join_split {A R : Type} (xs : List (Sum A R)) :
    joinList (splitList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    cases h with
    | inl a => rfl
    | inr r =>
      cases hs : splitList xs with
      | inl rs => simpa [splitList, hs, joinList] using congrArg (List.cons (.inr r)) ih
      | inr s =>
        rcases s with ⟨rs, a, rest⟩
        simpa [splitList, hs, joinList] using congrArg (List.cons (.inr r)) ih

theorem split_rejected {A R : Type} (rs : List R) :
    splitList (A := A) (rs.map Sum.inr) = .inl rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [splitList, ih]

theorem split_accepted {A R : Type} (rs : List R) (a : A)
    (rest : List (Sum A R)) :
    splitList (rs.map Sum.inr ++ .inl a :: rest) = .inr (rs, a, rest) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [splitList, ih]

theorem split_join {A R : Type}
    (t : Sum (List R) (List R × A × List (Sum A R))) :
    splitList (joinList t) = t := by
  cases t with
  | inl rs => exact split_rejected rs
  | inr s => rcases s with ⟨rs, a, rest⟩; exact split_accepted rs a rest

def CanonicalTape (A R : Type) (k : Nat) := SuccessSkeleton A R k × A

/-- Canonical success objects really are length-k full candidate tuples. -/
def realizeSuccess {A R : Type} {k : Nat} (s : CanonicalTape A R k) : Tape A R k :=
  ⟨joinList (.inr (s.1.val.1, s.2, s.1.val.2)), by
    simpa [joinList, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using s.1.property⟩

theorem tape_partition {A R : Type} {k : Nat} (t : Tape A R k) :
    (∃ rs : List R, t.val = rs.map Sum.inr ∧ rs.length = k) ∨
    (∃ s : CanonicalTape A R k, t.val = (realizeSuccess s).val) := by
  have hj := join_split t.val
  cases hs : splitList t.val with
  | inl rs =>
    left
    have he : rs.map (Sum.inr (α := A)) = t.val := by simpa [hs, joinList] using hj
    exact ⟨rs, he.symm, by simpa using (congrArg List.length he).trans t.property⟩
  | inr s =>
    rcases s with ⟨rs, a, rest⟩
    right
    have he : rs.map Sum.inr ++ .inl a :: rest = t.val := by
      simpa [hs, joinList] using hj
    have hl : rs.length + 1 + rest.length = k := by
      have hh := (congrArg List.length he).trans t.property
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    exact ⟨(⟨(rs, rest), hl⟩, a), he.symm⟩

/-- Symbolic geometric polynomial only; no tape-cardinality claim. -/
def successPolynomial (N r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => N^k + r * successPolynomial N r k

def failureCount (r k : Nat) : Nat := r^k

/-- Geometric polynomial identity, not an asserted tape-cardinality formula.
The actual tape partition is tape_partition; its fibre maps are below. -/
theorem rejection_partition (p r k : Nat) :
    p * successPolynomial (p+r) r k + failureCount r k = (p+r)^k := by
  induction k with
  | zero => simp [successPolynomial, failureCount]
  | succ k ih =>
    simp only [successPolynomial, failureCount, Nat.pow_succ] at *
    calc
      _ = p*(p+r)^k + r*(p*successPolynomial (p+r) r k + r^k) := by
        simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
          Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = (p+r)^k*(p+r) := by rw [ih]; simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm]

theorem rejection_partition_N (N p k : Nat) (hp : p ≤ N) :
    p * successPolynomial N (N-p) k + (N-p)^k = N^k := by
  have h := rejection_partition p (N-p) k
  simpa [Nat.add_sub_of_le hp, failureCount] using h

/-- Union bound for n independent sampler slices, in integer counts.
S=successful single-slice count, E=failed count, T=S+E. Dividing by T^(n+1)
gives failure ≤ (n+1)*E/T. This form avoids truncated exponents at n=0. -/
theorem union_count (S E n : Nat) :
    (S+E)^(n+1) ≤ S^(n+1) + (n+1)*E*(S+E)^n := by
  induction n with
  | zero => simp [Nat.pow_one]
  | succ n ih =>
    have hs : S^(n+1) ≤ (S+E)^(n+1) := Nat.pow_le_pow_left (by omega) _
    have he : S^(n+1)*E ≤ E*(S+E)^(n+1) := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left E hs
    calc
      _ = (S+E)^(n+1)*(S+E) := Nat.pow_succ _ _
      _ ≤ (S^(n+1)+(n+1)*E*(S+E)^n)*(S+E) :=
        Nat.mul_le_mul_right _ ih
      _ = S^(n+1+1) + (n+1)*E*(S+E)^(n+1) + S^(n+1)*E := by
        simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ ≤ S^(n+1+1) + (n+1)*E*(S+E)^(n+1) + E*(S+E)^(n+1) :=
        Nat.add_le_add_left he _
      _ = _ := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        <;> omega

/-- Uniform on the image: the physical encoding keeps all free coordinates
and appends its determined cells; witness offsets may enter determined. -/
def balancing {X Y : Type} (d : X → Y) (x : X) : X × Y := (x, d x)

theorem balancing_injective {X Y : Type} (d : X → Y) :
    Function.Injective (balancing d) := by
  intro x y h
  exact congrArg Prod.fst h

def SamplerExhausted {I F : Type} (out : I → Option F) : Prop :=
  ∃ i, out i = none

def SeedCollision {S : Type} (seeds : Fin 16 → S) : Prop :=
  ¬ Function.Injective seeds

/-- Finite counting measure; repeated sample entries represent equal-weight
atoms with multiplicity. No probabilistic axiom is needed for a union bound. -/
def eventCount {Ω : Type} : List Ω → (Ω → Bool) → Nat
  | [], _ => 0
  | x::xs, e => (if e x then 1 else 0) + eventCount xs e

def unionEvent {Ω : Type} : List (Ω → Bool) → Ω → Bool
  | [], _ => false
  | e::es, x => e x || unionEvent es x

theorem event_union {Ω : Type} (xs : List Ω) (a b : Ω → Bool) :
    eventCount xs (fun x => a x || b x) ≤ eventCount xs a + eventCount xs b := by
  induction xs with
  | nil => simp [eventCount]
  | cons x xs ih =>
    cases ha : a x <;> cases hb : b x <;>
      simp [eventCount, ha, hb] at * <;> omega

theorem event_budget {Ω : Type} (xs : List Ω) (es : List (Ω → Bool))
    (B : Nat) (hb : ∀ e ∈ es, eventCount xs e ≤ B) :
    eventCount xs (unionEvent es) ≤ es.length * B := by
  induction es with
  | nil =>
    have hz : eventCount xs (fun _ => false) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simpa [eventCount] using ih
    simpa [unionEvent] using Nat.le_of_eq hz
  | cons e es ih =>
    have hh := hb e (by simp)
    have ht := ih (fun f hf => hb f (by simp [hf]))
    have hu := event_union xs e (unionEvent es)
    simp only [unionEvent, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Pair-collision union loss. In an ideal N-element answer space each
pair's equality count is at most total/N. With ≤120 pairs this gives the
per-proof bound 120/N, instantiated N=2^256 without normalizing it. -/
theorem seed_collision_budget {Ω : Type} (xs : List Ω)
    (pairs : List (Ω → Bool)) (hsize : pairs.length ≤ 120)
    (B : Nat) (hpair : ∀ e ∈ pairs, eventCount xs e ≤ B) :
    eventCount xs (unionEvent pairs) ≤ 120 * B :=
  Nat.le_trans (event_budget xs pairs B hpair) (Nat.mul_le_mul_right B hsize)

/-- Symbolic integer budget identity with e=r^k and T=(p+r)^k.
Instantiating a probability bound additionally requires a counting measure
and a source-to-tape attachment; neither is asserted by this inequality. -/
theorem sampler_failure_budget (p r k n : Nat) :
    ((p+r)^k)^(n+1) ≤
      (p * successPolynomial (p+r) r k)^(n+1) +
      (n+1)*r^k*((p+r)^k)^n := by
  have ht := rejection_partition p r k
  simp only [failureCount] at ht
  have hu := union_count (p * successPolynomial (p+r) r k) (r^k) n
  simpa [ht] using hu

theorem per_attempt_failure_budget (p r k : Nat) :
    ((p+r)^k)^25471 ≤ (p * successPolynomial (p+r) r k)^25471 +
      25471*r^k*((p+r)^k)^25470 := sampler_failure_budget p r k 25470

/-- No huge power is reduced: the candidate denominator is 2^(b*k). -/
theorem candidate_denominator (b k : Nat) :
    ((2^b)^k : Nat) = 2^(b*k) := (Nat.pow_mul 2 b k).symm

theorem mask_denominator : ((2^31)^16 : Nat) = 2^496 := by
  exact candidate_denominator 31 16

/-- Per-proof seed bound in cross-multiplied integer form. B*N ≤ total
is the per-pair ideal-answer equality atom, N=2^256 in the application. -/
theorem seed_collision_scaled {Ω : Type} (xs : List Ω)
    (pairs : List (Ω → Bool)) (hsize : pairs.length ≤ 120)
    (B N total : Nat) (hpair : ∀ e ∈ pairs, eventCount xs e ≤ B)
    (hatom : B*N ≤ total) :
    eventCount xs (unionEvent pairs)*N ≤ 120*total := by
  have hu := Nat.mul_le_mul_right N (seed_collision_budget xs pairs hsize B hpair)
  have ha := Nat.mul_le_mul_left 120 hatom
  exact Nat.le_trans hu (by simpa [Nat.mul_assoc] using ha)

/-- Full derived seed and counter are injective addresses off SeedCollision.
Domain tags provide a further disjoint component for the two expansions. -/
def expansionAddress {S : Type} (seeds : Fin 16 → S)
    (site : Fin 16 × Nat) : S × Nat := (seeds site.1, site.2)

theorem expansion_fresh {S : Type} (seeds : Fin 16 → S)
    (off : ¬ SeedCollision seeds) : Function.Injective (expansionAddress seeds) := by
  have hi : Function.Injective seeds := Classical.byContradiction off
  intro x y h
  apply Prod.ext
  · exact hi (congrArg (fun z : S × Nat => z.1) h)
  · exact congrArg (fun z : S × Nat => z.2) h

/-- A pair equality has exactly one free seed, rather than two. Its
count is N times the other coordinates' count, out of N*N times that count. -/
def diagonalInsert {A : Type} (a : A) : {z : A × A // z.1 = z.2} := ⟨(a,a), rfl⟩

theorem diagonal_fibre {A : Type} (z : {z : A × A // z.1 = z.2}) :
    diagonalInsert z.val.1 = z := by
  rcases z with ⟨⟨a,b⟩, h⟩
  cases h
  rfl

theorem seed_pair_atom (N rest : Nat) : (N*rest)*N = (N*N)*rest := by
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem collision_pairs {S : Type} (seeds : Fin 16 → S) :
    SeedCollision seeds ↔ ∃ i j, i ≠ j ∧ seeds i = seeds j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro i j he
    apply Classical.byContradiction
    intro hij
    exact hn ⟨i,j,hij,he⟩
  · intro ⟨i,j,hij,he⟩ hi
    exact hij (hi he)

/- Source attachments, open: not proved here
1. Candidate extraction: PH:661-679; PE:1016-1037 (LE32, mask, threshold).
2. Tries: PH:682-686; PE:1040-1044 (16 candidates).
3. Stream layout: FH:48-49,325-350; PH:767-947; PE:880-896.
4. Domains and counters: PH:45-46,641-669,2962-2963; PE:68,995-1027,2491-2492.
5. Derivation inputs distinct: PH:714-722; PE:636-641,868-877,1123-1128.
6. Overwrite positions: PH:316-378,1163-1172,1273-1291; PE:890-896.
7. Root nonzero: PE:347-406; PH:714-715 (derived seeds not zero-rejected).
-/

theorem carrier_inventory : 18414+7023=25437 ∧ 25437+34=25471 ∧
    16*15/2=120 := by omega

/-- Actual first-accept output, including exhaustion and the unused suffix. -/
def out {A R : Type} {k : Nat} (t : Tape A R k) : Option A :=
  match splitList t.val with
  | .inl _ => none
  | .inr (_, a, _) => some a

theorem split_length {A R : Type} {k : Nat} (t : Tape A R k) :
    match splitList t.val with
    | .inl rs => rs.length = k
    | .inr (rs, _, rest) => rs.length + 1 + rest.length = k := by
  have h := (congrArg List.length (join_split t.val)).trans t.property
  cases hs : splitList t.val with
  | inl rs => simpa [hs, joinList] using h
  | inr s =>
    rcases s with ⟨rs, a, rest⟩
    simpa [hs, joinList, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def erasedParts {A R : Type} (xs : List (Sum A R)) : List R × List (Sum A R) :=
  match splitList xs with
  | .inl _ => ([], [])
  | .inr (rs, _, rest) => (rs, rest)

/-- Erase the first accepted value from an actual full tape. -/
def fibreErase {A R : Type} {k : Nat} (a : A)
    (t : {t : Tape A R k // out t = some a}) : SuccessSkeleton A R k :=
  ⟨erasedParts t.val.val, by
    have h := t.property
    have hl := split_length t.val
    cases hs : splitList t.val.val with
    | inl rs => simp [out, hs] at h
    | inr s => rcases s with ⟨rs, v, rest⟩; simpa [erasedParts, hs] using hl⟩

def fibreInsert {A R : Type} {k : Nat} (a : A)
    (s : SuccessSkeleton A R k) : {t : Tape A R k // out t = some a} :=
  ⟨realizeSuccess (s, a), by simp [out, realizeSuccess, joinList, split_accepted]⟩

theorem fibreErase_insert {A R : Type} {k : Nat} (a : A)
    (s : SuccessSkeleton A R k) : fibreErase a (fibreInsert a s) = s := by
  apply Subtype.ext
  simp [fibreErase, erasedParts, fibreInsert, realizeSuccess, joinList, split_accepted]

theorem fibreInsert_erase {A R : Type} {k : Nat} (a : A)
    (t : {t : Tape A R k // out t = some a}) : fibreInsert a (fibreErase a t) = t := by
  have h := t.property
  have hj := join_split t.val.val
  apply Subtype.ext
  apply Subtype.ext
  cases hs : splitList t.val.val with
  | inl rs => simp [out, hs] at h
  | inr s =>
    rcases s with ⟨rs, v, rest⟩
    have hv : v = a := by simpa [out, hs] using h
    subst v
    simpa [fibreInsert, fibreErase, erasedParts, hs, realizeSuccess, joinList] using hj

def fibreEquiv {A R : Type} {k : Nat} (a : A) :
    {t : Tape A R k // out t = some a} ≃ SuccessSkeleton A R k where
  toFun := fibreErase a
  invFun := fibreInsert a
  left_inv := fibreInsert_erase a
  right_inv := fibreErase_insert a

/-- Different actual accepted-output fibres share one value-independent skeleton. -/
def rejection_equal {A R : Type} {k : Nat} (a b : A) :
    {t : Tape A R k // out t = some a} ≃ {t : Tape A R k // out t = some b} :=
  (fibreEquiv a).trans (fibreEquiv b).symm

def rejectedParts {A R : Type} (xs : List (Sum A R)) : List R :=
  match splitList xs with
  | .inl rs => rs
  | .inr _ => []

def rejectedErase {A R : Type} {k : Nat}
    (t : {t : Tape A R k // out t = none}) : {rs : List R // rs.length = k} :=
  ⟨rejectedParts t.val.val, by
    have h := t.property
    have hl := split_length t.val
    cases hs : splitList t.val.val with
    | inl rs => simpa [rejectedParts, hs] using hl
    | inr s => rcases s with ⟨rs, v, rest⟩; simp [out, hs] at h⟩

def rejectedInsert {A R : Type} {k : Nat} (rs : {rs : List R // rs.length = k}) :
    {t : Tape A R k // out t = none} :=
  ⟨⟨rs.val.map Sum.inr, by simpa using rs.property⟩,
    by simp [out, split_rejected]⟩

theorem rejectedErase_insert {A R : Type} {k : Nat}
    (rs : {rs : List R // rs.length = k}) :
    rejectedErase (rejectedInsert (A := A) rs) = rs := by
  apply Subtype.ext
  simp [rejectedErase, rejectedParts, rejectedInsert, split_rejected]

theorem rejectedInsert_erase {A R : Type} {k : Nat}
    (t : {t : Tape A R k // out t = none}) : rejectedInsert (rejectedErase t) = t := by
  have h := t.property
  have hj := join_split t.val.val
  apply Subtype.ext
  apply Subtype.ext
  cases hs : splitList t.val.val with
  | inl rs => simpa [rejectedInsert, rejectedErase, rejectedParts, hs, joinList] using hj
  | inr s => rcases s with ⟨rs, v, rest⟩; simp [out, hs] at h

/-- Exhaustion is precisely a full vector of rejected candidates. -/
def rejection_failure {A R : Type} {k : Nat} :
    {t : Tape A R k // out t = none} ≃ (Fin k → R) :=
  (show {t : Tape A R k // out t = none} ≃ {rs : List R // rs.length = k} from
    { toFun := rejectedErase, invFun := rejectedInsert,
      left_inv := rejectedInsert_erase, right_inv := rejectedErase_insert }).trans
    { toFun := fun rs i => rs.val[i.val]'(by omega)
      invFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
      left_inv := by
        intro rs
        apply Subtype.ext
        apply List.ext_getElem
        · simp [rs.property]
        · intro i h₁ h₂
          simp
      right_inv := by intro f; funext i; simp }

/-- Successful tapes retain their actual full input, rather than a canonical output pair. -/
def SuccessfulTape (A R : Type) (k : Nat) := {t : Tape A R k // (out t).isSome}

def successOutput {A R : Type} {k : Nat} (t : SuccessfulTape A R k) : A :=
  (out t.val).get t.property

theorem successOutput_spec {A R : Type} {k : Nat} (t : SuccessfulTape A R k) :
    out t.val = some (successOutput t) := by
  simp [successOutput]

def FreeOutput {A R I J : Type} {k : Nat}
    (t : Sum I J → SuccessfulTape A R k) : I → A :=
  fun i => successOutput (t (.inl i))

def ProductSkeleton (A R I J : Type) (k : Nat) :=
  (I → SuccessSkeleton A R k) × (J → SuccessfulTape A R k)

def productErase {A R I J : Type} {k : Nat} (x : I → A)
    (t : {t : Sum I J → SuccessfulTape A R k // FreeOutput t = x}) :
    ProductSkeleton A R I J k :=
  (fun i => fibreErase (x i) ⟨(t.val (.inl i)).val,
      (successOutput_spec _).trans (congrArg some (congrFun t.property i))⟩,
   fun j => t.val (.inr j))

def productInsert {A R I J : Type} {k : Nat} (x : I → A)
    (s : ProductSkeleton A R I J k) :
    {t : Sum I J → SuccessfulTape A R k // FreeOutput t = x} := by
  let t : Sum I J → SuccessfulTape A R k := fun ij => match ij with
    | .inl i => ⟨(fibreInsert (x i) (s.1 i)).val, by
        rw [(fibreInsert (x i) (s.1 i)).property]; rfl⟩
    | .inr j => s.2 j
  refine ⟨t, ?_⟩
  funext i
  simp [FreeOutput, t, successOutput, (fibreInsert (x i) (s.1 i)).property]

theorem productErase_insert {A R I J : Type} {k : Nat} (x : I → A)
    (s : ProductSkeleton A R I J k) : productErase x (productInsert x s) = s := by
  apply Prod.ext
  · funext i
    exact fibreErase_insert (x i) (s.1 i)
  · rfl

theorem productInsert_erase {A R I J : Type} {k : Nat} (x : I → A)
    (t : {t : Sum I J → SuccessfulTape A R k // FreeOutput t = x}) :
    productInsert x (productErase x t) = t := by
  apply Subtype.ext
  funext ij
  cases ij with
  | inl i =>
    have h := fibreInsert_erase (x i)
      ⟨(t.val (.inl i)).val,
        (successOutput_spec _).trans (congrArg some (congrFun t.property i))⟩
    have hh := congrArg (fun z : {u : Tape A R k // out u = some (x i)} => z.val) h
    exact Subtype.ext hh
  | inr j => rfl

def productFibreEquiv {A R I J : Type} {k : Nat} (x : I → A) :
    {t : Sum I J → SuccessfulTape A R k // FreeOutput t = x} ≃
      ProductSkeleton A R I J k where
  toFun := productErase x
  invFun := productInsert x
  left_inv := productInsert_erase x
  right_inv := productErase_insert x

/-- Joint fibres of actual successful tapes; deleted coordinates retain whole tapes. -/
def product_uniform {A R I J : Type} {k : Nat} (x y : I → A) :
    {t : Sum I J → SuccessfulTape A R k // FreeOutput t = x} ≃
    {t : Sum I J → SuccessfulTape A R k // FreeOutput t = y} :=
  (productFibreEquiv x).trans (productFibreEquiv y).symm

/-- Eight-attempt instance; source attachments and seed freshness are separate. -/
def attempt_level {A R : Type} (x y : (Fin 8 × Fin 25437) → A) :
    {t : Sum (Fin 8 × Fin 25437) (Fin 8 × Fin 34) → SuccessfulTape A R 16 //
      FreeOutput t = x} ≃
    {t : Sum (Fin 8 × Fin 25437) (Fin 8 × Fin 34) → SuccessfulTape A R 16 //
      FreeOutput t = y} := product_uniform x y

/-- Structured oracle inputs: byte-concatenation refinement remains a source attachment. -/
def oracleAddress {S : Type} (domains : Bool → String) (seeds : Fin 16 → S)
    (site : Bool × Fin 16 × Nat) : String × S × Nat :=
  (domains site.1, seeds site.2.1, site.2.2)

theorem oracleAddress_injective {S : Type} (domains : Bool → String)
    (hd : domains false ≠ domains true) (seeds : Fin 16 → S)
    (off : ¬ SeedCollision seeds) : Function.Injective (oracleAddress domains seeds) := by
  have hi : Function.Injective seeds := Classical.byContradiction off
  have hd' : Function.Injective domains := by
    intro a b h
    cases a <;> cases b <;> simp_all
  intro x y h
  apply Prod.ext
  · exact hd' (congrArg Prod.fst h)
  · apply Prod.ext
    · exact hi (congrArg (fun z => z.2.1) h)
    · exact congrArg (fun z => z.2.2) h

#print axioms join_split
#print axioms split_rejected
#print axioms split_accepted
#print axioms split_join
#print axioms tape_partition
#print axioms rejection_partition
#print axioms rejection_partition_N
#print axioms union_count
#print axioms balancing_injective
#print axioms event_union
#print axioms event_budget
#print axioms seed_collision_budget
#print axioms sampler_failure_budget
#print axioms per_attempt_failure_budget
#print axioms candidate_denominator
#print axioms mask_denominator
#print axioms seed_collision_scaled
#print axioms expansion_fresh
#print axioms diagonal_fibre
#print axioms seed_pair_atom
#print axioms collision_pairs
#print axioms carrier_inventory
#print axioms split_length
#print axioms fibreErase_insert
#print axioms fibreInsert_erase
#print axioms rejectedErase_insert
#print axioms rejectedInsert_erase
#print axioms successOutput_spec
#print axioms productErase_insert
#print axioms productInsert_erase
#print axioms oracleAddress_injective
#print axioms fibreEquiv
#print axioms rejection_equal
#print axioms rejection_failure
#print axioms productFibreEquiv
#print axioms product_uniform
#print axioms attempt_level
end PTOP.MaskSampler
