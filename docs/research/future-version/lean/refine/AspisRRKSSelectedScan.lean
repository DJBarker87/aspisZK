import AspisRRFixedSelectedCap
import AspisChargedHitMass40

/-! Canonical KS scan sites. The gate is exactly decoderFirstWeight's gate
(AspisWeightedFirstRead:207-213), not the final parsed proof's selection.
All deterministic identities below hold for programmed logs as well. They
assert no uniform law for a programmed interpreter. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSSelectedScan
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1.DecodedFirstReadUnionBound AspisPerStep.WeightedFirstRead
attribute [local instance] Classical.propDecidable

/-- Data at an actual potential first-hit start, before its answer. -/
structure Site (I A : Type) where
  index : Nat
  before : Table I A
  address : I
  answer : A
  rest : List (I × A)

variable {X M C I A Y : Type} [DecidableEq I]

/-- Exactly the successful fresh starts counted by the KS library. -/
def scan (dec : Dec X M C I A Y) :
    Nat → Table I A → List (I × A) → List (Site I A)
  | _, _, [] => []
  | n, t, (a,v)::rest =>
    (if t a = none ∧ dec a t ≠ none then [⟨n,t,a,v,rest⟩] else []) ++
      scan dec (n+1) (put t a v) rest

def selected (dec : Dec X M C I A Y) (t : Table I A)
    (log : List (I × A)) : Finset Nat :=
  ((scan dec 0 t log).map Site.index).toFinset

/-- The selected ledger IS the KS first-weight, for every chronological log. -/
theorem ledger_eq (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ)
    (n : Nat) (t : Table I A) (log : List (I × A)) :
    ((scan dec n t log).map (fun s => wt s.address s.before)).sum =
      decoderFirstWeight dec wt t log := by
  induction log generalizing n t with
  | nil => rfl
  | cons av rest ih =>
    rcases av with ⟨a,v⟩
    simp only [scan, List.map_append, List.sum_append, decoderFirstWeight]
    rw [ih]
    split_ifs <;> simp

theorem count_eq (dec : Dec X M C I A Y) (n : Nat)
    (t : Table I A) (log : List (I × A)) :
    (scan dec n t log).length = decoderFirstReads dec t log := by
  induction log generalizing n t with
  | nil => rfl
  | cons av rest ih =>
    rcases av with ⟨a,v⟩
    simp only [scan, List.length_append, decoderFirstReads]
    rw [ih]
    split_ifs <;> rfl

/-- The suffix and before-table are retained, so this is the actual KS
classifier test, including completion by bfollow, not merely a decode test. -/
def siteHit [Inhabited A] (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (s : Site I A) : Prop :=
  ∃ own pend g P m c, dec s.address s.before = some (own,pend,g) ∧
    bfollow g ((s.address,s.answer)::s.rest) own pend s.before = some (P,m,c) ∧
    bad P m s.before c

/-- Exact classifier coverage: each first hit, and only a first hit, is
witnessed by one of the KS scan's own selected sites. No probability premise. -/
theorem hit_iff [Inhabited A] (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop)
    (n : Nat) (t : Table I A) (log : List (I × A)) :
    hitsChain3 dec bad t log ↔ ∃ s ∈ scan dec n t log, siteHit dec bad s := by
  induction log generalizing n t with
  | nil => simp [hitsChain3, scan]
  | cons av rest ih =>
    rcases av with ⟨a,v⟩
    rw [hitsChain3, scan]
    constructor
    · rintro (⟨fresh,own,pend,g,P,m,c,decoded,follow,badHit⟩ | tail)
      · have gate : t a = none ∧ dec a t ≠ none :=
          ⟨fresh, by rw [decoded]; exact Option.some_ne_none _⟩
        refine ⟨⟨n,t,a,v,rest⟩, ?_, own,pend,g,P,m,c,decoded,follow,badHit⟩
        simp [gate]
      · obtain ⟨s,member,hit⟩ := (ih (n+1) (put t a v)).mp tail
        exact ⟨s, List.mem_append_right _ member, hit⟩
    · rintro ⟨s,member,hit⟩
      rcases List.mem_append.mp member with head | tail
      · split_ifs at head with gate
        · have eq := List.mem_singleton.mp head
          subst s
          exact Or.inl ⟨gate.1,hit⟩
        · simp at head
      · exact Or.inr ((ih (n+1) (put t a v)).mpr ⟨s,tail,hit⟩)

/-- Applies in particular to any reached programmed interpreter log: no
consistency, uniformity, or source-attachment hypothesis is smuggled in. -/
theorem interpreter_hit_iff [Inhabited A] {O : Type}
    (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop)
    (program : Program I A O) (H : I → A) (t : Table I A) :
    hitsChain3 dec bad t (eval H program).1 ↔
      ∃ s ∈ scan dec 0 t (eval H program).1, siteHit dec bad s :=
  hit_iff dec bad 0 t _

/-- Exact library prefix-hit observable, with its original recovered log.
The statement is pointwise, so it is valid under ANY law on full runs. -/
theorem ks_prefix_hit_iff (cls : AspisRec40.HitMass.Classifier)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (P : AspisR1.OraclePortStoredExperimentC4.Prover)
    (r : AspisR1.RawCutProverCompiler.RunView) :
    AspisRec40.HitMass.prefixHit cls D P r ↔
      ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable
        (AspisRec40.HitMass.recovered D P r).1,
        siteHit AspisRows40.FinalStarts.decFinal cls s :=
  hit_iff _ _ _ _ _

/-- Exact chronological location and before-table of every selected site. -/
theorem scan_spec (dec : Dec X M C I A Y) (n : Nat) (t : Table I A)
    (log : List (I × A)) (s : Site I A) (member : s ∈ scan dec n t log) :
    ∃ pre, log = pre ++ (s.address,s.answer)::s.rest ∧
      s.index = n + pre.length ∧ s.before = applyTrace t pre ∧
      s.before s.address = none ∧ dec s.address s.before ≠ none := by
  induction log generalizing n t with
  | nil => simp [scan] at member
  | cons av rest ih =>
    rcases av with ⟨a,v⟩
    rw [scan] at member
    rcases List.mem_append.mp member with head | tail
    · split_ifs at head with gate
      · have eq := List.mem_singleton.mp head
        subst s
        exact ⟨[],rfl,by simp,rfl,gate⟩
      · simp at head
    · obtain ⟨pre,eq,idx,tab,gate⟩ := ih (n+1) (put t a v) tail
      refine ⟨(a,v)::pre, ?_, ?_, ?_, gate⟩
      · simp only [List.cons_append, eq]
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using idx
      · exact tab

#check @scan_spec
#print axioms scan_spec
#check @ledger_eq
#print axioms ledger_eq
#check @count_eq
#print axioms count_eq
#check @hit_iff
#print axioms hit_iff
#check @interpreter_hit_iff
#print axioms interpreter_hit_iff
#check @ks_prefix_hit_iff
#print axioms ks_prefix_hit_iff
end AspisRR.KSSelectedScan
end
