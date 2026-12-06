import HistoryInert

/-! Reservation dependence at the prelude boundary. No full call congruence is
asserted here: downstream reconstructed prefixRun7 must also be transported. -/
noncomputable section
open Classical
namespace ManySpend2.Reservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open ManySpend2.HistoryInert
open PTOP.AspisPrivacyCertificate50P
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] streamCode saltsCode

def Duplicate (n : State) (s : Store) : Prop := ∃ old ∈ s, old.2 = n

def SameNonces (s t : Store) : Prop := ∀ n, Duplicate n s ↔ Duplicate n t

theorem duplicate_append (s : Store) (d n a : State) :
    Duplicate a (s ++ [(d,n)]) ↔ Duplicate a s ∨ n = a := by
  simp [Duplicate, List.mem_append]

theorem sameNonces_append (s t : Store) (h : SameNonces s t) (d n : State) :
    SameNonces (s ++ [(d,n)]) (t ++ [(d,n)]) := by
  intro a
  rw [duplicate_append, duplicate_append, h a]

theorem reserve_refusal (d n : State) (s : Store) :
    reserve d n s = none ↔ Duplicate n s := by
  unfold reserve Duplicate
  split_ifs <;> simp_all

/-- Digests, ordering and multiplicity in the old store do not affect refusal. -/
theorem reserve_only_duplicate (d n : State) (s t : Store)
    (h : Duplicate n s ↔ Duplicate n t) :
    (reserve d n s).isSome = (reserve d n t).isSome := by
  unfold reserve
  simp only [Duplicate] at h
  by_cases dup : ∃ old ∈ s, old.2 = n
  · rw [if_pos dup, if_pos (h.mp dup)]
  · rw [if_neg dup, if_neg (fun ht => dup (h.mpr ht))]
    rfl

theorem sameAsks_askAll {α β : Type} {R : α → β → Prop} (qs : List Bytes)
    (k : List State → Program Bytes State α) (l : List State → Program Bytes State β)
    (h : ∀ vs, SameAsks R (k vs) (l vs)) : SameAsks R (askAll qs k) (askAll qs l) := by
  induction qs generalizing k l with
  | nil => exact h []
  | cons q qs ih => exact .ask q (fun v => ih _ _ (fun vs => h (v :: vs)))

def SamePrelude (r t : Prelude.Result) : Prop := r.outcome = t.outcome ∧ r.trace = t.trace

/-- materialCode only carries its store to the result. Its entire question
program, outcome and trace are independent of the store. -/
theorem material_store (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) (s t : Store) :
    SameAsks SamePrelude (materialCode enc w c sec s) (materialCode enc w c sec t) := by
  unfold materialCode
  apply sameAsks_askAll
  intro mv
  refine sameAsks_bind (sameAsks_refl _) ?_
  rintro m _ rfl
  cases hm : m.value with
  | none => exact .done ⟨rfl,rfl⟩
  | some ms =>
    apply sameAsks_askAll
    intro sv
    apply sameAsks_askAll
    intro dv
    refine sameAsks_bind (sameAsks_refl _) ?_
    rintro d _ rfl
    cases hd : d.value with
    | none => exact .done ⟨rfl,rfl⟩
    | some ds =>
      refine sameAsks_bind (sameAsks_refl _) ?_
      rintro c1 _ rfl
      refine sameAsks_bind (sameAsks_refl _) ?_
      rintro c2 _ rfl
      exact .done ⟨rfl,rfl⟩

/-- At the actual prelude, one nonce predicate is sufficient, including entropy
errors and failed samplers. `available` is held fixed and never reads store. -/
theorem prelude_only_duplicate (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (s t : Store)
    (same : Duplicate coins.1 s ↔ Duplicate coins.1 t) :
    SameAsks SamePrelude (preludeCode st w coins enc available s)
      (preludeCode st w coins enc available t) := by
  unfold preludeCode
  cases hg : getSecrets coins available with
  | error os => exact .done ⟨rfl,rfl⟩
  | ok sec =>
    have hn := (get_secrets_fields50 coins available sec hg).1
    apply sameAsks_askAll
    intro pv
    apply sameAsks_askAll
    intro bv
    have hd : Duplicate sec.nonce s ↔ Duplicate sec.nonce t := by simpa only [hn] using same
    unfold reserve
    simp only [Duplicate] at hd
    by_cases dup : ∃ old ∈ s, old.2 = sec.nonce
    · rw [if_pos dup, if_pos (hd.mp dup)]
      exact .done ⟨rfl,rfl⟩
    · rw [if_neg dup, if_neg (fun h => dup (hd.mpr h))]
      refine sameAsks_bind (material_store enc w _ sec _ _) ?_
      intro a b hab
      exact .done ⟨hab.1, congrArg (fun es => _ ++ es) hab.2⟩

/-- The seed-map store is overwritten. Availability is an input field, never a
function of the threaded reservation store. -/
theorem attemptData_store_available (data : Nat → AttemptData) (k : Nat) (s : Store) :
    (attemptData7 data k s).store = s ∧
    (attemptData7 data k s).available = (data k).available ∧
    (attemptData7 data k s).coins = (data k).coins := ⟨rfl,rfl,rfl⟩

#print axioms reserve_refusal
#print axioms reserve_only_duplicate
#print axioms sameNonces_append
#print axioms material_store
#print axioms prelude_only_duplicate
#print axioms attemptData_store_available
end ManySpend2.Reservation
