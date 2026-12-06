import ReservationLocalCore

/-! Restriction of ReservationState to SameAt. The prelude tests one key;
material and semantic code merely thread the restricted relation. -/
noncomputable section
open Classical
namespace ManySpend.LocalReservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open ManySpend2.HistoryInert ManySpend2.Reservation
open PTOP.AspisPrivacyCertificate50P
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] streamCode saltsCode

variable (keys : State → Prop)

def PreludeState (r t : Prelude.Result) : Prop := SamePrelude r t ∧ SameAt keys r.store t.store

theorem material_store_state (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) (s t : Store) (sameStore : SameAt keys s t) :
    SameAsks (PreludeState keys) (materialCode enc w c sec s) (materialCode enc w c sec t) := by
  unfold materialCode
  apply sameAsks_askAll
  intro mv
  refine sameAsks_bind (sameAsks_refl _) ?_
  rintro m _ rfl
  cases hm : m.value with
  | none => exact .done ⟨⟨rfl,rfl⟩,sameStore⟩
  | some ms =>
    apply sameAsks_askAll
    intro sv
    apply sameAsks_askAll
    intro dv
    refine sameAsks_bind (sameAsks_refl _) ?_
    rintro d _ rfl
    cases hd : d.value with
    | none => exact .done ⟨⟨rfl,rfl⟩,sameStore⟩
    | some ds =>
      refine sameAsks_bind (sameAsks_refl _) ?_
      rintro c1 _ rfl
      refine sameAsks_bind (sameAsks_refl _) ?_
      rintro c2 _ rfl
      exact .done ⟨⟨rfl,rfl⟩,sameStore⟩

/-- At the actual prelude, one nonce predicate is sufficient, including entropy
errors and failed samplers. `available` is held fixed and never reads store. -/
theorem prelude_store_state (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (s t : Store)
    (sameStore : SameAt keys s t) (key : keys coins.1) :
    SameAsks (PreludeState keys) (preludeCode st w coins enc available s)
      (preludeCode st w coins enc available t) := by
  unfold preludeCode
  cases hg : getSecrets coins available with
  | error os => exact .done ⟨⟨rfl,rfl⟩,sameStore⟩
  | ok sec =>
    have hn := (get_secrets_fields50 coins available sec hg).1
    apply sameAsks_askAll
    intro pv
    apply sameAsks_askAll
    intro bv
    have hd : Duplicate sec.nonce s ↔ Duplicate sec.nonce t := by simpa only [hn] using sameStore coins.1 key
    unfold reserve
    simp only [Duplicate] at hd
    by_cases dup : ∃ old ∈ s, old.2 = sec.nonce
    · rw [if_pos dup, if_pos (hd.mp dup)]
      exact .done ⟨⟨rfl,rfl⟩,sameStore⟩
    · rw [if_neg dup, if_neg (fun h => dup (hd.mpr h))]
      refine sameAsks_bind (material_store_state keys enc w _ sec _ _ (sameAt_append keys s t sameStore _ _)) ?_
      intro a b hab
      exact .done ⟨⟨hab.1.1, congrArg (fun es => _ ++ es) hab.1.2⟩,hab.2⟩


def SemanticState (r t : Semantic.Run) : Prop :=
  r.coins = t.coins ∧ r.events = t.events ∧ r.outcome = t.outcome ∧ SameAt keys r.store t.store

theorem semantic_store_state (x : AspisRR.Public) (a : Nat) (coins : Coins)
    (s t : Store) (sameStore : SameAt keys s t) (r : Ready) (state : State)
    (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    SameAsks (SemanticState keys) (semanticCode x a coins s r state prior helper pad enc mask)
      (semanticCode x a coins t r state prior helper pad enc mask) := by
  unfold semanticCode
  refine sameAsks_bind (sameAsks_refl _) ?_
  rintro z0 _ rfl
  refine sameAsks_bind (sameAsks_refl _) ?_
  rintro z1 _ rfl
  split
  · exact .done ⟨rfl,rfl,rfl,sameStore⟩
  · split
    · exact .done ⟨rfl,rfl,rfl,sameStore⟩
    · split
      · exact .done ⟨rfl,rfl,rfl,sameStore⟩
      · split
        · exact .done ⟨rfl,rfl,rfl,sameStore⟩
        · refine sameAsks_bind (sameAsks_refl _) ?_
          rintro b _ rfl
          refine sameAsks_bind (sameAsks_refl _) ?_
          rintro z _ rfl
          exact .done ⟨rfl,rfl,rfl,sameStore⟩

#print axioms prelude_store_state
#print axioms semantic_store_state
end ManySpend.LocalReservation
