import AspisPrivacyCertificate63_68av

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem read_property68 {A : Type} [Fintype A] (S : Finset A) (sigma : ↥S → State)
    (P : State → Prop) (cache : Cache A State) (a : A) (b : State)
    (shared_added : ∀ x, P (sigma x))
    (cache_added : ∀ a v, cache a = some v → P v) (fresh_added : P b) :
    P (read33 S cache sigma a b) := by
  unfold read33
  split
  · exact shared_added _
  · cases h : cache a with
    | none => exact fresh_added
    | some v => exact cache_added a v h

/-- A chronological property of the first L reads, allowing cached reads
to inherit their earlier producer. No property of the late tape is used. -/
theorem run_prefix_property68 {A O : Type} [Fintype A] (S : Finset A)
    (encode : Bytes → A) (sigma : ↥S → State) (draw : Nat → Occurrence33 → State)
    (P : State → Prop) (L : Nat) (shared_added : ∀ x, P (sigma x))
    (draw_added : ∀ i, i < L → ∀ role, P (draw i role))
    (n i : Nat) (p : Code33 O) (cache : Cache A State) (r : Res38 A O)
    (cache_added : ∀ a v, cache a = some v → P v)
    (run_added : run38 S encode draw sigma n i p cache = some r) :
    ∀ j e, r.evs[j]? = some e → i+j < L → P e.val := by
  induction n generalizing i p cache r with
  | zero =>
    cases p with
    | done o =>
      simp only [run38,Option.some.injEq] at run_added
      subst r
      simp
    | ask ra k => simp [run38] at run_added
  | succ n ih =>
    cases p with
    | done o =>
      simp only [run38,Option.some.injEq] at run_added
      subst r
      simp
    | ask ra k =>
      intro j e member_added bound_added
      have current_added : i < L := by omega
      let v := read33 S cache sigma (encode ra.2) (draw i ra.1)
      have value_added : P v := read_property68 S sigma P cache (encode ra.2) (draw i ra.1)
        shared_added cache_added (draw_added i current_added ra.1)
      have updated_added : ∀ a b, Function.update cache (encode ra.2) (some v) a = some b → P b := by
        intro a b equal_added
        by_cases same_added : a = encode ra.2
        · subst a
          simp only [Function.update_self,Option.some.injEq] at equal_added
          exact equal_added ▸ value_added
        · rw [Function.update_of_ne same_added] at equal_added
          exact cache_added a b equal_added
      change (run38 S encode draw sigma n (i+1) (k v)
        (Function.update cache (encode ra.2) (some v))).map
        (cons38 ⟨ra,encode ra.2,v,decide (encode ra.2 ∉ S ∧ cache (encode ra.2) = none)⟩) = some r at run_added
      obtain ⟨tail,tail_added,rfl⟩ := Option.map_eq_some_iff.mp run_added
      cases j with
      | zero =>
        simp only [cons38,List.getElem?_cons_zero,Option.some.injEq] at member_added
        subst e
        exact value_added
      | succ j =>
        simp only [cons38,List.getElem?_cons_succ] at member_added
        exact ih (i+1) (k v) _ tail updated_added tail_added j e member_added (by omega)

#print axioms read_property68
#print axioms run_prefix_property68
end PTOP.AspisPrivacyCertificate62
