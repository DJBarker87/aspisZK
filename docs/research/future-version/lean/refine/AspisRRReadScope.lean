import AspisRRHybrids
import AspisRRLazyContext

/-! S6 and a conditional fresh-state charge. Lists contain byte addresses,
including programming addresses; no disjoint address datatype is introduced.
This is a local lazy-state lemma, not a source campaign freshness theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR

/-- OPEN pole-set premise, for every valid witness and history. No instance is
proved here, and read-scope/fresh-state counting does not use it. -/
def PoleSetBound {K : Type} (poles : Witness → History → Finset K) : Prop :=
  ∀ x w h, AspisR1.LiteralProtocol.relation x w → (poles w h).card ≤ 856

namespace ReadScope
attribute [local instance] Classical.propDecidable
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisV8R19.MemoizedProgramLaw

/-- S6: reads and writes belong to this call's transcript or are fresh in the
incoming table. `own` must be instantiated with the actual transcript grammar.
Fresh reads may become cached during this call. No instance for S is claimed. -/
def S6 (S : Simulator) (own : Public → History → CallRecord → List Bytes) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ∀ av ∈ ow.1.log ++ ow.1.programmed,
      av.1 ∈ own x h ow.1 ∨ h.table av.1 = none

/-- The additional fresh addresses actually used by this record. -/
def extra (h : History) (r : CallRecord) : List Bytes :=
  ((r.log ++ r.programmed).map Prod.fst).filter (fun a => decide (h.table a = none))

theorem scope_cover (S : Simulator) (own : Public → History → CallRecord → List Bytes)
    (hs : S6 S own) (x : Public) (h : History) (ow : CallRecord × ℚ)
    (hm : ow ∈ S x h) (hp : 0 < ow.2) :
    ∀ av ∈ ow.1.log ++ ow.1.programmed,
      av.1 ∈ own x h ow.1 ++ extra h ow.1 := by
  intro av hav
  rcases hs x h ow hm hp av hav with ha | ha
  · exact List.mem_append_left _ ha
  · apply List.mem_append_right
    simp only [extra, List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_map.mpr ⟨av, hav, rfl⟩, ha⟩

/-- Off the charged address-alias event, S6 covers every read AND programmed
point, including fresh points unrelated to S's own transcript. -/
theorem scoped_L1 (S : Simulator) (own : Public → History → CallRecord → List Bytes)
    (hs : S6 S own) (x : Public) (h : History) (ow : CallRecord × ℚ)
    (hm : ow ∈ S x h) (hp : 0 < ow.2) (s : State)
    (good : ¬ BadState (own x h ow.1 ++ extra h ow.1) (bytes s)) :
    ∀ av ∈ ow.1.log ++ ow.1.programmed,
      av.1 ≠ squeeze (bytes s) ∧ av.1 ≠ advance (bytes s) := by
  intro av hav
  have mem := scope_cover S own hs x h ow hm hp av hav
  exact ⟨fun he => good ⟨av.1, mem, Or.inl he⟩,
    fun he => good ⟨av.1, mem, Or.inr he⟩⟩

theorem bytes_injective : Function.Injective bytes := by
  intro s t he
  exact List.ofFn_injective he

/-- States whose pair aliases an arbitrary fixed prior footprint. -/
def badStates (reads : List Bytes) : Finset State :=
  Finset.univ.filter (fun s => BadState reads (bytes s))

/-- Symbolic finite counting, before instantiating the large state carrier. -/
theorem filtered_card_le {A B : Type} [Fintype A] [DecidableEq B]
    (encode : A → B) (target : Finset B) (p : A → Prop) [DecidablePred p]
    (hit : ∀ a, p a → encode a ∈ target) (inj : Function.Injective encode) :
    (Finset.univ.filter p).card ≤ target.card := by
  apply Finset.card_le_card_of_injOn encode
  · intro a ha
    exact hit a (Finset.mem_filter.mp ha).2
  · intro a ha b hb he
    exact inj he

theorem badStates_card (reads : List Bytes) :
    (badStates reads).card ≤ reads.length := by
  exact (filtered_card_le bytes (blocked reads) (fun s => BadState reads (bytes s))
    (fun s hs => bad_mem_blocked reads (bytes s) (bytes_length s) hs)
    bytes_injective).trans (blocked_card reads)

/-- Exact conditional charge for one uniform new 256-bit state against an
already fixed footprint. Repeated reads count conservatively. -/
theorem uniform_alias_charge (reads : List Bytes) :
    mean (fun s : State => if BadState reads (bytes s) then (1 : ℚ) else 0) ≤
      (reads.length : ℚ) / (256 : ℚ)^32 := by
  have hc : Fintype.card State = 256^32 := by
    simp [State, AspisV8R19.DuplexFrames.Byte]
  have count : (∑ s : State, if BadState reads (bytes s) then (1 : ℚ) else 0) =
      ((badStates reads).card : ℚ) := by
    simp only [Finset.sum_boole, badStates]
  rw [mean, count, hc, Nat.cast_pow, Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast badStates_card reads

/-- The charge is realized by the lazy interpreter at an uncached hash input,
not by assuming an already derived state is independent of the footprint. -/
theorem lazy_state_charge (reads : List Bytes) (a : Bytes)
    (t : AspisV8PairedCommitment.Table Bytes State) (ha : t a = none) :
    lazyMean (.ask a (fun s : State => .done s)) t
      (fun r => if BadState reads (bytes r.2) then (1 : ℚ) else 0) ≤
        (reads.length : ℚ) / (256 : ℚ)^32 := by
  simpa only [lazyMean, ha] using uniform_alias_charge reads

/-- Same explicit bound after Q_H direct reads and Q_P calls, with at most a
attempts per call and c addresses per attempt. It is a PER fresh state bound;
no claim that all source-derived states are fresh is hidden here. -/
theorem budget_alias_charge (reads : List Bytes) (Q_H Q_P a c : Nat)
    (budget : reads.length ≤ Q_H + Q_P * a * c) :
    mean (fun s : State => if BadState reads (bytes s) then (1 : ℚ) else 0) ≤
      ((Q_H + Q_P * a * c : Nat) : ℚ) / (256 : ℚ)^32 := by
  apply (uniform_alias_charge reads).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast budget

/-- The same charged event handles the next pair, including self-alias with
its predecessor, exactly as in the existing duplex step theorem. -/
theorem next_pair_off_charge (tr : List (Bytes × State)) (H : Bytes → State)
    (s : State)
    (good : ¬ BadState ((tr ++ calls H s).map Prod.fst) (bytes (step H s).2)) :
    Fresh (tr.map Prod.fst) (bytes (step H s).2) ∧
      bytes (step H s).2 ≠ bytes s := by
  exact (next_pair_fresh tr H s).mp ((fresh_iff _ _).mpr good)

#print axioms scope_cover
#print axioms scoped_L1
#print axioms bytes_injective
#print axioms filtered_card_le
#print axioms badStates_card
#print axioms uniform_alias_charge
#print axioms lazy_state_charge
#print axioms budget_alias_charge
#print axioms next_pair_off_charge
end ReadScope
end AspisRR
end
