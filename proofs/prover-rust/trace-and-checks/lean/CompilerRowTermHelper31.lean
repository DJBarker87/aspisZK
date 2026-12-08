import CompilerRowInactive26f
import CompilerRowCopyHelperSum25
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_prover.state_only_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- A row some scheduled copy link reads (the endpoints of the forest schedule). -/
def Endpoint31 (r : Nat) : Prop := ∃ y ∈ forestModelRows10, r = y.producer_row.val ∨ r = y.consumer_row.val

/-- The terminal's active table has the bit of every endpoint row of every scheduled link set (decided; the converse
direction is `active_table_endpoints26`). -/
theorem table_covers31 : ∀ y ∈ forestModelRows10,
    (activeRowMasks[y.producer_row.val / 16]!).val.testBit (y.producer_row.val % 16) = true ∧
    (activeRowMasks[y.consumer_row.val / 16]!).val.testBit (y.consumer_row.val % 16) = true := by
  decide +kernel

theorem table_endpoint_iff31 (r : Nat) (hr : r < 1024) :
    (activeRowMasks[r / 16]!).val.testBit (r % 16) = true ↔ Endpoint31 r := by
  constructor
  · intro h
    have := active_table_endpoints26 (r / 16) (by omega) (r % 16) (by omega) h
    have e : 16 * (r / 16) + r % 16 = r := by omega
    rwa [e] at this
  · rintro ⟨y, hy, hr'⟩
    obtain ⟨a, b⟩ := table_covers31 y hy
    rcases hr' with rfl | rfl
    · exact a
    · exact b

/-- Rows of the registry links are rows of the scheduled links. -/
theorem registry_rows31 (platform : I1.PlatformWord64) (contents : StdVecTryReserveExactContents)
    (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) :
    ∀ j, j < 136 → ∀ l, registry.val[j]? = some l →
      ∃ s ∈ forestModelRows10, l.producer.row.val = s.producer_row.val ∧ l.consumer.row.val = s.consumer_row.val := by
  intro j hj l hl
  obtain ⟨s, link, e, hs, hrk, hek, hl25, hok, hm⟩ := registry_ok26 platform contents registry h j hj
  have hlink : link = l := by rw [hrk] at hl; exact Option.some.inj hl
  subst hlink
  refine ⟨s, List.mem_of_getElem? hs, ?_⟩
  simp only [entryOk25, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, erp⟩, erc⟩, _⟩, _⟩, _⟩, _⟩ := hok
  obtain ⟨_, _, hp, _, hc, _⟩ := hm
  rw [hp, erp]
  rw [hc, erc]
  exact ⟨rfl, rfl⟩

/-- The helper column vanishes off the endpoint rows of the scheduled links, for a successful emitted helper build. -/
theorem helper_zero_off31 (platform : I1.PlatformWord64) (contents : StdVecTryReserveExactContents)
    (trace : CTrace) (append : U64) (lambda chi : aspis_core.field.QM31) (hc : CanonQM31 chi)
    (helper : alloc.vec.Vec aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      trace append lambda chi = ok (.Ok helper))
    (hvals : ∀ rows : alloc.vec.Vec CLRow, pool_v1_pair_forest_copy_rows_v1 trace append lambda = ok (.Ok rows) →
      ∀ r ∈ rows.val, RowValuesCanon r) :
    ∀ r, r < 1024 → ¬ Endpoint31 r → absQM31 helper.val[r]! = 0 := by
  obtain ⟨rows, R, hrows, hR, hRlen, hlen, hall⟩ := copy_helper_v1_rows platform trace append lambda chi hc helper success hvals
  intro r hr hne
  rw [(hall r hr).1]
  have hP : ∀ l ∈ R.val, l.producer.row.val ≠ r := by
    intro l hl heq
    obtain ⟨j, hjl, hjeq⟩ := List.getElem_of_mem hl
    obtain ⟨s, hs, hp, _⟩ := registry_rows31 platform contents R hR j (by omega) l (by rw [List.getElem?_eq_getElem hjl, hjeq])
    exact hne ⟨s, hs, Or.inl (by omega)⟩
  have hC : ∀ l ∈ R.val, l.consumer.row.val ≠ r := by
    intro l hl heq
    obtain ⟨j, hjl, hjeq⟩ := List.getElem_of_mem hl
    obtain ⟨s, hs, _, hc'⟩ := registry_rows31 platform contents R hR j (by omega) l (by rw [List.getElem?_eq_getElem hjl, hjeq])
    exact hne ⟨s, hs, Or.inr (by omega)⟩
  unfold regP regC
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  all_goals
    intro j _
    cases hj' : R.val[j]? with
    | none => rfl
    | some l =>
      first
        | exact if_neg (hP l (List.mem_of_getElem? hj'))
        | exact if_neg (hC l (List.mem_of_getElem? hj'))

/-- The pure bookkeeping: with the helper summing to zero and vanishing off the endpoint rows, the padding summing to
zero and vanishing on them, and the active table equal to the endpoint rows, the full lane-26 sum and its sum over the
rows outside the table both vanish. -/
theorem sum_algebra31 (hv pv : Nat → QM31Exact) (Ab : Nat → Prop) [DecidablePred Ab] (E : Nat → Prop)
    (hAE : ∀ r, r < 1024 → (Ab r ↔ E r))
    (hh0 : ∀ r, r < 1024 → ¬ E r → hv r = 0) (hp0 : ∀ r, r < 1024 → E r → pv r = 0)
    (hsh : ∑ r ∈ Finset.range 1024, hv r = 0) (hsp : ∑ r ∈ Finset.range 1024, pv r = 0) :
    (∑ r ∈ Finset.range 1024, (hv r + pv r) = 0) ∧
    (∑ r ∈ Finset.range 1024, (if Ab r then 0 else (hv r + pv r)) = 0) := by
  refine ⟨by rw [Finset.sum_add_distrib, hsh, hsp, add_zero], ?_⟩
  have : ∀ r ∈ Finset.range 1024, (if Ab r then (0 : QM31Exact) else (hv r + pv r)) = pv r := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    by_cases ha : Ab r
    · rw [if_pos ha]; exact (hp0 r hr' ((hAE r hr').mp ha)).symm
    · rw [if_neg ha, hh0 r hr' (fun he => ha ((hAE r hr').mpr he)), zero_add]
  rw [Finset.sum_congr rfl this, hsp]

#print axioms table_covers31
#print axioms table_endpoint_iff31
#print axioms registry_rows31
#print axioms helper_zero_off31
#print axioms sum_algebra31
end I3
