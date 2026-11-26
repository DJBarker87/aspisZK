import ComposeCheckZeroPadAlgebra
import ComposeCheckZeroHelperNative

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows LateRowsPivot LinkModelPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

theorem balanced_padding_support {F : Type} [Field F]
    (pivot : Fin 10 → Bool) (inactive : Finset (Fin 10 → Bool)) (C : Columns F 10)
    (support : ∀ r, r ≠ pivot → r ∉ inactive → C 26 r = 0)
    (r : Fin 10 → Bool) (hr : r ≠ pivot) (hi : r ∉ inactive) :
    balanceColumnsAt pivot inactive C 26 r = 0 := by
  unfold balanceColumnsAt balancedAt
  change (if r = pivot then _ else C 26 r) = 0
  rw [if_neg hr,support r hr hi]

theorem balanced_padding_total {F : Type} [Field F]
    (pivot : Fin 10 → Bool) (inactive : Finset (Fin 10 → Bool)) (C : Columns F 10)
    (hpivot : pivot ∉ inactive)
    (support : ∀ r, r ≠ pivot → r ∉ inactive → C 26 r = 0) :
    ∑ r, balanceColumnsAt pivot inactive C 26 r = 0 := by
  have hs : (∑ r ∈ insert pivot inactive, balanceColumnsAt pivot inactive C 26 r) =
      ∑ r, balanceColumnsAt pivot inactive C 26 r := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hn
    have hp : r ≠ pivot := by intro he; subst r; exact hn (Finset.mem_insert_self _ _)
    have hi : r ∉ inactive := fun h => hn (Finset.mem_insert_of_mem h)
    exact balanced_padding_support pivot inactive C support r hp hi
  rw [← hs,Finset.sum_insert hpivot]
  simpa only [inactiveLAt,balanceColumnsAt,LinearMap.coe_mk,AddHom.coe_mk,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk] using inactive_balancedAt pivot inactive hpivot (C 26)

section Native
variable {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (hpivot : pivot ∉ g.inactive)

include hpivot

/-- Every Ready21, including parse-failure defaults, has supported balanced
padding. No reachability or successful source parse is assumed. -/
theorem padding23_field_facts (ready : Ready21) :
    let rep := canonicalRep22 base words tower
    let p := padding23 pivot g base layout words tower rep ready
    (∀ i, p.active i = true → rep (p.values i) = 0) ∧
      (∑ i, rep (p.values i)) = 0 := by
  intro rep p
  let C := ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
    (readyPair23 pivot g base layout words tower ready).2
  have support : ∀ r, r ≠ pivot → r ∉ g.inactive → C 26 r = 0 :=
    ConcreteSources2Pivot.paddingSupport pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) _
  constructor
  · intro i hi
    have hn : layout.phys i ∉ allInactive pivot g := of_decide_eq_true hi
    have hr : layout.phys i ≠ pivot := by
      intro he
      apply hn
      change layout.phys i ∈ insert pivot g.inactive
      rw [he]
      exact Finset.mem_insert_self _ _
    have hi' : layout.phys i ∉ g.inactive := fun h => hn (Finset.mem_insert_of_mem h)
    change rep (rep.symm (balanceColumnsAt pivot g.inactive C 26 (layout.phys i))) = 0
    rw [rep.apply_symm_apply]
    exact balanced_padding_support pivot g.inactive C support _ hr hi'
  · change (∑ i, rep (rep.symm (balanceColumnsAt pivot g.inactive C 26 (layout.phys i)))) = 0
    simp only [rep.apply_symm_apply]
    rw [Equiv.sum_comp layout.phys]
    exact balanced_padding_total pivot g.inactive C hpivot support

theorem padding23_preserves_sum (ready : Ready21) (raw : List Q4) (hlen : raw.length = 1024) :
    let rep := canonicalRep22 base words tower
    ∃ hs, Semantic.applyPadding (padding23 pivot g base layout words tower rep ready) raw = .ok hs ∧
      hs.length = 1024 ∧ Semantic.sum hs = Semantic.sum raw := by
  intro rep
  letI : Fintype F := Fintype.ofEquiv Q4 rep
  obtain ⟨ha,ht⟩ := padding23_field_facts pivot g base layout words tower hpivot ready
  exact padding_from_field_facts rep (ComposeFinal52P.addLaw52 base words tower) _ ha ht raw hlen

theorem balancedCopyPre_padded_helper_zero (ready : Ready21)
    (index : Nat) (variant : R0P.Variant) (lambda chi : Q4) (raw : List Q4)
    (success : helper23 pivot g layout (canonicalRep22 base words tower)
      balancedCopyPre index variant lambda chi = .ok raw) :
    ∃ hs, Semantic.applyPadding (padding23 pivot g base layout words tower
      (canonicalRep22 base words tower) ready) raw = .ok hs ∧ hs.length = 1024 ∧
      Semantic.sum hs = Semantic.zero := by
  obtain ⟨hl,hz⟩ := balancedCopyPre_native_helper_zero pivot g base layout words tower index variant lambda chi raw success
  obtain ⟨hs,hp,hlen,hsum⟩ := padding23_preserves_sum pivot g base layout words tower hpivot ready raw hl
  exact ⟨hs,hp,hlen,hsum.trans hz⟩

#print axioms balanced_padding_support
#print axioms balanced_padding_total
#print axioms padding23_field_facts
#print axioms padding23_preserves_sum
#print axioms balancedCopyPre_padded_helper_zero
end Native
end PTOP.ComposeCheckZero
end
