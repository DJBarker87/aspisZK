import F2WitnessIdeal

/-!
# F2NonVacuity — the premise set of `witness_mass_le_phased` is jointly satisfiable

Job f2-restate, 11 December 2026.  Result record: `docs/end-to-end/F2-RESTATE-RESULT.md`.

A degenerate but genuine experiment on which every premise of `F2WitnessIdeal.witness_mass_le_phased`
is PROVED (not assumed): the draw is the uniform key on `F_p^8` itself (`uniformKey`, a `Law` whose
weights list has `p^8` entries and is never evaluated), the auxiliary data is trivial, the honest
statements and the candidate list are empty, the reduction is the empty three-phase program, and no
collision is recorded.  In particular `KeyUniformIndep` is proved for a uniform key law, the random-oracle
assumption `KDFRandomOracle` is the proved constant-guess case, and `SimFaithful`/`PhaseCounts` are
proved by computation.  This shows that the premises do not contradict each other and that the key
uniformity / independence premise is satisfiable by a law with the right shape; it does NOT show
that the redirect experiment satisfies them (that is the named open premise `SimFaithful`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.F2NonVacuity

open HonestCall
open AspisE2E.WitnessHardnessN1
open AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal
open AspisE2E.UtxoConservation (epsP2Coll)
open Classical

/-- The uniform law on the key space. -/
def uniformKey : Law Key where
  weights := (Finset.univ : Finset Key).toList.map fun k => (k, 1 / (Fintype.card Key : ℚ))
  nonnegative := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
    have : (0 : ℚ) ≤ (Fintype.card Key : ℚ) := Nat.cast_nonneg _
    exact one_div_nonneg.mpr this
  normalized := by
    have hlen : ((Finset.univ : Finset Key).toList).length = Fintype.card Key := by
      rw [Finset.length_toList, Finset.card_univ]
    have hc : (0 : ℚ) < (Fintype.card Key : ℚ) := by rw [card_key_q]; exact p8_pos
    rw [List.map_map]
    have e : ((Prod.snd ∘ fun k : Key => (k, 1 / (Fintype.card Key : ℚ)))) =
        fun _ : Key => 1 / (Fintype.card Key : ℚ) := rfl
    rw [e, List.map_const', List.sum_replicate, hlen, nsmul_eq_mul]
    field_simp

/-- The mass under `uniformKey` is the normalised count. -/
theorem uniformKey_mass (P : Key → Prop) :
    uniformKey.mass P = ∑ k : Key, (if P k then 1 / (Fintype.card Key : ℚ) else 0) := by
  unfold Law.mass uniformKey
  rw [List.map_map]
  rw [← Finset.sum_map_toList (Finset.univ : Finset Key)
    (fun k => if P k then 1 / (Fintype.card Key : ℚ) else 0)]
  rfl

theorem sum_ite_pt (k : Key) (Q : Prop) (hQ : Q) (c : ℚ) :
    ∑ x : Key, @ite ℚ (x = k ∧ Q) (Classical.propDecidable _) c 0 = c := by
  rw [Finset.sum_eq_single k]
  · rw [if_pos ⟨rfl, hQ⟩]
  · intro b _ hb; rw [if_neg (fun h => hb h.1)]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem sum_ite_const (Q : Prop) (hQ : Q) (c : ℚ) :
    ∑ _x : Key, @ite ℚ Q (Classical.propDecidable _) c 0 = (Fintype.card Key : ℚ) * c := by
  rw [Finset.sum_congr rfl (fun x _ => if_pos hQ), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem uniformKey_unif :
    KeyUniformIndep uniformKey (fun ω : Key => ω) (fun _ => ()) := by
  intro k E'
  have hc : (Fintype.card Key : ℚ) ≠ 0 := by
    rw [card_key_q]; exact p8_pos.ne'
  rw [uniformKey_mass, uniformKey_mass]
  by_cases hE : E' ()
  · have h1 := sum_ite_pt k (E' ()) hE (1 / (Fintype.card Key : ℚ))
    have h2 := sum_ite_const (E' ()) hE (1 / (Fintype.card Key : ℚ))
    refine h1.trans ?_
    refine Eq.trans ?_ (congrArg (fun t => t / p8) h2.symm)
    rw [← card_key_q]
    field_simp
  · simp [hE]

theorem epsP2Coll_nonneg (N : Nat) : 0 ≤ epsP2Coll N := by
  unfold epsP2Coll AspisE2E.MerkleForest.poseidon2BirthdayBound
  positivity

/-- The empty three-phase reduction. -/
def emptySim : SimPhases Unit Unit Unit where
  salts := fun _ => []
  adv := fun _ _ _ => .ret ()
  ext := fun _ => .ret ()
  hon := fun _ => .ret []

theorem emptySim_toQAlg : emptySim.toQAlg = constQ Unit 0 := rfl

/-- **Non-vacuity of the phased premise set.**  All premises of `witness_mass_le_phased` hold for
the degenerate experiment, so the theorem can be applied (its conclusion is then
`mass <= epsB4 1 N + epsP2Coll N` at `N = 0`). -/
theorem phased_premises_satisfiable :
    uniformKey.mass (fun ω => AspisRR.RealDeliveredB.WitnessWinAnyX AspisRREnv.realSourceParser
      AspisRR.RealKSBridge.RelS ([] : List AspisRR.Public)
      ([] : List (AspisRR.Public × AspisR1.SpendRelation.Wspend))) ≤
      epsB4 1 (0 + 8000 * 0 + 0) + epsP2Coll (0 + 8000 * 0 + 0) := by
  refine witness_mass_le_phased uniformKey 1 (fun ω _ => ω) (fun _ => []) (fun _ => [])
    ?hHon ?hOne (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) (fun _ _ => ()) (fun _ => emptySim)
    0 0 0 ?hFaith ?hPh ?hUnif ?hROM (fun _ => False) ?hCollRed ?hCR
  case hHon => intro ω _ u hu; simp at hu
  case hOne => intro ω _; simp
  case hFaith => intro u ω _; rfl
  case hPh =>
    intro u
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [emptySim, qs]
  case hUnif => intro u; exact uniformKey_unif
  case hROM => intro u; exact kdfRandomOracle_constGuess _ _ _ 0 ()
  case hCollRed =>
    intro ω _ h
    obtain ⟨x, w, hm, _⟩ := h
    simp at hm
  case hCR =>
    refine ⟨fun E1 E2 h => AspisRR.RealComposition.mass_mono _ _ _ h, fun ω h => h.elim, ?_⟩
    have h0 : uniformKey.mass (fun _ => False) = 0 := by
      unfold Law.mass; simp
    rw [h0]
    exact epsP2Coll_nonneg _

end AspisE2E.F2NonVacuity

#print axioms AspisE2E.F2NonVacuity.uniformKey
#print axioms AspisE2E.F2NonVacuity.uniformKey_unif
#print axioms AspisE2E.F2NonVacuity.phased_premises_satisfiable
