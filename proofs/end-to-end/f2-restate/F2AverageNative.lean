import F2AverageWeights

/-! A single word budget shared across all proposed salts. A rejected
word consumes one fill and advances no limb. The trigger concerns the
first k completed digests, so a successful earlier note ends it. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open F2Morning WitnessHardnessN1
open M31RetryOutputFiber (Value)
open M31AcceptFiber (Word)
open AspisV8R15.ExactTowerBase (P M31Exact)
open AspisRR.RealHidden (mass_nonneg)
attribute [local irreducible] Finset.univ

def blocks (k : Nat) : Equiv (Fin (k*8) → Value) (Fin k → Key) where
  toFun xs i j := ZMod.finEquiv P (xs (finProdFinEquiv (i,j)))
  invFun t a := (ZMod.finEquiv P).symm (t (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
  left_inv xs := by
    funext i
    change (ZMod.finEquiv P).symm ((ZMod.finEquiv P) (xs
      (finProdFinEquiv ((finProdFinEquiv (m := k) (n := 8)).symm i)))) = xs i
    rw [Equiv.apply_symm_apply]
    exact (ZMod.finEquiv P).symm_apply_apply _
  right_inv t := by
    funext i j
    simp

def completed {k : Nat} (E : (Fin k → Key) → Prop) (o : NativeDigestResult (k*8)) :=
  ∃ t : Fin k → Key, o = .returned ((blocks k).symm t) ∧ E t

private theorem partition_blocks {k : Nat} (L : Law (NativeDigestResult (k*8)))
    (E : (Fin k → Key) → Prop) :
    (∑ t ∈ Finset.univ.filter E, L.mass (fun o => o = .returned ((blocks k).symm t))) =
      L.mass (completed E) := by
  unfold Law.mass
  induction L.weights with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
    congr 1
    cases hz : z.1 with
    | exhausted => simp [completed]
    | entropyError => simp [completed]
    | returned xs =>
      have eq (t : Fin k → Key) : (NativeDigestResult.returned xs =
          .returned ((blocks k).symm t)) ↔ (blocks k) xs = t := by
        rw [NativeDigestResult.returned.injEq, Equiv.eq_symm_apply]
      by_cases he : E ((blocks k) xs)
      · rw [Finset.sum_eq_single_of_mem ((blocks k) xs) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)]
        · simp [completed, he, Equiv.eq_symm_apply]
        · intro t _ h
          exact ite_eq_right (fun e => h ((eq t).mp e).symm)
      · rw [Finset.sum_eq_zero]
        · simp [completed, he, Equiv.eq_symm_apply]
        · intro t ht
          exact ite_eq_right (fun e => he (((eq t).mp e).symm ▸ (Finset.mem_filter.mp ht).2))

theorem blocks_mass {k : Nat} (L : Law (NativeDigestResult (k*8)))
    (ha : ∀ x y, L.mass (fun o => o = .returned x) = L.mass (fun o => o = .returned y))
    (E : (Fin k → Key) → Prop) :
    L.mass (completed E) =
      L.mass (completed (fun _ : Fin k → Key => True)) * (uniformLaw (Fin k → Key)).mass E := by
  let t : Fin k → Key := fun _ => 0
  have he (x : Fin k → Key) := ha ((blocks k).symm x) ((blocks k).symm t)
  rw [← partition_blocks L E, ← partition_blocks L (fun _ => True), uniformLaw_mass_card]
  simp only [he,Finset.sum_const,Finset.filter_true,Finset.card_univ,nsmul_eq_mul]
  have ht : (Fintype.card (Fin k → Key) : ℚ) ≠ 0 := by positivity
  field_simp

def wordPrefix (fill : Law (Option Word)) (fuel k : Nat) :=
  nativeDigestPrefix (push fill nativeWordDecode) fuel (k*8)

theorem native_trigger_mass (fill : Law (Option Word)) (okMass : ℚ)
    (hu : ∀ E : Word → Prop, fill.mass (returnedWordEvent E) = okMass * (uniformLaw Word).mass E)
    (fuel k : Nat) (c : Key → Key) :
    let L := wordPrefix fill fuel k
    L.mass (completed (allReject (n := k) c)) =
      L.mass (completed (fun _ : Fin k → Key => True)) * trigger c k := by
  intro L
  have ha := nativeDigestPrefix_returned_mass_equal (push fill nativeWordDecode)
    (fun x y => (nativeWord_acceptedMass fill okMass hu x).trans
      (nativeWord_acceptedMass fill okMass hu y).symm) fuel (k*8)
  rw [blocks_mass L ha,uniformLaw_mass_card,raw_count]
  unfold trigger
  rw [uniformLaw_mass_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow,Nat.cast_pow,div_pow]
  unfold R
  rw [Fintype.card_subtype]

#print axioms blocks
#print axioms blocks_mass
#print axioms native_trigger_mass
end AspisE2E.F2Average
