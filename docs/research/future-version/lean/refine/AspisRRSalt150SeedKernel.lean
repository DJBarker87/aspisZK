import AspisRRSalt150SeedReply

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.RoundSalt2
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

def touches (S : Bytes → Prop) (log : List (Bytes × State)) : Prop :=
  ∃ av ∈ log, S av.1

/-- The first read of a changed address occurs in both runs, before its answer
can affect either continuation. All later answers may differ arbitrarily. -/
theorem first_touch_congr {O : Type} (S : Bytes → Prop) (H K : Bytes → State)
    (agree : ∀ a, ¬ S a → H a = K a) (p : Program Bytes State O) :
    touches S (eval H p).1 ↔ touches S (eval K p).1 := by
  induction p with
  | done o => simp [touches, eval]
  | ask a next ih =>
    by_cases hit : S a
    · simp [touches, eval, hit]
    · have same := agree a hit
      simpa only [eval, touches, List.mem_cons, exists_eq_or_imp, hit, false_or, same]
        using ih (K a)

/-- A fixed reference list tests one suffix per query and seed slot. Families
and leaf positions do not multiply this seed term. Repeated reads are counted. -/
theorem reference_seed_bound (N : Nat) (qs : List Bytes) :
    mean (fun s : Fin N → NZ =>
      if ∃ j q, q ∈ qs ∧ bytes (s j).1 = Round123.seedSuffix q then (1:ℚ) else 0) ≤
      (N:ℚ) * qs.length / ((2:ℚ)^256-1) := by
  classical
  have single (j : Fin N) :
      mean (fun s : Fin N → NZ =>
        if ∃ q ∈ qs, bytes (s j).1 = Round123.seedSuffix q then (1:ℚ) else 0) ≤
        (qs.length:ℚ) / ((2:ℚ)^256-1) := by
    have h := adaptive_seed_guess j (fun _ : Fin N → NZ => ()) (fun _ _ => rfl)
      (fun _ : Unit => qs.map Round123.seedSuffix) qs.length
      (fun _ => by simp only [List.length_map]; exact le_refl _)
    convert h using 1
    apply mean_congr
    intro s
    congr 1
    apply propext
    simp only [List.mem_map]
    constructor
    · rintro ⟨q,hq,eq⟩
      exact ⟨Round123.seedSuffix q,⟨q,hq,rfl⟩,eq⟩
    · rintro ⟨_,⟨q,hq,rfl⟩,eq⟩
      exact ⟨q,hq,eq⟩
  have union := Round123.finite_union (fun (s : Fin N → NZ) (j : Fin N) =>
    ∃ q ∈ qs, bytes (s j).1 = Round123.seedSuffix q)
  have result := union.trans (show _ ≤ ∑ _j : Fin N,
      (qs.length:ℚ) / ((2:ℚ)^256-1) from by
    apply Finset.sum_le_sum
    intro j _
    convert single j using 1
    apply mean_congr
    intro s
    by_cases hit : ∃ q ∈ qs, bytes (s j).1 = Round123.seedSuffix q
    · simp only [ite_eq_left hit]
    · simp only [ite_eq_right hit])
  convert result using 1
  · apply mean_congr
    intro s
    by_cases hit : ∃ j q, q ∈ qs ∧ bytes (s j).1 = Round123.seedSuffix q
    · simp only [ite_eq_left hit]
    · simp only [ite_eq_right hit]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

#print axioms first_touch_congr
#print axioms reference_seed_bound
end AspisRR.RoundSalt150
end
