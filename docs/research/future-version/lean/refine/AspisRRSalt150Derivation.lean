import AspisRRSalt150SeedKernel

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt13
open AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean observationProgram

def derivDanger {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (a : Bytes) : Prop :=
  ∃ j, derivAddress (inventoryData D) s j = a

theorem derivation_suffix {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (j : RoundSalt147.Coord n) :
    ∃ h : Fin (8*n), Round123.seedSuffix (derivAddress (inventoryData D) s j) = bytes (s h).1 := by
  let c := (Fintype.equivFin (DerivIndex n)).symm j
  have hk : c.2.1.val / 3 < 8 := by have := c.2.1.isLt; omega
  refine ⟨idxF c.1.val (c.2.1.val/3) c.1.isLt hk, ?_⟩
  change Round123.seedSuffix (addrR D.P c.1.val (tapeOf s c.1.val)
    (c.2.1.val/3) (fin3 c.2.1.val) c.2.2) = _
  simp only [addrR, Round123.salt_suffix, tapeOf_at s c.1.val (c.2.1.val/3) c.1.isLt hk]

def derivationMass {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8)
    (post : Reply → Program Bytes State Input) : ℚ :=
  mean (fun s : Fin (8*n) → NZ =>
    lazyMean (observationProgram D s m k post) (reserved D s v)
      (fun z => if Function.Injective s ∧ touches (derivDanger D s) z.2.2.2.1 then 1 else 0))

/-- After publication, the first read of any installed derivation address is
still a seed guess. The factor is the number of seed slots, not salt cells.
The query budget counts only the adversary continuation, for every reply. -/
theorem derivation_read_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (v : Values n)
    (m : Fin n) (k : Fin 8) (post : Reply → Program Bytes State Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    derivationMass D v m k post ≤ (8*n:Nat) * (Z:ℚ) / ((2:ℚ)^256-1) := by
  unfold derivationMass
  apply Round195.lazyMean_family_bound
    (fun s => observationProgram D s m k post) (fun s => reserved D s v)
    (fun s z => if Function.Injective s ∧ touches (derivDanger D s) z.2.2.2.1 then 1 else 0)
  intro H
  by_cases existsSeed : ∃ s : Fin (8*n) → NZ, Function.Injective s
  · obtain ⟨s0,hs0⟩ := existsSeed
    let rep := executedReply D s0 v m H
    let qs := (eval H (post rep)).1.map Prod.fst
    have point (s : Fin (8*n) → NZ) :
        (if Function.Injective s ∧ touches (derivDanger D s)
          (eval (complete (reserved D s v) H) (observationProgram D s m k post)).2.2.2.1
          then (1:ℚ) else 0) ≤
        (if ∃ h q, q ∈ qs ∧ bytes (s h).1 = Round123.seedSuffix q then 1 else 0) := by
      by_cases hs : Function.Injective s
      · change (if Function.Injective s ∧ touches (derivDanger D s)
          (eval (RoundSalt147.installed D s v H) (observationProgram D s m k post)).2.2.2.1
          then (1:ℚ) else 0) ≤ _
        rw [observation_at D s hs]
        have replyEq := executed_reply_seed_congr D shown factors s s0 hs hs0 v m H
        have agree (a : Bytes) (ha : ¬ derivDanger D s a) :
            RoundSalt147.installed D s v H a = H a := by
          simp only [RoundSalt147.installed, complete,
            Round102.install_outside _ _ _ _ (fun j eq => ha ⟨j,eq⟩), emptyTable,
            Option.getD_none]
        have first := first_touch_congr (derivDanger D s)
          (RoundSalt147.installed D s v H) H agree (post rep)
        change (if Function.Injective s ∧ touches (derivDanger D s)
          (afterCall D s v m H post).1 then (1:ℚ) else 0) ≤ _
        by_cases hit : touches (derivDanger D s) (afterCall D s v m H post).1
        · have ref : touches (derivDanger D s) (eval H (post rep)).1 := by
            apply first.mp
            simpa only [afterCall, replyEq] using hit
          obtain ⟨⟨q,a⟩,hq,⟨j,hj⟩⟩ := ref
          obtain ⟨h,hh⟩ := derivation_suffix D s j
          have covered : ∃ h q, q ∈ qs ∧ bytes (s h).1 = Round123.seedSuffix q :=
            ⟨h,q,List.mem_map.mpr ⟨(q,a),hq,rfl⟩, (hj ▸ hh).symm⟩
          have trueHit : Function.Injective s ∧
              touches (derivDanger D s) (afterCall D s v m H post).1 := ⟨hs,hit⟩
          simp only [ite_eq_left trueHit, ite_eq_left covered, le_refl]
        · simp only [and_false, hit, ite_false]
          split <;> norm_num
      · simp only [hs, false_and, ite_false]
        split <;> norm_num
    have reference := reference_seed_bound (8*n) qs
    have size : qs.length ≤ Z := by simpa only [qs, List.length_map] using budget H rep
    have denom : 0 ≤ (2:ℚ)^256-1 := card_NZ_pos.le
    exact (mean_mono point).trans (reference.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size) (by positivity)) denom))
  · have no (s : Fin (8*n) → NZ) : ¬ Function.Injective s := fun h => existsSeed ⟨s,h⟩
    simp only [no, false_and, ite_false, mean_const]
    positivity

#print axioms derivation_suffix
#print axioms derivation_read_bound
end AspisRR.RoundSalt150
end
