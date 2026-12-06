import AspisRRSalt3View
import AspisRR196_195Blocks

/-! RR-SALT round 3, item 1 (coherence of the real run as a program): the attempt that the
published code reads its salts from is the attempt at which the sampler stopped.

`genR` recomputes the accepted attempt in the code (`accIdx`, from the table filled by the
sampler) while the sampler loop (`loopR`) decides when to stop from the answers it just read.
These are two computations. `accIdx_coherent` proves they agree, for every oracle, tape,
acceptance function and starting history: after the sampler segment the table holds the answer
at every address of every attempt up to the stopping attempt, so `accIdx` evaluates the same
tests and returns the same index (`idxFrom_congr`). `saltsR_stop` is the consequence for the
leaf salts: the salt of position `i < 262144` is the oracle answer at the family-0 address of
the attempt where the sampler stopped. No probability is bounded; nothing constrains the
adversary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt3
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- The attempt at which the sampler loop stops, from the oracle answers. -/
def stopIdx (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) (H : Bytes → State) : Nat :=
  idxFrom (fun k => acc m k ((attemptInputs P m s k).map H)) 0 7

theorem idxFrom_ge (q : Nat → Bool) : ∀ (r k : Nat), k ≤ idxFrom q k r := by
  intro r
  induction r with
  | zero => intro k; simp only [idxFrom]; exact le_rfl
  | succ r ih =>
    intro k
    cases hq : q k with
    | true => simp only [idxFrom, hq]; exact le_rfl
    | false => simp only [idxFrom, hq]; exact le_trans (Nat.le_succ k) (ih (k + 1))

theorem idxFrom_le (q : Nat → Bool) : ∀ (r k : Nat), idxFrom q k r ≤ k + r := by
  intro r
  induction r with
  | zero => intro k; simp only [idxFrom]; omega
  | succ r ih =>
    intro k
    cases hq : q k with
    | true => simp only [idxFrom, hq]; omega
    | false =>
      simp only [idxFrom, hq]
      have := ih (k + 1)
      omega

/-- Two tests that agree up to the index the first one stops at give the same index. -/
theorem idxFrom_congr (p q : Nat → Bool) :
    ∀ (r k : Nat), (∀ i, k ≤ i → i ≤ idxFrom q k r → p i = q i) →
      idxFrom p k r = idxFrom q k r := by
  intro r
  induction r with
  | zero => intro k _; rfl
  | succ r ih =>
    intro k h
    have hk : p k = q k := h k le_rfl (idxFrom_ge q (r + 1) k)
    cases hq : q k with
    | true => simp only [idxFrom, hk, hq]
    | false =>
      simp only [idxFrom, hk, hq]
      apply ih (k + 1)
      intro i hi hile
      apply h i (by omega)
      simp only [idxFrom, hq]
      exact hile

/-- Every entry of the loop's log is an oracle answer. -/
theorem loopLog_consistent (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds)
    (H : Bytes → State) :
    ∀ (r k : Nat), ∀ e ∈ loopLog P acc m s H k r, e.2 = H e.1 := by
  intro r
  induction r with
  | zero =>
    intro k e he
    simp only [loopLog, attemptLog, List.mem_map] at he
    obtain ⟨z, _, rfl⟩ := he
    rfl
  | succ r ih =>
    intro k e he
    simp only [loopLog, List.mem_append] at he
    rcases he with he | he
    · simp only [attemptLog, List.mem_map] at he
      obtain ⟨z, _, rfl⟩ := he
      rfl
    · cases hq : acc m k ((attemptInputs P m s k).map H) with
      | true => simp only [hq] at he; exact absurd he (List.not_mem_nil)
      | false => simp only [hq] at he; exact ih (k + 1) e he

/-- Every address of every attempt up to the stopping attempt is in the loop's log. -/
theorem loopLog_cover (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) (H : Bytes → State) :
    ∀ (r k i : Nat), k ≤ i →
      i ≤ idxFrom (fun j => acc m j ((attemptInputs P m s j).map H)) k r →
      ∀ z ∈ attemptInputs P m s i, (z, H z) ∈ loopLog P acc m s H k r := by
  intro r
  induction r with
  | zero =>
    intro k i hki hi z hz
    simp only [idxFrom] at hi
    have : i = k := by omega
    subst this
    simp only [loopLog, attemptLog]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  | succ r ih =>
    intro k i hki hi z hz
    simp only [loopLog, List.mem_append]
    by_cases hik : i = k
    · subst hik
      left
      simp only [attemptLog]
      exact List.mem_map.mpr ⟨z, hz, rfl⟩
    · right
      cases hq : acc m k ((attemptInputs P m s k).map H) with
      | true =>
        simp only [idxFrom, hq] at hi
        omega
      | false =>
        simp only [hq]
        simp only [idxFrom, hq] at hi
        exact ih (k + 1) i (by omega) hi z hz

/-- After the sampler segment, `accIdx` returns the attempt at which the sampler stopped. -/
theorem accIdx_coherent (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (m : Nat) (h h' : History)
    (ht : h'.table = (eval H (sampleR P acc tape m 0)).1.foldl
      (fun tab av => put tab av.1 av.2) h.table) :
    accIdx P acc m (tape m) h' = stopIdx P acc m (tape m) H := by
  unfold accIdx stopIdx
  apply idxFrom_congr
  intro i _ hile
  have hcons : ∀ e ∈ (eval H (sampleR P acc tape m 0)).1, e.2 = H e.1 := by
    intro e he
    rw [sampleR_eval] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact loopLog_consistent P acc m (tape m) H 7 0 e he
    · subst he; rfl
  have hmap : (attemptInputs P m (tape m) i).map (fun a => (h'.table a).getD 0) =
      (attemptInputs P m (tape m) i).map H := by
    apply List.map_congr_left
    intro a ha
    rw [ht, foldl_put_val H _ h.table hcons a]
    have hin : a ∈ ((eval H (sampleR P acc tape m 0)).1).map Prod.fst := by
      rw [sampleR_eval]
      simp only [List.map_append, List.mem_append]
      left
      exact List.mem_map.mpr ⟨(a, H a), loopLog_cover P acc m (tape m) H 7 0 i (Nat.zero_le _)
        hile a ha, rfl⟩
    rw [if_pos hin]
    rfl
  simp only [hmap]

/-- The history at the start of call `m`'s code in the real game. -/
theorem accIdx_hxR (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat)
    (h : History) :
    accIdx P acc m (tape m) (hxR P acc tape H m h) = stopIdx P acc m (tape m) H :=
  accIdx_coherent P acc tape H m h _ (by simp only [hxR, stepHx, stepPR])

/-- The leaf salt of position `i` read by the published code is the oracle answer at the
family-0 address of the attempt where the sampler stopped. -/
theorem saltsR_stop (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat)
    (h : History) (i : Fin 262144) :
    saltsR P acc tape (hxR P acc tape H m h) (baseN m) i.val =
      H (addrR P m (tape m) (stopIdx P acc m (tape m) H) 0 i) := by
  have hcons : ∀ e ∈ (eval H (sampleR P acc tape m 0)).1, e.2 = H e.1 := by
    intro e he
    rw [sampleR_eval] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact loopLog_consistent P acc m (tape m) H 7 0 e he
    · subst he; rfl
  have hstop : stopIdx P acc m (tape m) H ≤ 7 := by
    have := idxFrom_le (fun k => acc m k ((attemptInputs P m (tape m) k).map H)) 7 0
    unfold stopIdx
    omega
  have hmem : addrR P m (tape m) (stopIdx P acc m (tape m) H) 0 i ∈
      attemptInputs P m (tape m) (stopIdx P acc m (tape m) H) := by
    simp only [attemptInputs, famInputs, List.mem_append, List.mem_ofFn]
    left; left
    exact ⟨i, rfl⟩
  have hin : addrR P m (tape m) (stopIdx P acc m (tape m) H) 0 i ∈
      ((eval H (sampleR P acc tape m 0)).1).map Prod.fst := by
    rw [sampleR_eval]
    simp only [List.map_append, List.mem_append]
    left
    exact List.mem_map.mpr ⟨(_, H _), loopLog_cover P acc m (tape m) H 7 0
      (stopIdx P acc m (tape m) H) (Nat.zero_le _) le_rfl _ hmem, rfl⟩
  have hacc := accIdx_hxR P acc tape H m h
  simp only [saltsR, base_attemptR, dif_pos i.isLt, hacc]
  have : (hxR P acc tape H m h).table = (eval H (sampleR P acc tape m 0)).1.foldl
      (fun tab av => put tab av.1 av.2) h.table := by simp only [hxR, stepHx, stepPR]
  rw [this, foldl_put_val H _ h.table hcons _, if_pos hin]
  rfl

#print axioms idxFrom_congr
#print axioms loopLog_consistent
#print axioms loopLog_cover
#print axioms accIdx_coherent
#print axioms accIdx_hxR
#print axioms saltsR_stop
end AspisRR.RoundSalt3
end
